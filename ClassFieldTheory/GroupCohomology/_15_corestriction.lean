import Mathlib
import ClassFieldTheory.GroupCohomology._8_DimensionShift

/-

# Corestriction

If `S` is a finite index subgroup of `G` and `M` is a `G`-module
then there's a corestriction map `H^n(S,M) → H^n(G,M)`, defined
by averaging on H^0 and then by dimension shifting for
general `H^n`.

## Remarks

Cassels-Froehlich define this on homology for an arbitrary
morphism `S → G` and then if `G` is finite they
extend it to Tate cohomology by dimension shifting.

Arguably this filename has too large a number.

-/

noncomputable section

open
  Rep
  dimensionShift
  groupCohomology
  CategoryTheory
  Limits

variable {R : Type} [CommRing R]
variable {G : Type} [Group G] {S : Subgroup G}[S.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

namespace groupCohomology

#check ModuleCat.moduleCategory

#check Representation

omit[S.FiniteIndex]
lemma cores_aux₁ {V : Type} [AddCommMonoid V] [Module R V] (ρ : Representation R G V)
    (v : V) (hv : ∀ s ∈ S, (ρ s) v = v)
    (g₁ g₂ : G) (h : (QuotientGroup.mk g₁ : G ⧸ S) = QuotientGroup.mk g₂) :
    ρ g₁ v = ρ g₂ v := by
    rw [QuotientGroup.eq] at h
    let s:= g₁⁻¹ * g₂
    have h₁ : g₂ = g₁ * s := by
      unfold s
      rw[← mul_assoc]
      have : g₁ * g₁⁻¹ = 1 := by exact mul_inv_cancel g₁
      rw[this, one_mul]
    have h₂ : ρ g₂ = ρ g₁ * ρ s := by rw[h₁, ← MonoidHom.map_mul]
    have h₃ : ((ρ g₁) * (ρ s)) v = ρ g₁ v := by
      refine Eq.symm (LinearMap.congr_arg ?_)
      symm
      exact hv s h
    have h₄ : (ρ g₂) v = (ρ g₁ * ρ s) v := by exact congrFun (congrArg DFunLike.coe h₂) v
    rw[h₄, h₃]

def sbar {X : Type} [Fintype X] (S: Subgroup G) (s : X → G) : X → G ⧸ S :=
  (QuotientGroup.mk) ∘ s

lemma cores_aux₂ {X : Type} [Fintype X][Nonempty X]
    (s₁ : X → G) (hs₁ : Function.Bijective (fun x ↦ QuotientGroup.mk (s₁ x) : X → G ⧸ S))
    (s₂ : X → G) (hs₂ : Function.Bijective (fun x ↦ QuotientGroup.mk (s₂ x) : X → G ⧸ S))
    {V : Type} [AddCommMonoid V] [Module R V] (ρ : Representation R G V)
    (v : V) (hv : ∀ s ∈ S, (ρ s) v = v) :
    ∑ x : X, ρ (s₁ x) v = ∑ x : X, ρ (s₂ x) v := by
    have h₁ : Function.Bijective (sbar S s₁) := by exact hs₁
    have h₂ : Function.Bijective (sbar S s₂) := by exact hs₂
    let φ := (Function.invFun (sbar S s₂)) ∘ (sbar S s₁)
    have hφ : Function.Bijective φ := by
      refine Function.Bijective.comp ?_ hs₁
      have inv_bij : Function.Bijective (Function.invFun (sbar S s₂)) := by
        have inv_inj : Function.Injective (Function.invFun (sbar S s₂)) := by
          rw [@Function.injective_iff_hasLeftInverse]
          use (sbar S s₂)
          refine Function.RightInverse.leftInverse ?_
          refine Function.rightInverse_invFun ?_
          exact Function.Bijective.surjective hs₂
        have inv_surj : Function.Surjective (Function.invFun (sbar S s₂)) := by
          rw [@Function.surjective_iff_hasRightInverse]
          use (sbar S s₂)
          refine Function.LeftInverse.rightInverse ?_
          refine Function.leftInverse_invFun ?_
          exact Function.Bijective.injective hs₂
        exact ⟨inv_inj, inv_surj⟩
      exact inv_bij
    have hv' : ∀ (x : X), (ρ (s₁ x)) v = (ρ (s₂ (φ x))) v := by
      intro y
      have hy : (QuotientGroup.mk (s₁ y) : G ⧸ S) = (QuotientGroup.mk (s₂ (φ y)) : G ⧸ S) := by
        dsimp only [φ, sbar]
        have h_inv : ∀ (gbar : G ⧸ S), (sbar S s₂) (Function.invFun (sbar S s₂) gbar) = gbar := by
         apply Function.rightInverse_invFun
         exact Function.Bijective.surjective hs₂
        have h_inv_y : (sbar S s₂) (φ y) = (sbar S s₁) y := by
          unfold φ
          simp only [Function.comp_apply]
          exact h_inv (sbar S s₁ y)
        exact id (Eq.symm h_inv_y)
      apply cores_aux₁ _ _ _ (s₁ y) (s₂ (φ y)) hy
      exact hv
    have : ∀ x ∈ Finset.univ, (ρ (s₁ x)) v = (ρ (s₂ (φ x))) v := by exact fun x a ↦ hv' x
    exact Function.Bijective.finset_sum φ hφ (fun x ↦ (ρ (s₁ x)) v) (fun x ↦ (ρ (s₂ x)) v) hv'

def cores₀_obj {V : Type} [AddCommMonoid V] [Module R V] (ρ : Representation R G V) :
    Representation.invariants (MonoidHom.comp ρ S.subtype) →ₗ[R] ρ.invariants where
  toFun x := ⟨∑ i : G ⧸ S, ρ i.out x.1, by
    have hv : ∀ s ∈ S, (ρ s) x.1 = x.1 := by exact fun s _ ↦ x.2 ⟨s, ‹_›⟩
    simp only [Representation.mem_invariants, map_sum]
    intros g
    let s₁ := (fun x ↦ Quotient.out x : G ⧸ S → G)
    let s₂ := (fun x ↦ (g * Quotient.out x) : G ⧸ S → G)
    let s₃ := (fun x ↦ (g⁻¹ * Quotient.out x) : G ⧸ S → G)
    have hs₁ : Function.Bijective (fun x ↦ QuotientGroup.mk (s₁ x) : G ⧸ S → G ⧸ S) := by
      refine Finite.surjective_iff_bijective.mp ?_
      intro x
      unfold s₁
      simp only [Quotient.out_eq, exists_eq]
    have hs₂ : Function.Bijective (fun x ↦ QuotientGroup.mk (s₂ x) : G ⧸ S → G ⧸ S) := by
      --If S was normal, can just do:
      -- refine Finite.surjective_iff_bijective.mp ?_
      -- intro x
      -- unfold s₂
      -- simp only
      -- use ↑(g⁻¹ * Quotient.out x)
      --simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv, Quotient.out_eq, mul_inv_cancel_left]
      sorry
    have := cores_aux₂ s₂ hs₂ s₁ hs₁ ρ x.1 hv
    unfold s₁ at this
    unfold s₂ at this
    simp only [ρ.map_mul] at this
    exact this ⟩
  map_add' := by simp [Finset.sum_add_distrib]
  map_smul' := by simp [Finset.smul_sum]

def cores₀ : Rep.res S.subtype ⋙ functor R S 0 ⟶ functor R G 0 where
  app M := (H0Iso (M ↓ S.subtype)).hom ≫ (ModuleCat.ofHom (cores₀_obj M.ρ)) ≫ (H0Iso M).inv
  naturality := by
    intro X Y f
    simp_rw [← Category.assoc]
    rw [(H0Iso Y).comp_inv_eq]
    simp_rw [Category.assoc]
    rw [functor_map, map_id_comp_H0Iso_hom, (H0Iso X).inv_hom_id_assoc, Functor.comp_map,
      functor_map, map_id_comp_H0Iso_hom_assoc, (H0Iso (X ↓ S.subtype)).cancel_iso_hom_left]
    ext x
    have comm := congr(∑ i : G ⧸ S, ModuleCat.Hom.hom $(f.comm i.out) x.val)
    simpa [cores₀_obj] using comm.symm

def cores_obj : (M : Rep R G) → (n : ℕ) → (functor R S n).obj (M ↓ S.subtype) ⟶ (functor R G n).obj M
| M, 0 => cores₀.app M
| M, 1 => sorry -- data -- see kmb question on Fri morning
| M, (d + 2) =>
  let fooG := Rep.dimensionShift.up_δiso_natTrans (R := R) (G := G) d
  let fooS := Rep.dimensionShift.up_δiso_natTrans (R := R) (G := S) d
  let ih := cores_obj (up.obj M) (d + 1)
  let trans :
    res S.subtype ⋙ up ⋙ functor R S (d + 1) ⟶
    up ⋙ res S.subtype ⋙ functor R S (d + 1) := sorry -- data -- rmh says this is an iso
    -- proof uses coind_1^G | S is a coind
  (fooS).inv.app (M ↓ S.subtype) ≫ trans.app M ≫ ih ≫ (fooG).hom.app M
