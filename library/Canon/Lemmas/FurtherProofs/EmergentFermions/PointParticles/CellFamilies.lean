import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.CellTwists

/-!
# Families of cells in the delooping of a fermion

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.cellNatural_iff`,
  `FurtherProofs.EmergentFermions.FermionDelooping.cellMonoidal_iff`: naturality and monoidality
  of the cells over an endomorphism, in terms of their twists.
-/

universe w v u

open CategoryTheory MonoidalCategory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace FurtherProofs.EmergentFermions.FermionDelooping

open StepDelooping

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M]
  {F : FermionLines M} (hF : F.IsIsing) {K : Type w} [Group K] {c : CentralInvolution K}
  (hc : c.elt ≠ 1) {α : Bicategory.Equivalence (tensorLeftAssoc (tensor (F.steps c)))
    (tensorRightAssoc (tensor (F.steps c)))} {κ : K → K → K → ZMod 2}
  (hα : AssociatorSigns α 0 0 κ) {a : FermionDelooping F c} {h : BraidFamily (withAssociator α) a}
  (hh : ∀ x, TensorCat.IsInvertible (Hom.obj (h x))) {f : a ⟶ a}
  {γ : CellOver (withAssociator α) h h f}
  {U : K → (Hom.obj f ⟶ Hom.obj f)} (hU : ∀ k, Twists (mor (γ ⟨k⟩).hom) (U k))

include hF hc hh hU

/-- Cells are natural when the twist changes by the parity along the involution. -/
theorem cellNatural_iff {n : FamilySquares (withAssociator α) h} :
    CellNatural n n γ ↔ ∀ (e : ZMod 2) (k : K) {b : ZMod 2} (ξ : Hom.obj f ⟶ F.line b),
      U (c.shift e k) ≫ ξ = sign (e * b) • U k ≫ ξ := by
  have := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
  have h₁ : ¬ Limits.IsZero (𝟙_ M) := Simple.not_isZero _
  have hz (x : FermionDelooping F c) {X : M} (hX : ¬ Limits.IsZero X) :
      ¬ Limits.IsZero (Hom.obj (h x) ⊗ (X ⊗ 𝟙_ M)) :=
    not_isZero_tensor (fun h₀ => TensorCat.not_isInvertible_of_isZero h₀ (id_nonzero _) (hh x))
      (not_isZero_tensor hX h₁)
  refine ⟨fun hγ e k b ξ => ?_, fun hξ x x' g => ?_⟩
  · obtain ⟨X, hX, hX'⟩ : ∃ X, F.HasCharge e X ∧ ¬ Limits.IsZero X := by
      obtain rfl | rfl := bit_cases e
      · exact ⟨𝟙_ M, F.hasCharge_unit, h₁⟩
      · obtain ⟨σ, hσ, h', -⟩ := hF
        exact ⟨σ, h', Simple.not_isZero _⟩
    let g : (⟨k⟩ : FermionDelooping F c) ⟶ ⟨c.shift e k⟩ := ⟨X, .inr ⟨e, hX, rfl⟩⟩
    exact (cellsCommute_iff_twists hF hc (n := n) (g := g) (hU _) (hU _) hX (hz _ hX')).1 (hγ g) ξ
  · by_cases hg : Limits.IsZero (Hom.obj g)
    · exact (isZero_tensor_left (isZero_tensor_right _ hg) _).eq_of_src _ _
    obtain ⟨e, he, hx'⟩ := (Hom.isStep g).resolve_left hg
    obtain ⟨k⟩ := x
    obtain ⟨k'⟩ := x'
    obtain rfl : k' = c.shift e k := hx'
    exact (cellsCommute_iff_twists hF hc (n := n) (g := g) (hU _) (hU _) he (hz _ hg)).2 (hξ e k)

include hα in
/-- Cells are monoidal when the twist is multiplicative up to the signs of the associator. -/
theorem cellMonoidal_iff {R : ∀ x y, MonoidalityCell (withAssociator α) h x y} :
    CellMonoidal R R γ ↔ ∀ (k l : K) {b : ZMod 2} (ξ : Hom.obj f ⟶ F.line b),
      sign (κ k l a.elt * b) • U (k * l) ≫ ξ = (U k ≫ U l) ≫ ξ := by
  have := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
  have h₁ : ¬ Limits.IsZero (𝟙_ M) := Simple.not_isZero _
  have hz {X : M} (hX : TensorCat.IsInvertible X) : ¬ Limits.IsZero X :=
    fun h₀ => TensorCat.not_isInvertible_of_isZero h₀ (id_nonzero _) hX
  have e (y z) := cellsPaste_iff_twists hF hc hα (R := R) (hU y.elt) (hU z.elt) (hU (y.elt * z.elt))
    (not_isZero_tensor (not_isZero_tensor (hz (hh y)) h₁) (not_isZero_tensor
      (hz (isInvertible_obj (FurtherNotions.UnitUnique.isEquivalence_assocApp (S := withAssociator α)
        y a z))) (not_isZero_tensor h₁ (hz (hh z)))))
  exact ⟨fun hγ k l b ξ => (e ⟨k⟩ ⟨l⟩).1 (hγ _ _) ξ, fun hξ y z => (e y z).2 (hξ _ _)⟩

end FurtherProofs.EmergentFermions.FermionDelooping
