/-
Stable opens and the points with values in fields.
-/
import Canon.AlgebraicGeometry.Group.Action.LocallyLinear
import Canon.Lemmas.FurtherTheory.EquivariantSheaf.StableCover.Coaction
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Stable opens and the points with values in fields

An open of a scheme with an action of the multiplicative group over the complex numbers is stable if
each invertible element of a field moves the points of the open with values in this field to points
of the open.

## Main result

* `FurtherTheory.EquivariantSheaf.isStableOpen_of_field`
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open LaurentPolynomial LaurentCoaction
open scoped MonObj

noncomputable section

namespace FurtherTheory.EquivariantSheaf

/-- Each map from the Laurent polynomials is a point of the multiplicative group. -/
theorem exists_eq_unitPoint {A : Type} [CommRing A] [Algebra ℂ A] (f : ℂ[T;T⁻¹] →ₐ[ℂ] A) :
    ∃ t : Aˣ, f = unitPoint t :=
  ⟨Units.map (f : ℂ[T;T⁻¹] →* A) (unitT ℂ), eq_unitPoint fun n => by
    rw [← map_zpow, Units.coe_map, coe_unitT_zpow]
    rfl⟩

/-- **Stability on points**: an open is stable if it is so for the points with values in fields. -/
theorem isStableOpen_of_field {Y : Over (Spec (.of ℂ))} [ModObj multiplicativeGroup Y]
    {V : Y.left.Opens}
    (h : ∀ (K : Type) [Field K] [Algebra ℂ K] (t : Kˣ)
      (x : (Spec (.of K)).asOver (Spec (.of ℂ)) ⟶ Y),
      ⊤ ≤ x.left ⁻¹ᵁ V → ⊤ ≤ (specOver (unitPoint t) • x).left ⁻¹ᵁ V) :
    IsStableOpen multiplicativeGroup V := by
  intro p hp
  let Z := multiplicativeGroup ⊗ Y
  let K : Type := Z.left.residueField p
  let i : Spec (.of K) ⟶ Z.left := Z.left.fromSpecResidueField p
  let : Algebra ℂ K := (Spec.preimage (i ≫ Z.hom)).hom.toAlgebra
  let j : (Spec (.of K)).asOver (Spec (.of ℂ)) ⟶ Z := Over.homMk i (Spec.map_preimage _).symm
  obtain ⟨t, ht⟩ := exists_eq_unitPoint (algebraHom (j ≫ fst _ _))
  have hj : specOver (unitPoint t) • (j ≫ snd _ _) = j ≫ γ[multiplicativeGroup, Y] := by
    rw [← ht, specOver_algebraHom, Hom.smul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
  have hV (f : Z.left ⟶ Y.left) (y : Spec (.of K)) : f (i y) ∈ V ↔ f p ∈ V := by
    rw [Z.left.fromSpecResidueField_apply p y]
  have h1 := h K t (j ≫ snd _ _) fun y _ => (hV _ y).2 hp
  rw [hj] at h1
  exact (hV _ (IsLocalRing.closedPoint K)).1 (h1 trivial)

end FurtherTheory.EquivariantSheaf
