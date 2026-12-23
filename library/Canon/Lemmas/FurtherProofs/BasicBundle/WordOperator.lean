/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.LoopAdjoint

/-!
# Automorphisms over words of root loops

A word of root loops with coefficients in a `ℂ`-algebra `R` has an automorphism of `R ⊗ V`, the
product of the exponentials of its letters.  It covers the loop of the word and takes the vacuum to
the vector of the word.

## Main definition and results

* `HopfAlgebra.CellDatum.wordOperator`: the automorphism of a word.
* `HopfAlgebra.CellDatum.covers_wordOperator`: it covers the loop of the word.
-/

noncomputable section

open WithConv LieAlgebra.AffineLaurent
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HopfAlgebra.Points

variable {k H R : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]

/-- A point and its inverse in the convolution algebra. -/
theorem toConvForm_mul_toConvForm_inv (g : Points k H R) :
    g.toConvForm * (g⁻¹).toConvForm = 1 := by
  rw [← toConvForm_mul, mul_inv_cancel, toConvForm_one]

/-- The inverse of a point and the point in the convolution algebra. -/
theorem toConvForm_inv_mul_toConvForm (g : Points k H R) :
    (g⁻¹).toConvForm * g.toConvForm = 1 := by
  rw [← toConvForm_mul, inv_mul_cancel, toConvForm_one]

end HopfAlgebra.Points

namespace LieAlgebra.AffineLaurent

open HopfAlgebra

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {R : Type*} [CommRing R] [Algebra ℂ R]
  {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*}
  [AddCommGroup V] [Module ℂ V] {ρ : LevelModule hκ hκs ℓ V} {hρ : IsSmoothModule ρ}
  {g g' : Points ℂ H (LaurentSeries R)}

/-- The identity covers the unit. -/
theorem covers_one : Covers hρ (1 : Points ℂ H (LaurentSeries R)) 1 := fun x x' h => by
  rw [Points.toConvForm_one, mul_one, one_mul] at h
  rw [loopForm_injective (WithConv.toConv_injective h)]
  exact ⟨0, by simp⟩

/-- Endomorphisms over points of the loop group compose. -/
theorem Covers.mul [Algebra.FiniteType ℂ H] {T T' : Module.End R (R ⊗[ℂ] V)}
    (hT : Covers hρ g T) (hT' : Covers hρ g' T') : Covers hρ (g * g') (T * T') := fun x x' h => by
  obtain ⟨y, hy⟩ := exists_toConv_loopForm_mul_eq g' x
  obtain ⟨r', hr'⟩ := hT' x y hy
  obtain ⟨r, hr⟩ := hT y x' (by
    rw [Points.toConvForm_mul, mul_assoc g.toConvForm, ← hy] at h
    have h1 := congrArg (· * (g'⁻¹).toConvForm) h
    simpa only [mul_assoc, Points.toConvForm_mul_toConvForm_inv, mul_one] using h1)
  refine ⟨r + r', ?_⟩
  rw [mul_assoc, hr', mul_add, ← mul_assoc, hr, add_mul, mul_assoc, smul_mul_assoc, mul_smul_comm,
    add_smul, add_assoc]

/-- The inverse of an automorphism over a point covers the inverse of the point. -/
theorem Covers.symm {T : (R ⊗[ℂ] V) ≃ₗ[R] (R ⊗[ℂ] V)} (hT : Covers hρ g T.toLinearMap) :
    Covers hρ g⁻¹ T.symm.toLinearMap := fun x x' h => by
  obtain ⟨r, hr⟩ := hT x' x (by
    have h1 := congrArg (g.toConvForm * · * g.toConvForm) h
    simp only [mul_assoc, Points.toConvForm_inv_mul_toConvForm, mul_one] at h1
    simpa only [← mul_assoc, Points.toConvForm_mul_toConvForm_inv, one_mul] using h1.symm)
  refine ⟨-r, LinearMap.ext fun w => T.injective ?_⟩
  have h2 := LinearMap.congr_fun hr (T.symm w)
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, map_add, map_smul] at h2 ⊢
  rw [h2, neg_smul, add_neg_cancel_right]

end LieAlgebra.AffineLaurent

namespace HopfAlgebra.CellDatum

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {ι X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum ℂ H ι X Y) {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  {hκ : κ.lieInvariant (PointDerivation ℂ H)} {hκs : κ.IsSymm} {ℓ : ℂ} {V : Type*}
  [AddCommGroup V] [Module ℂ V] {ρ : LevelModule hκ hκs ℓ V} (hρ : IsSmoothModule ρ)
  (hn : ∀ (i : ι) (m : ℤ) (v : V), ∃ k, (modeMap ρ m (D.rootVector i) ^ k) v = 0)
  {R : Type*} [CommRing R] [Algebra ℂ R]

/-- **The automorphism of a word** of root loops, the product of the exponentials of its letters. -/
def wordOperator : List (ι × LaurentSeries R) → ((R ⊗[ℂ] V) ≃ₗ[R] (R ⊗[ℂ] V))
  | [] => LinearEquiv.refl R _
  | p :: w => (wordOperator w).trans
      (loopExp (e := D.rootVector p.1) hρ (D.form_rootVector_self p.1 hκ) (hn p.1) p.2)

/-- The automorphism of a word with one more letter. -/
theorem wordOperator_cons (p : ι × LaurentSeries R) (w : List (ι × LaurentSeries R))
    (v : R ⊗[ℂ] V) : D.wordOperator hρ hn (p :: w) v =
      loopExp (e := D.rootVector p.1) hρ (D.form_rootVector_self p.1 hκ) (hn p.1) p.2
        (D.wordOperator hρ hn w v) :=
  rfl

/-- The automorphism of a word takes the vacuum to the vector of the word. -/
theorem wordOperator_vacuum (v₀ : V) (w : List (ι × LaurentSeries R)) :
    D.wordOperator hρ hn w (1 ⊗ₜ v₀) = D.wordVector hρ v₀ w := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [wordOperator_cons, ih]; rfl

/-- The automorphism of a product of words. -/
theorem wordOperator_append (w w' : List (ι × LaurentSeries R)) (v : R ⊗[ℂ] V) :
    D.wordOperator hρ hn (w ++ w') v = D.wordOperator hρ hn w (D.wordOperator hρ hn w' v) := by
  induction w with
  | nil => rfl
  | cons p w ih => rw [List.cons_append, wordOperator_cons, ih, wordOperator_cons]

/-- **The automorphism of a word covers the loop of the word.** -/
theorem covers_wordOperator [Algebra.FiniteType ℂ H] (w : List (ι × LaurentSeries R)) :
    Covers hρ (D.wordLoop w) (D.wordOperator hρ hn w).toLinearMap := by
  induction w with
  | nil => exact covers_one
  | cons p w ih => exact (D.covers_loopExp p.1 hρ (hn p.1) p.2).mul ih

end HopfAlgebra.CellDatum
