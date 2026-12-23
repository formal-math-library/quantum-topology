/-
The signed volumes of straight simplices, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Hyperbolic.HermitianAction
import Canon.Published2.StraightSimplex
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.TilingIntegral

/-!
# Signed volumes of straight simplices

The volume `Canon.UpperHalfSpace3.straightVolume` takes the vertices of a straight simplex as
Hermitian forms with the coordinates `(a, c, Re b, Im b)`, and the official
`Published2.StraightSimplex.signedVolume` takes them as vectors of Minkowski space. The passage from
the vectors to the coordinates of their forms reverses the orientation of `ℝ⁴`, so the first volume
is minus the second, for any four vectors.

## Main result

* `Published2.Links.StraightVolume.straightVolume_eq_neg`
-/

noncomputable section

open Canon Canon.UpperHalfSpace3 MeasureTheory Published2.LorentzModel Published2.StraightSimplex
open Hyperbolic.UpperHalfSpace (toOther)

namespace Published2.Links.StraightVolume

/-- The coordinates of the Hermitian form of a vector of Minkowski space. -/
def formVector : (Fin 4 → ℝ) ≃ₗ[ℝ] Fin 4 → ℝ :=
  hermitianMatrix.trans HermitianAction.formEquiv.symm

theorem formVector_apply (x : Fin 4 → ℝ) : formVector x = ![x 0 + x 3, x 0 - x 3, x 1, x 2] := by
  ext i
  fin_cases i <;> rfl

/-- The form of a point of hyperbolic space is that of its vector. -/
theorem lorentzPoint_toOther (p : Hyperbolic.UpperHalfSpace) :
    lorentzPoint (toOther p) = formVector (hyperboloidPoint p) := by
  have ht := p.t_pos.ne'
  rw [lorentzPoint_eq, formVector_apply]
  ext i
  fin_cases i <;> simp [hyperboloidPoint] <;> field_simp <;> ring

/-- The passage to the forms reverses the orientation. -/
theorem det_formVector (v : Fin 4 → Fin 4 → ℝ) :
    (Matrix.of fun i => formVector (v i)).det = -2 * (Matrix.of v).det := by
  have e : (Matrix.of fun i => formVector (v i)) =
      Matrix.of v * !![1, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1; 1, -1, 0, 0] := by
    ext i j
    fin_cases j <;> simp [formVector_apply, Matrix.mul_apply, Fin.sum_univ_four, sub_eq_add_neg]
  rw [e, Matrix.det_mul, mul_comm]
  congr 1
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, show Fin.succAbove (1 : Fin 4) 2 = 3 from rfl]
  norm_num

/-- The points with nonnegative weights on four forms. -/
theorem measurableSet_weights (w : Fin 4 → Fin 4 → ℝ) :
    MeasurableSet {p | ∀ k, 0 ≤ (Matrix.vecMul (lorentzPoint p) (Matrix.of w)⁻¹) k} := by
  have e : {p | ∀ k, 0 ≤ (Matrix.vecMul (lorentzPoint p) (Matrix.of w)⁻¹) k} =
      ⋂ k, {p | 0 ≤ (Matrix.vecMul (lorentzPoint p) (Matrix.of w)⁻¹) k} := by
    ext p
    simp
  rw [e]
  exact (isClosed_iInter fun k => isClosed_le continuous_const ((continuous_apply k).comp
    (continuous_lorentzPoint.matrix_vecMul continuous_const))).measurableSet

/-- **The two signed volumes of a straight simplex differ by the sign.** -/
theorem straightVolume_eq_neg (v : Fin 4 → Fin 4 → ℝ) :
    straightVolume (fun i => formVector (v i)) = -signedVolume v := by
  have hdet := det_formVector v
  set w := fun i => formVector (v i) with hw
  by_cases hv : (Matrix.of v).det = 0
  · rw [hv, mul_zero] at hdet
    simp [straightVolume, signedVolume, coneSign_eq_zero_of_det_eq_zero hdet, hv]
  have hw0 : (Matrix.of w).det ≠ 0 := hdet ▸ mul_ne_zero (by norm_num) hv
  set a : UpperHalfSpace3 → Fin 4 → ℝ := fun p => Matrix.vecMul (lorentzPoint p) (Matrix.of w)⁻¹
  have hsum : ∀ c : Fin 4 → ℝ, ∑ k, c k • w k = Matrix.vecMul c (Matrix.of w) := fun c => by
    ext j
    simp [Matrix.vecMul, dotProduct, Finset.sum_apply]
  have ha : ∀ p, lorentzPoint p = ∑ k, a p k • w k := fun p => by
    rw [hsum, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hw0),
      Matrix.vecMul_one]
  set T := {p | ∀ k, 0 ≤ a p k}
  have hT : MeasurableSet T := measurableSet_weights w
  -- the simplex is the set of the points with nonnegative weights
  have hpre : simplex v = toOther ⁻¹' T := by
    ext p
    have hlin : ∀ c : Fin 4 → ℝ, formVector (∑ k, c k • v k) = ∑ k, c k • w k := fun c => by
      simp [hw]
    constructor
    · rintro ⟨c, hc, e⟩ k
      have h : a (toOther p) = c := by
        show Matrix.vecMul _ _ = _
        rw [lorentzPoint_toOther, e, hlin, hsum, Matrix.vecMul_vecMul,
          Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hw0), Matrix.vecMul_one]
      exact h ▸ hc k
    · exact fun h => ⟨a (toOther p), h, formVector.injective
        ((lorentzPoint_toOther p).symm.trans ((ha _).trans (hlin _).symm))⟩
  have hvol : volume (simplex v) = hyperbolicMeasure T := by
    rw [hpre]
    exact VolumeConjecture.Expansion.measurePreserving_toOther.measure_preimage
      hT.nullMeasurableSet
  -- almost every point is off the faces
  have hae : ∀ᵐ p ∂hyperbolicMeasure, (coneSign w (lorentzPoint p) : ℝ) =
      T.indicator (fun _ => ((SignType.sign (Matrix.of w).det : ℤ) : ℝ)) p := by
    have h0 : ∀ᵐ p ∂hyperbolicMeasure, ∀ k, a p k ≠ 0 := ae_all_iff.2 fun k => by
      have hk : (fun i => (Matrix.of w)⁻¹ i k) ≠ 0 := fun h =>
        (Matrix.isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.2 hw0)).ne_zero
          (Matrix.det_eq_zero_of_column_eq_zero k (congrFun h))
      refine ae_iff.2 (measure_mono_null (fun p hp => ?_) (measure_linear_eq_zero hk))
      exact (dotProduct_comm _ _).trans (not_not.1 hp)
    filter_upwards [h0] with p hp
    have h1 := coneSign_sum hw0 (a p)
    rw [← ha] at h1
    rw [h1]
    by_cases h : ∀ k, 0 ≤ a p k
    · rw [if_pos fun k => (h k).lt_of_ne (hp k).symm, Set.indicator_of_mem (s := T) h]
    · rw [if_neg fun h' => h fun k => (h' k).le, Set.indicator_of_notMem (s := T) h, Int.cast_zero]
  rw [straightVolume, integral_congr_ae hae, integral_indicator_const _ hT, signedVolume, hvol,
    hdet, sign_mul, show SignType.sign (-2 : ℝ) = -1 from sign_neg (by norm_num)]
  simp [Measure.real, mul_comm]

end Published2.Links.StraightVolume

end
