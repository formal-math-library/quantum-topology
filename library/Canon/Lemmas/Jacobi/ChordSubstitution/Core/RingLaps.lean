/-
The holonomy of the laps of a ring of a word.
-/
import Canon.Lemmas.Jacobi.ChordSubstitution.Core.RingWindow
import Canon.Lemmas.Jacobi.Ring.Pattern.LapChart
import Canon.Lemmas.Jacobi.Strands.MovingLines.Retraced
import Canon.Lemmas.Jacobi.Strands.MovingLines.Straight
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The holonomy of the laps of a ring of a word

Around a base with a straight part, in a frame that is a function of the tangent, the laps of the
ring of a word run along the polygon of the word on the straight part.  In the rotated frame they
are vertical lines on straight segments there, so their series over a period is the holonomy of the
word with the strands named by the laps; on a part where the frame retraces its way the series
vanishes.

## Main results

* `Jacobi.ThinRing.exists_rotation_frame`
* `Jacobi.ThinRing.isSegmentwise_movingPieceDensity`
* `Jacobi.ThinRing.iterated_eq_zero_of_retraced_frame`
* `Jacobi.ThinRing.pieceSeries_laps`
-/

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace ContDiff

noncomputable section

namespace Jacobi.ThinRing

open Strands Braid BraidGroup

/-- **The rotation of the standard frame to that of a unit tangent and a unit normal.** -/
theorem exists_rotation_frame {V N : Space} (hV : ⟪V, V⟫_ℝ = 1) (hN : ⟪N, N⟫_ℝ = 1)
    (hNV : ⟪N, V⟫_ℝ = 0) :
    ∃ Q : Space ≃ₗᵢ[ℝ] Space, LinearMap.det (Q.toLinearEquiv : Space →ₗ[ℝ] Space) = 1 ∧
      ∀ x : Space, Q x = x 0 • N + x 1 • Knot.cross V N + x 2 • V := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial] at hV hN hNV
  let f : Space →ₗ[ℝ] Space :=
    { toFun := fun x => x 0 • N + x 1 • Knot.cross V N + x 2 • V
      map_add' := fun x y => by simp only [PiLp.add_apply, add_smul]; abel
      map_smul' := fun r x => by simp [smul_add, mul_smul] }
  have hf : ∀ x y, ⟪f x, f y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_three,
      RCLike.inner_apply, conj_trivial, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Knot.cross,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    linear_combination (x 0 * y 0 + x 1 * y 1 * (V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2)) * hN +
      (x 2 * y 2 + x 1 * y 1) * hV +
      (x 0 * y 2 + x 2 * y 0 - x 1 * y 1 * (N 0 * V 0 + N 1 * V 1 + N 2 * V 2)) * hNV
  refine ⟨(f.isometryOfInner hf).toLinearIsometryEquiv rfl, ?_, fun x => by simp [f]⟩
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, f, Knot.cross]
  linear_combination (V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2) * hN + hV -
    (N 0 * V 0 + N 1 * V 1 + N 2 * V 2) * hNV

variable {n : ℕ} {T : ℝ → Space} {A : Fin n → ℝ → Space} {J : Set ℝ}

/-- **Straight parts of lines in a fixed frame are segmentwise.** -/
theorem isSegmentwise_movingPieceDensity {V N : Space} (hV : ⟪V, V⟫_ℝ = 1) (hN : ⟪N, N⟫_ℝ = 1)
    (hNV : ⟪N, V⟫_ℝ = 0) {c : ℝ} (hc : 0 < c) {a₀ b₀ : ℝ} (hJ : Ioo a₀ b₀ ⊆ J)
    (hT : ∀ u ∈ Ioo a₀ b₀, T u = c • V) :
    IsSegmentwise (movingPieceDensity T A J) movingPieceParameter A N (Knot.cross V N)
      (Icc a₀ b₀) := by
  intro P Q a b lam hab hW hcont hdiff hmono h0 h1 hA L
  obtain ⟨R, hdet, hR⟩ := exists_rotation_frame hV hN hNV
  have hsub : Ioo a b ⊆ Ioo a₀ b₀ := Ioo_subset_Ioo (hW (left_mem_Icc.2 hab.le)).1
    (hW (right_mem_Icc.2 hab.le)).2
  have e := iterated_moving_eq P (Q - P) R c lam T A
    (fun u hu => by rw [hT u (hsub hu), hR]; simp)
    (fun k u hu => by rw [hA u hu k, hR]; simp [frameFeet])
    hdet hc hcont hmono hdiff (hsub.trans hJ) L le_rfl hab.le
  rwa [h0, h1] at e

/-- **Lines carried back and forth by the frame of a retraced tangent add nothing.** -/
theorem iterated_eq_zero_of_retraced_frame {φ : ℝ → ℝ} {V N : ℝ → Space} {a b : ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hV : ContDiff ℝ ∞ V) (hN : ContDiff ℝ ∞ N)
    (horth : ∀ x, ⟪V x, V x⟫_ℝ = 1 ∧ ⟪N x, N x⟫_ℝ = 1 ∧ ⟪N x, V x⟫_ℝ = 0)
    (hab : a ≤ b) (hret : φ a = φ b) (hJ : Ioo a b ⊆ J)
    (hTs : DifferentiableOn ℝ T (Ioo a b)) (hT0 : ∀ u ∈ Ioo a b, T u ≠ 0)
    (hT : ∀ u ∈ Ioo a b, T u = ‖T u‖ • V (φ u))
    (hA : ∀ k, ∃ x : Fin 2 → ℝ, ∀ u ∈ Ioo a b,
      A k u = frameFeet (N (φ u)) (Knot.cross (V (φ u)) (N (φ u))) x)
    (h : IsDensityFamily (movingPieceDensity T A J) movingPieceParameter) (P : Piece n)
    (L : List (Piece n)) :
    iterated (movingPieceDensity T A J) movingPieceParameter (P :: L) a b = 0 := by
  choose x hx using hA
  choose Q hdet hQ using fun c => exists_rotation_frame (horth c).1 (horth c).2.1 (horth c).2.2
  refine iterated_eq_zero_of_retraced (Q := Q) (φ := φ) (g := fun u => ‖T u‖)
    (e := EuclideanSpace.single 2 1) (pos := fun k => !₂[x k 0, x k 1, 0]) hab ?_ hdet
    hφ.continuous.continuousOn (hφ.differentiable (by simp)).differentiableOn hret
    (hTs.norm ℝ hT0) (fun u hu => norm_pos_iff.2 (hT0 u hu))
    (fun u hu => by rw [hQ]; simpa using hT u hu)
    (fun k u hu => by rw [hx k u hu, hQ]; simp [frameFeet]) hJ h (List.cons_ne_nil P L)
  refine contDiff_clm_apply_iff.2 fun y => ?_
  change ContDiff ℝ 1 fun c => Q c y
  simp only [hQ]
  exact (((contDiff_infty.1 hN 1).const_smul (y 0)).add
    ((contDiff_infty.1 (Knot.contDiff_cross hV hN) 1).const_smul (y 1))).add
    ((contDiff_infty.1 hV 1).const_smul (y 2))

/-- **The series of the laps of the ring of a word over a period is the holonomy of the word**,
the lap `k` named by the strand that `k` letters of the permutation bring to the start. -/
theorem pieceSeries_laps (R : RingData) {φ : ℝ → ℝ} {V N : ℝ → Space} {δ c : ℝ}
    (hφp : Function.Periodic φ (2 * Real.pi))
    (horth : ∀ x, ⟪V x, V x⟫_ℝ = 1 ∧ ⟪N x, N x⟫_ℝ = 1 ∧ ⟪N x, V x⟫_ℝ = 0)
    (hδ : 0 < δ) (hδπ : δ < Real.pi) (hc : 0 < c)
    (hflat : ∀ u, |u| ≤ δ → φ u = φ 0) (hT : ∀ u, |u| < δ → deriv R.base u = c • V (φ 0))
    (w : List (Fin (R.laps - 1) × Bool)) (x₀ : Fin R.laps)
    (hshift : ∀ θ, R.shift θ =
      (Polygon.feetLoop w δ x₀ (R.laps * θ)).re • N (φ (R.laps * θ)) +
      (Polygon.feetLoop w δ x₀ (R.laps * θ)).im •
        Knot.cross (V (φ (R.laps * θ))) (N (φ (R.laps * θ))))
    (hfam : IsDensityFamily (movingPieceDensity (deriv R.base) (lapLine R) (Ioo 0 (2 * Real.pi)))
      (movingPieceParameter (n := R.laps)))
    (hrest : ∀ P L, iterated (movingPieceDensity (deriv R.base) (lapLine R) (Ioo 0 (2 * Real.pi)))
      movingPieceParameter (P :: L) (δ / (w.length + 1) * w.length) (2 * Real.pi) = 0) :
    pieceSeries (movingPieceDensity (deriv R.base) (lapLine R) (Ioo 0 (2 * Real.pi)))
        movingPieceParameter 0 (2 * Real.pi) =
      cable (fun k : Fin R.laps => some ((strandPerm w ^ k.val) x₀))
        (halfTurnWord R.laps w) := by
  have hπ := Real.pi_pos
  have hlen : (0 : ℝ) < w.length + 1 := by positivity
  have hs : 0 < δ / (w.length + 1) := by positivity
  have hlt : δ / (w.length + 1) * w.length < δ := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ hlen]
    nlinarith
  have hseg := isSegmentwise_movingPieceDensity (A := lapLine R) (J := Ioo 0 (2 * Real.pi))
    (horth (φ 0)).1 (horth (φ 0)).2.1 (horth (φ 0)).2.2 hc (a₀ := 0)
    (b₀ := δ / (w.length + 1) * w.length)
    (Ioo_subset_Ioo le_rfl (by linarith)) (T := deriv R.base)
    fun u hu => hT u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  refine pieceSeries_window hfam hseg w _ hs (by linarith) Subset.rfl (fun u hu k => ?_) hrest
  have hu2 : u ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨hu.1, by linarith [hu.2]⟩
  have hn : ((R.laps : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 R.laps_pos.ne'
  have harg : (R.laps : ℝ) * ((u + 2 * Real.pi * (k : ℕ)) / R.laps) =
      u + (k : ℕ) * (2 * Real.pi) := by
    field_simp
  have hper : ∀ (m : ℕ) (a : Fin R.laps), Polygon.feetLoop w δ a (u + m * (2 * Real.pi)) =
      Polygon.feetLoop w δ ((strandPerm w ^ m) a) u := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro a
      rw [show u + ((m + 1 : ℕ) : ℝ) * (2 * Real.pi) = u + m * (2 * Real.pi) + 2 * Real.pi by
        push_cast; ring, Polygon.feetLoop_add_two_pi, ih, pow_succ]
      rfl
  have hphi : φ (u + (k : ℕ) * (2 * Real.pi)) = φ 0 :=
    (hφp.nat_mul k u).trans (hflat u (abs_le.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩))
  rw [lapLine, hshift, harg, hper, hphi, Polygon.feetLoop_of_mem_Ico w δ _ hu2,
    show u * (w.length + 1) / δ = u / (δ / (w.length + 1)) by field_simp]
  simp [frameFeet]

end Jacobi.ThinRing

end
