/-
The twist of a framing around the base point of a lower circle.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.ChartTurn
import Canon.Lemmas.FurtherProofs.KuperbergFramed.SlitPlane

/-!
# Rotation and twist near the base point of a lower circle

At the base point of a lower circle the first vector of the frame is normal to the surface and
points to the lower side. Near this point a fixed direction of the surface, seen from the combing,
is the projection of the normal to the plane of the last two vectors, times a function without
zeros. So the rotation and the twist change by the same amounts around the point.

## Main results

* `chartTurn_eq_mul`: the quotient.
* `exists_halfDisc_chartNormal`: the limits of the twist at the base point.
-/

open Set Filter Kuperberg
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FurtherProofs.KuperbergFramed

variable {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [ChartedSpace B M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {h : M → ℝ} {ψ : EuclideanSpace ℝ (Fin 3) → M} {z : ℂ}

/-- The first direction of a chart, seen from the combing, divided by the projection of the normal
to the plane of the last two frame vectors. -/
def chartQuotient (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (h : M → ℝ)
    (ψ : EuclideanSpace ℝ (Fin 3) → M) (z : ℂ) : ℂ :=
  ⟨frameColumn F ψ 0 (planePoint z) 1, -frameColumn F ψ 0 (planePoint z) 2⟩ +
    frameColumn F ψ 0 (planePoint z) 0 * conj (chartNormal F h ψ z) /
      (Real.sqrt (∑ i, frameGradient F h (ψ (planePoint z)) i ^ 2) -
        frameGradient F h (ψ (planePoint z)) 0 : ℝ)

/-- **The quotient** where the first vector of the frame is not the normal of the upper side. -/
theorem chartTurn_eq_mul (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (hψ : IsSurfaceChart o h ψ)
    (h0 : Real.sqrt (∑ i, frameGradient F h (ψ (planePoint z)) i ^ 2) -
      frameGradient F h (ψ (planePoint z)) 0 ≠ 0) :
    chartTurn F h ψ 0 z = chartNormal F h ψ z * chartQuotient F h ψ z := by
  have e0 := sum_frameColumn_mul_frameGradient (F := F) hh hψ (planePoint_apply_two z) (k := 0)
    (by decide)
  have hs := Real.mul_self_sqrt (Finset.sum_nonneg fun (i : Fin 3) (_ : i ∈ Finset.univ) =>
    sq_nonneg (frameGradient F h (ψ (planePoint z)) i))
  rw [Fin.sum_univ_three] at e0
  set N := frameGradient F h (ψ (planePoint z)) with hN
  set V := frameColumn F ψ 0 (planePoint z) with hV
  set s := Real.sqrt (∑ i, N i ^ 2) with hs'
  rw [Fin.sum_univ_three] at hs
  have h1 : chartNormal F h ψ z * (V 0 * conj (chartNormal F h ψ z) / (s - N 0 : ℝ)) =
      (V 0 * (s + N 0) : ℝ) := by
    have h2 : chartNormal F h ψ z * conj (chartNormal F h ψ z) = ((s - N 0) * (s + N 0) : ℝ) := by
      rw [Complex.mul_conj]
      refine congrArg _ ((Complex.normSq_apply _).trans ?_)
      show N 1 * N 1 + N 2 * N 2 = _
      linear_combination -hs
    rw [mul_div_assoc', mul_left_comm, h2, div_eq_iff (Complex.ofReal_ne_zero.2 h0)]
    push_cast
    ring
  show chartTurn F h ψ 0 z = chartNormal F h ψ z * (⟨V 1, -V 2⟩ +
    V 0 * conj (chartNormal F h ψ z) / (s - N 0 : ℝ))
  rw [mul_add, h1]
  refine Complex.ext ?_ ?_
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re]
    show V 0 * s = N 1 * V 1 - N 2 * -V 2 + V 0 * (s + N 0)
    linear_combination -e0
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im]
    show V 1 * N 2 - V 2 * N 1 = N 1 * -V 2 + N 2 * V 1 + 0
    ring

/-- **The limits of the twist at the base point of a lower circle**, from those of the rotation. -/
theorem exists_halfDisc_chartNormal (hF : Manifold.IsFraming o F) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hψ : IsSurfaceChart o h ψ) {b r ε P Q : ℝ} {A : ℂ → ℝ}
    (hz : IsCombingZero F h (ψ (planePoint b)))
    (hneg : frameGradient F h (ψ (planePoint b)) 0 < 0)
    (hA : IsAngleOn (chartTurn F h ψ 0) A (halfDisc b r ε)) (hr : 0 < r)
    (hP : Tendsto (fun x : ℝ => A ((b + x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 P))
    (hQ : Tendsto (fun x : ℝ => A ((b - x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 Q)) :
    ∃ s > 0, ∃ (C : ℂ → ℝ) (l : ℝ), IsAngleOn (chartNormal F h ψ) C (halfDisc b s ε) ∧
      Tendsto (fun x : ℝ => C ((b + x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (P + l)) ∧
      Tendsto (fun x : ℝ => C ((b - x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 (Q + l)) := by
  have hN : ∀ i, Continuous fun z : ℂ => frameGradient F h (ψ (planePoint z)) i := fun i =>
    (continuous_frameGradient hF hh i).comp (hψ.1.continuous.comp planePoint.continuous)
  have hV : ∀ i, Continuous fun z : ℂ => frameColumn F ψ 0 (planePoint z) i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
      ((continuous_frameColumn hF hψ.1 0).comp planePoint.continuous)
  have hD : Continuous fun z : ℂ => Real.sqrt (∑ i, frameGradient F h (ψ (planePoint z)) i ^ 2) -
      frameGradient F h (ψ (planePoint z)) 0 :=
    (continuous_finsetSum _ fun i _ => (hN i).pow 2).sqrt.sub (hN 0)
  have hDb : Real.sqrt (∑ i, frameGradient F h (ψ (planePoint b)) i ^ 2) -
      frameGradient F h (ψ (planePoint b)) 0 ≠ 0 :=
    (sub_pos.2 (hneg.trans_le (Real.sqrt_nonneg _))).ne'
  have hne : ∀ᶠ z in 𝓝 (b : ℂ), Real.sqrt (∑ i, frameGradient F h (ψ (planePoint z)) i ^ 2) -
      frameGradient F h (ψ (planePoint z)) 0 ≠ 0 := hD.continuousAt.eventually_ne hDb
  refine hA.exists_halfDisc_of_eq_mul hr (m := chartQuotient F h ψ) ?_ ?_
    (hne.mono fun z hz => chartTurn_eq_mul hh hψ hz) hP hQ
  · filter_upwards [hne] with z hz
    refine (continuous_complex_mk (hV 1) (hV 2).neg).continuousAt.add (ContinuousAt.div ?_ ?_ ?_)
    · exact ((Complex.continuous_ofReal.comp (hV 0)).mul
        (Complex.continuous_conj.comp (continuous_chartNormal hF hh hψ.1))).continuousAt
    · exact (Complex.continuous_ofReal.comp hD).continuousAt
    · exact Complex.ofReal_ne_zero.2 hz
  · have e0 := sum_frameColumn_mul_frameGradient (F := F) hh hψ (planePoint_apply_two b) (k := 0)
      (by decide)
    have hd := det_frameColumn_pos hF hψ (planePoint b)
    rw [Fin.sum_univ_three, hz.1, hz.2, mul_zero, mul_zero, add_zero, add_zero] at e0
    have hV0 := (mul_eq_zero.1 e0).resolve_right hneg.ne
    rw [chartQuotient, hV0, Complex.ofReal_zero, zero_mul, zero_div, add_zero]
    intro h1
    have h2 : frameColumn F ψ 0 (planePoint b) 1 = 0 := congrArg Complex.re h1
    have h3 : frameColumn F ψ 0 (planePoint b) 2 = 0 := neg_eq_zero.1 (congrArg Complex.im h1)
    rw [hV0, h2, h3] at hd
    simp at hd

end FurtherProofs.KuperbergFramed
