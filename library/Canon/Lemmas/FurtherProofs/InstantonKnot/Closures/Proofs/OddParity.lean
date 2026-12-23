/-
The odd curve in the closure of a knot exterior has the parity of curves off the exterior.
-/
import Canon.Lemmas.InstantonFloer.Admissible.Dual.Proofs.Homotopic
import Canon.Lemmas.InstantonFloer.Admissible.SameParity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Proofs.OneGenus
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.SeifertCurve

/-!
# The parity of the odd curve

In the closure of a knot exterior by an annulus the odd curve can be moved into the surface and the
annulus.  So it crosses the closed surfaces in the interior of the exterior an even number of times,
like the curves that miss the exterior.

## Main results

* `InstantonKnot.homotopic_graphMap`: homotopic curves in the closure.
* `InstantonKnot.meetSurfacesWithSameParity_oddCircle`: the parity.
-/

open Set Function Real
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior InstantonFloer.Admissible

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The line between two points of the circle that are not opposite misses zero. -/
private theorem line_ne_zero {a b : Circle} (h : (a : ℂ) + b ≠ 0) (t : I) :
    (1 - t : ℝ) * (a : ℂ) + (t : ℝ) * (b : ℂ) ≠ 0 := fun h0 => by
  have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
  rw [norm_neg, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 t.2.2),
    Real.norm_of_nonneg t.2.1] at h1
  have h2 : (t : ℝ) = 1 / 2 := by linarith
  rw [h2] at h0
  refine h ?_
  push_cast at h0
  linear_combination 2 * h0

/-- The curve in the closure over the second circle of the torus with the last coordinate `b`. -/
def graphMap (b : C(Circle, Circle)) (hb : ∀ z : Circle, 1 / 2 < (z : ℂ).re → (b z : ℂ).re < 0) :
    C(Circle, Closed T) :=
  ⟨fun z ↦ (gluing T).inr ⟨_, torusPoint_pi_mem_piece (hb z)⟩, (gluing T).continuous_inr.comp
    ((continuous_torusPoint.comp (continuous_const.prodMk
      (continuous_id.prodMk b.continuous))).subtype_mk _)⟩

/-- Two such curves are homotopic if their last coordinates are nowhere opposite. -/
theorem homotopic_graphMap {b b' : C(Circle, Circle)}
    {hb : ∀ z : Circle, 1 / 2 < (z : ℂ).re → (b z : ℂ).re < 0}
    {hb' : ∀ z : Circle, 1 / 2 < (z : ℂ).re → (b' z : ℂ).re < 0}
    (h : ∀ z, (b z : ℂ) + b' z ≠ 0) : (graphMap T b hb).Homotopic (graphMap T b' hb') := by
  let H (p : I × Circle) : ℂ := (1 - p.1 : ℝ) * (b p.2 : ℂ) + (p.1 : ℝ) * (b' p.2 : ℂ)
  have hH (p) : H p ≠ 0 := line_ne_zero (h p.2) p.1
  have hHc : Continuous H := by fun_prop
  have hc : Continuous fun p ↦ phase (H p) := continuous_iff_continuousAt.2 fun p ↦
    (contMDiffAt_phase (hH p)).continuousAt.comp hHc.continuousAt
  have hr (p : I × Circle) (hp : 1 / 2 < (p.2 : ℂ).re) : (phase (H p) : ℂ).re < 0 := by
    rw [coe_phase (hH p), Complex.div_ofReal_re]
    refine div_neg_of_neg_of_pos ?_ (norm_pos_iff.2 (hH p))
    have h1 := hb _ hp
    have h2 := hb' _ hp
    simp only [H, Complex.add_re, Complex.re_ofReal_mul]
    rcases p.1.2.1.eq_or_lt with h0 | h0
    · rw [← h0]
      linarith
    · nlinarith [mul_neg_of_pos_of_neg h0 h2, sub_nonneg.2 p.1.2.2]
  have hp (z : Circle) : phase z = z := by simpa using phase_ofReal_mul one_pos z
  exact ⟨{
    toFun p := (gluing T).inr ⟨_, torusPoint_pi_mem_piece (hr p)⟩
    continuous_toFun := (gluing T).continuous_inr.comp ((continuous_torusPoint.comp
      (continuous_const.prodMk (continuous_snd.prodMk hc))).subtype_mk _)
    map_zero_left z := congrArg (gluing T).inr (Subtype.ext (by simp [H, hp]))
    map_one_left z := congrArg (gluing T).inr (Subtype.ext (by simp [H, hp])) }⟩

/-- The collapse of a point of the circle is not opposite to it. -/
theorem collapse_add_ne_zero (z : Circle) : collapse 1 (z : ℂ) + z ≠ 0 := fun h ↦ by
  have h1 := collapse_mul_conj_mem_slitPlane one_pos le_rfl (Circle.norm_coe z)
  rw [eq_neg_of_add_eq_zero_left h, neg_mul, Complex.mul_conj', Circle.norm_coe] at h1
  norm_num [Complex.mem_slitPlane_iff] at h1

/-- The curve over the second circle of the torus with a smooth last coordinate, as a knot. -/
def graphKnot (b : C^∞⟮𝓡 1, Circle; 𝓡 1, Circle⟯)
    (hb : ∀ z : Circle, 1 / 2 < (z : ℂ).re → (b z : ℂ).re < 0) : Knot.Link (𝓡 3) (Closed T) 1 :=
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun t : ℝ ↦
      (⟨_, torusPoint_pi_mem_piece (hb (Circle.exp t))⟩ : piece) :=
    Manifold.contMDiff_opens_iff.2 fun t ↦ contMDiffAt_torusPoint contMDiffAt_const
      (contMDiff_circleExp t) ((b.contMDiff.comp contMDiff_circleExp) t)
  { toFun := fun _ t ↦ graphMap T b hb (Circle.exp t)
    contMDiff' := fun _ ↦ ((gluing T).contMDiff_inr (isSmooth_gluing T)).comp hc
    periodic' := fun _ t ↦ congrArg (graphMap T b hb) (Circle.exp_add_two_pi t)
    mfderiv_ne_zero' := fun _ t h ↦ mfderiv_inr_ne_zero T (k := 1)
      (hc.mdifferentiableAt (by simp)) (fun s ↦ torusCoord_one _ _ _)
      (by exact DFunLike.congr_fun h 1)
    injective' := fun i j s t h ↦ by
      have h1 := congrArg (fun y : piece ↦ torusCoord 1 y.1) ((gluing T).inr_injective h)
      simp only [torusCoord_one] at h1
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
      exact ⟨Subsingleton.elim i j, m, by rw [hm]; ring⟩ }

/-- The last coordinate of a curve in the surface and the annulus. -/
def sideAngle (z : Circle) : Circle := Circle.exp π * oddAngle (Circle.exp π * z)

/-- The last coordinate of this curve is the collapse of the opposite point. -/
theorem coe_sideAngle (z : Circle) : (sideAngle z : ℂ) = collapse 1 (-z : ℂ) := by
  simp [sideAngle, coe_oddAngle, Complex.exp_pi_mul_I]

/-- Over the exterior the curve lies in the surface. -/
theorem sideAngle_of_re_nonneg {z : Circle} (hz : 0 ≤ (z : ℂ).re) : sideAngle z = Circle.exp π := by
  rw [sideAngle, oddAngle_of_re_nonpos (by simpa [Complex.exp_pi_mul_I] using hz), mul_one]

/-- The last coordinates of the two curves are smooth. -/
theorem contMDiff_sideAngle : ContMDiff (𝓡 1) (𝓡 1) ∞ sideAngle :=
  contMDiff_const.mul (contMDiff_oddAngle.comp (contMDiff_const.mul contMDiff_id))

/-- **The parity of the odd curve**: it is that of the curves off the exterior. -/
theorem meetSurfacesWithSameParity_oddCircle [CompactSpace M] {oM : Manifold.Orientation (𝓡 3) M}
    {T : Knot.Tube K} (hT : T.PreservesOrientation oM)
    {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl)
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H'}
    {Y' : Type*} [TopologicalSpace Y'] [ChartedSpace H' Y'] [IsManifold I' ∞ Y'] {n : ℕ}
    (L : Knot.Link I' Y' n) {j : Shell T → Y'}
    (hj : ContMDiffOn (𝓡∂ 3) I' ∞ j ((𝓡∂ 3).interior (Shell T)))
    (hL : ∀ x ∈ (𝓡∂ 3).interior (Shell T), j x ∉ L.carrier) :
    MeetSurfacesWithSameParity (𝓡∂ 3) (𝓡 3) I' (annulusClosure hT hY).inclM (range (oddCircle T)) j
      L.carrier := by
  have e1 (z : Circle) : (Circle.exp π * z : Circle) = (-z : ℂ) := by
    rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul]
  have h1 (z : Circle) (hz : 1 / 2 < (z : ℂ).re) : ((Circle.exp π * z : Circle) : ℂ).re < 0 := by
    rw [e1, Complex.neg_re]
    linarith
  have h2 (z : Circle) (hz : 1 / 2 < (z : ℂ).re) : (sideAngle z : ℂ).re < 0 := by
    rw [sideAngle_of_re_nonneg (by linarith), Circle.coe_exp, Complex.exp_pi_mul_I]
    norm_num
  have := (annulusClosure hT hY).isOfType.compactSpace
  let c₀ : C^∞⟮𝓡 1, Circle; 𝓡 1, Circle⟯ := ⟨oddAngle, contMDiff_oddAngle⟩
  let c₁ : C(Circle, Circle) := ⟨fun z ↦ Circle.exp π * z, by fun_prop⟩
  let c₂ : C^∞⟮𝓡 1, Circle; 𝓡 1, Circle⟯ := ⟨sideAngle, contMDiff_sideAngle⟩
  have e : (graphKnot T c₀ fun _ ↦ re_oddAngle_neg).carrier = range (oddCircle T) :=
    (iUnion_const _).trans (Circle.exp_surjective.range_comp (oddCircle T))
  rw [← e]
  refine meetSurfacesWithSameParity_of_homotopic oY (L' := graphKnot T c₂ h2)
    (c := fun _ ↦ graphMap T c₀ fun _ ↦ re_oddAngle_neg) (c' := fun _ ↦ graphMap T c₂ h2)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ (homotopic_graphMap T (b' := c₁) (hb' := h1) fun z ↦ ?_).trans
      (homotopic_graphMap T fun z ↦ ?_)) (contMDiffOn_inclM_interior _) hj L (fun x hx h ↦ ?_) hL
  · show (oddAngle z : ℂ) + (Circle.exp π * z : Circle) ≠ 0
    rw [e1, coe_oddAngle, ← neg_add, neg_ne_zero]
    exact collapse_add_ne_zero z
  · show ((Circle.exp π * z : Circle) : ℂ) + sideAngle z ≠ 0
    rw [coe_sideAngle, ← e1, add_comm]
    exact collapse_add_ne_zero _
  · obtain ⟨_, t, ht⟩ := mem_iUnion.1 h
    have h3 := (inr_mem_range_inclM_iff _).1 ⟨x, ht.symm⟩
    rw [torusCoord_one] at h3
    refine dual_inclM_ne_one (annulusClosure hT hY) hx ?_
    rw [← ht]
    exact (surfaceDual_inr_eq_one_iff T _).2 ((torusCoord_two _ _ _).trans
      (sideAngle_of_re_nonneg h3))

end FurtherProofs.InstantonKnot
