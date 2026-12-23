/-
A curve in the closure of a knot exterior that runs through the annulus once.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.MiddleCircle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A curve through the annulus of a closure

In the closure of a knot exterior by an annulus there is a circle that crosses the surface once, in
the part that comes from the exterior, and runs through the middle of the annulus along one of its
radial arcs.

## Main definitions and results

* `InstantonKnot.mem_piece_of_re_le`: points of the torus that are not taken out.
* `InstantonKnot.oddCircle`: the curve.
* `InstantonKnot.meetsOddly_oddCircle`: it crosses the surface once.
-/

open Set Filter Topology Real Function
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior InstantonFloer.Admissible

attribute [local instance] finrank_real_complex_fact'

/-- The part of the torus that is taken out lies near the square of half the size. -/
theorem coord_of_notMem_piece {y : T3} (hy : y ∉ piece) :
    1 / 2 < (torusCoord 1 y : ℂ).re ∧ 0 ≤ (torusCoord 2 y : ℂ).re := by
  obtain ⟨⟨p, w⟩, ⟨-, hu, hv, hL⟩, rfl⟩ := not_not.1 hy
  dsimp only at hu hv hL ⊢
  have e : 1 - squareLevel w = (1 - w.re ^ 2) * (1 - w.im ^ 2) := by rw [squareLevel]; ring
  have hπ := pi_lt_d2
  have h0 := pi_pos
  constructor
  · rw [squareInTorus, torusCoord_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    refine lt_of_lt_of_le ?_ (one_sub_sq_div_two_le_cos (x := π / 2 * w.re))
    have h1 : w.re ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg w.im]
    have h2 : π ^ 2 ≤ 10 := by nlinarith
    nlinarith [sq_nonneg w.re, mul_le_mul h2 h1 (sq_nonneg _) (by norm_num)]
  · rw [squareInTorus, torusCoord_two, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    have h1 : w.im ^ 2 ≤ (1 / 2) ^ 2 := by nlinarith [sq_nonneg w.re]
    obtain ⟨h2, h3⟩ := abs_le.1 (abs_le_of_sq_le_sq h1 (by norm_num))
    exact cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩

/-- Where the second coordinate is off the square of half the size, the torus is kept. -/
theorem mem_piece_of_re_le {y : T3} (hy : (torusCoord 1 y : ℂ).re ≤ 1 / 2) : y ∈ piece :=
  by_contra fun h ↦ (coord_of_notMem_piece h).1.not_ge hy

/-- The collapse of a point of the circle is not zero. -/
theorem neg_collapse_ne_zero (z : Circle) : -collapse 1 (z : ℂ) ≠ 0 :=
  neg_ne_zero.2 (norm_ne_zero_iff.1
    ((norm_collapse one_pos le_rfl (Circle.norm_coe z)).trans_ne one_ne_zero))

/-- The last coordinate of the odd curve. -/
def oddAngle (z : Circle) : Circle := phase (-collapse 1 (z : ℂ))

/-- The last coordinate is opposite to the collapse. -/
theorem coe_oddAngle (z : Circle) : (oddAngle z : ℂ) = -collapse 1 (z : ℂ) := by
  rw [oddAngle, coe_phase (neg_collapse_ne_zero z), norm_neg,
    norm_collapse one_pos le_rfl (Circle.norm_coe z), Complex.ofReal_one, div_one]

/-- Over the annulus the last coordinate is constant. -/
theorem oddAngle_of_re_nonpos {z : Circle} (hz : (z : ℂ).re ≤ 0) : oddAngle z = 1 :=
  Circle.ext <| by
    rw [coe_oddAngle, collapse_of_re_le one_pos (by linarith), neg_neg, Circle.coe_one]

/-- The last coordinate is smooth. -/
theorem contMDiff_oddAngle : ContMDiff (𝓡 1) (𝓡 1) ∞ oddAngle := fun z ↦ by
  have h1 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z ↦ -collapse 1 z) (z : ℂ) :=
    (contDiffAt_collapse one_pos le_rfl (Circle.norm_coe z)).neg.contMDiffAt
  exact (contMDiffAt_phase (neg_collapse_ne_zero z)).comp z
    (h1.comp z (contMDiff_coe_sphere z))

/-- Off the annulus the last coordinate has a negative real part. -/
theorem re_oddAngle_neg {z : Circle} (h : 1 / 2 < (z : ℂ).re) : (oddAngle z : ℂ).re < 0 := by
  rw [coe_oddAngle, Complex.neg_re, collapse, Complex.smul_re, smul_eq_mul, collapseVec_re,
    collapseCutoff, sub_self, sub_zero, div_one, neg_neg_iff_pos]
  exact mul_pos
    (inv_pos.2 (norm_pos_iff.2 (collapseVec_ne_zero one_pos le_rfl (Circle.norm_coe z))))
    (sub_pos.2 (by linarith [half_lt_smoothTransition h]))

/-- A point of the torus over the second circle, in the part that is kept. -/
theorem torusPoint_pi_mem_piece {z b : Circle} (h : 1 / 2 < (z : ℂ).re → (b : ℂ).re < 0) :
    torusPoint (Circle.exp π) z b ∈ piece := by_contra fun h' ↦ by
  obtain ⟨h1, h2⟩ := coord_of_notMem_piece h'
  rw [torusCoord_one] at h1
  rw [torusCoord_two] at h2
  exact (h h1).not_ge h2

/-- A point of the odd curve. -/
def oddPoint (z : Circle) : piece :=
  ⟨torusPoint (Circle.exp π) z (oddAngle z), torusPoint_pi_mem_piece re_oddAngle_neg⟩

/-- The curve is smooth. -/
theorem contMDiff_oddPoint : ContMDiff (𝓡 1) (𝓡 3) ∞ oddPoint :=
  Manifold.contMDiff_opens_iff.2 fun z ↦
    contMDiffAt_torusPoint contMDiffAt_const contMDiffAt_id (contMDiff_oddAngle z)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- A curve in the piece along which a coordinate moves is immersed. -/
theorem mfderiv_inr_ne_zero {δ : ℝ → piece} {t : ℝ} {k : Fin 3}
    (hδ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) δ t) (h : ∀ s, torusCoord k (δ s).1 = Circle.exp s) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s ↦ (gluing T).inr (δ s)) t (1 : ℝ) ≠ 0 := by
  have hi := ((gluing T).isLocalDiffeomorphAt_inr (isSmooth_gluing T) (δ t))
  have h1 : Injective (mfderiv (𝓡 3) (𝓡 3) (gluing T).inr (δ t)) :=
    (hi.mfderivToContinuousLinearEquiv (by simp)).injective
  have h2 := DFunLike.congr_fun (mfderiv_comp t (hi.contMDiffAt.mdifferentiableAt (by simp)) hδ)
    (1 : ℝ)
  have hf : MDifferentiableAt (𝓡 3) (𝓡 1) (fun y : piece ↦ torusCoord k y.1) (δ t) :=
    ((contMDiff_torusCoord k).comp contMDiff_subtype_val).mdifferentiableAt (by simp)
  have h3 := DFunLike.congr_fun (mfderiv_comp t hf hδ) (1 : ℝ)
  have h4 : Injective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t) :=
    ((Manifold.isLocalDiffeomorph_circleExp (n := ∞) t).mfderivToContinuousLinearEquiv
      (by simp)).injective
  intro h0
  have h5 : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) δ t (1 : ℝ) = 0 := h1 (h2.symm.trans (h0.trans (map_zero _).symm))
  rw [show (fun y : piece ↦ torusCoord k y.1) ∘ δ = Circle.exp from funext h] at h3
  refine one_ne_zero (α := ℝ) (h4 (h3.trans ?_))
  refine (congrArg (mfderiv (𝓡 3) (𝓡 1) (fun y : piece ↦ torusCoord k y.1) (δ t)) h5).trans ?_
  exact (map_zero _).trans (map_zero (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t)).symm

/-- **The odd curve**: it runs through the annulus once. -/
def oddCircle : C^∞⟮𝓡 1, Circle; 𝓡 3, Closed T⟯ :=
  ⟨fun z ↦ (gluing T).inr (oddPoint z),
    ((gluing T).contMDiff_inr (isSmooth_gluing T)).comp contMDiff_oddPoint⟩

/-- Over the annulus the curve is a radial arc. -/
theorem inr_mem_range_oddCircle_iff (y : piece) (hy : (torusCoord 1 y.1 : ℂ).re ≤ 0) :
    (gluing T).inr y ∈ range (oddCircle T) ↔
      torusCoord 0 y.1 = Circle.exp π ∧ torusCoord 2 y.1 = 1 := by
  constructor
  · rintro ⟨z, hz⟩
    obtain rfl := (gluing T).inr_injective hz
    rw [oddPoint, torusCoord_one] at hy
    exact ⟨torusCoord_zero _ _ _, (torusCoord_two _ _ _).trans (oddAngle_of_re_nonpos hy)⟩
  · rintro ⟨h0, h2⟩
    refine ⟨torusCoord 1 y.1, congrArg (gluing T).inr (Subtype.ext ?_)⟩
    conv_rhs => rw [← torusPoint_torusCoord y.1, h0, h2]
    exact congrArg (torusPoint _ _) (oddAngle_of_re_nonpos hy)

/-- The curve crosses the surface of the closure once. -/
theorem surfaceDual_oddCircle_eq_one_iff (z : Circle) :
    surfaceDual T (oddCircle T z) = 1 ↔ z = 1 := by
  refine (surfaceDual_inr_eq_one_iff T _).trans ?_
  show torusCoord 2 (torusPoint _ _ _) = _ ↔ _
  rw [torusCoord_two, ← Circle.coe_inj, coe_oddAngle, Circle.coe_exp, Complex.exp_pi_mul_I, neg_inj,
    collapse_eq_one_iff one_pos le_rfl (Circle.norm_coe z), Circle.coe_eq_one]

/-- Near the surface the dual function along the curve is the collapse. -/
theorem surfaceDual_oddCircle_eventuallyEq :
    (fun z ↦ surfaceDual T (oddCircle T z)) =ᶠ[𝓝 1] fun z ↦ collapse 1 (z : ℂ) := by
  have h1 : (oddPoint 1).1 ∉ squareSublevel (1 / 2) := fun h ↦ by
    have h2 := ((mem_squareSublevel_iff (by norm_num)).1 h).1.2
    rw [oddPoint, torusCoord_two, coe_oddAngle, Circle.coe_one, collapse_one one_pos,
      Complex.mem_slitPlane_iff] at h2
    norm_num at h2
  have hc : Continuous fun z ↦ (oddPoint z).1 :=
    continuous_subtype_val.comp contMDiff_oddPoint.continuous
  filter_upwards [hc.continuousAt.eventually ((isClosed_squareSublevel _).isOpen_compl.mem_nhds h1)]
    with z hz
  refine (glueFun_inr T (fun x hx ↦ innerDual_toPiece T hx) (oddPoint z)).trans ?_
  rw [innerDual_of_notMem hz, oddPoint, torusCoord_two, coe_oddAngle, neg_neg]

/-- The curve is transverse to the surface of the closure. -/
theorem isTransverseCurve_oddCircle :
    IsTransverseCurve (𝓡 3) (surfaceDual T) (range (oddCircle T)) := by
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s : ℝ ↦ oddPoint (Circle.exp s) :=
    contMDiff_oddPoint.comp contMDiff_circleExp
  have hi : Injective (oddCircle T) := fun z z' h ↦ by
    have h1 := congrArg (fun y : piece ↦ torusCoord 1 y.1) ((gluing T).inr_injective h)
    simpa only [oddPoint, torusCoord_one] using h1
  refine ⟨1, fun _ ↦ oddCircle T, fun _ ↦ ((oddCircle T).contMDiff.continuous.isClosedEmbedding
    hi).isEmbedding, fun i j h ↦ absurd (Subsingleton.elim i j) h, (iUnion_const _).symm, fun _ t ↦
    ⟨mfderiv_inr_ne_zero T (k := 1) (hc.mdifferentiableAt (by simp)) fun s ↦ torusCoord_one _ _ _,
      fun h1 ↦ ?_⟩⟩
  have h2 := (surfaceDual_oddCircle_eq_one_iff T _).1 h1
  refine angularForm_ne_zero_of_hasDerivAt_im (γ := fun s ↦ oddCircle T (Circle.exp s)) one_ne_zero
    (((oddCircle T).contMDiff.comp contMDiff_circleExp).mdifferentiable (by simp) t)
    ((contMDiff_surfaceDual T).mdifferentiable (by simp) _) h1 ?_
  refine HasDerivAt.congr_of_eventuallyEq ?_ (((h2 ▸ Circle.exp.continuous.tendsto t).eventually
    (surfaceDual_oddCircle_eventuallyEq T)).mono fun s hs ↦ congrArg Complex.im hs)
  refine (HasFDerivAt.comp_hasDerivAt t (by rw [h2]; exact hasFDerivAt_im_collapse one_pos)
    (hasDerivAt_circleExp t)).congr_deriv ?_
  rw [h2]
  simp

/-- **The curve crosses the surface of the closure once.** -/
theorem meetsOddly_oddCircle [CompactSpace M] {oM : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube K}
    (hT : T.PreservesOrientation oM) {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl) :
    MeetsOddly (annulusClosure hT hY).fibreSurface (range (oddCircle T)) := by
  refine ⟨isTransverseCurve_oddCircle T, ?_⟩
  show Odd (range (oddCircle T) ∩ {y | surfaceDual T y = 1}).ncard
  rw [ncard_eq_one.2 ⟨oddCircle T 1, Subset.antisymm ?_ ?_⟩]
  · exact odd_one
  · rintro _ ⟨⟨z, rfl⟩, hz⟩
    rw [(surfaceDual_oddCircle_eq_one_iff T z).1 hz]
    rfl
  · rintro _ rfl
    exact ⟨mem_range_self _, (surfaceDual_oddCircle_eq_one_iff T 1).2 rfl⟩

end FurtherProofs.InstantonKnot
