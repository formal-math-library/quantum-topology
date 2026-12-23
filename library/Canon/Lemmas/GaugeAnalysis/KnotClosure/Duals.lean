/-
The two circle-valued functions on the closed manifold of a knot.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Glued
import Canon.Lemmas.GaugeAnalysis.SeifertMap.Collapse
import Canon.Manifold.Period
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Dual functions on the closed manifold

The surface `b = -1` of the torus piece is the regular fibre over `1` of a function to the circle
that is `-1` far from the shell, and a function to the circle on the exterior that depends only on
the direction in the shell extends over the piece as a function of the first coordinate.

## Main definitions and results

* `GaugeAnalysis.KnotClosure.surfaceDual`: the function dual to the surface, with its fibre.
* `GaugeAnalysis.KnotClosure.cappedFun`: the extension of a function of the exterior.
* `GaugeAnalysis.KnotClosure.angularForm_comp`, `GaugeAnalysis.KnotClosure.angularForm_ne_zero_of_curve`:
  the angular form of a composite and a test of regularity by a curve.
-/

open Set Filter Topology Real Function
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

open KnotExterior

attribute [local instance] finrank_real_complex_fact'

section Angular

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']

/-- The angular form of a composite at a vector is that at the image of the vector. -/
theorem angularForm_comp {f : N → N'} {F : N' → ℂ} {x : N}
    (hF : MDifferentiableAt I' 𝓘(ℝ, ℂ) F (f x)) (hf : MDifferentiableAt I I' f x)
    (v : TangentSpace I x) :
    Manifold.angularForm I (F ∘ f) x (fun _ => v) =
      Manifold.angularForm I' F (f x) (fun _ => mfderiv I I' f x v) := by
  exact congrArg (fun a : ℂ => (2 * Real.pi)⁻¹ * ((starRingEnd ℂ) (F (f x)) * a).im)
    (DFunLike.congr_fun (mfderiv_comp x hF hf) v)

/-- The angular form of `- exp (π i h)` is half the differential of `h`. -/
theorem angularForm_neg_exp {h : N → ℝ} {x : N} (hh : MDifferentiableAt I 𝓘(ℝ, ℝ) h x)
    (v : TangentSpace I x) :
    Manifold.angularForm I (fun y => -(Circle.exp (π * h y) : ℂ)) x (fun _ => v) =
      (1 / 2) * mvfderiv I h x v := by
  set e : ℝ → ℂ := fun s => -(Circle.exp (π * s) : ℂ)
  have hd : HasDerivAt e (-(Circle.exp (π * h x) : ℂ) * ((π : ℂ) * Complex.I)) (h x) := by
    have h1 := (((hasDerivAt_id (h x)).const_mul π).ofReal_comp.mul_const Complex.I).cexp.neg
    refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp [e, Circle.coe_exp]
    · simp [Circle.coe_exp]
  have he : mvfderiv I (e ∘ h) x v =
      (mvfderiv I h x v) • (e (h x) * ((π : ℂ) * Complex.I)) := by
    refine (DFunLike.congr_fun (mfderiv_comp x hd.differentiableAt.mdifferentiableAt hh) v).trans ?_
    show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) e (h x) (mvfderiv I h x v) = _
    rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv]
    rfl
  show (2 * π)⁻¹ * ((starRingEnd ℂ) (e (h x)) * mvfderiv I (e ∘ h) x v).im = _
  rw [he]
  have hn : (starRingEnd ℂ) (e (h x)) * e (h x) = 1 := by
    rw [mul_comm, Complex.mul_conj', show ‖e (h x)‖ = 1 from (norm_neg _).trans (Circle.norm_coe _)]
    norm_num
  rw [Complex.real_smul, show (starRingEnd ℂ) (e (h x)) *
      ((mvfderiv I h x v : ℂ) * (e (h x) * ((π : ℂ) * Complex.I))) =
      (mvfderiv I h x v : ℂ) * ((starRingEnd ℂ) (e (h x)) * e (h x)) * π * Complex.I by ring, hn]
  simp
  field_simp

/-- A function whose values along a curve turn with non-zero speed has non-zero angular form. -/
theorem angularForm_ne_zero_of_curve {F : N → ℂ} {γ : ℝ → N} {c : ℂ} (hc : ‖c‖ = 1)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0) (hF : MDifferentiableAt I 𝓘(ℝ, ℂ) F (γ 0))
    (h : F ∘ γ =ᶠ[𝓝 0] fun s => c * Circle.exp s) :
    Manifold.angularForm I F (γ 0) ≠ 0 := by
  intro h0
  have h1 := angularForm_comp hF hγ (1 : ℝ)
  rw [h0] at h1
  have h2 : Manifold.angularForm 𝓘(ℝ, ℝ) (F ∘ γ) 0 (fun _ => (1 : ℝ)) =
      (2 * π)⁻¹ * ((starRingEnd ℂ) c * (c * Complex.I)).im := by
    have hF0 : (F ∘ γ) 0 = c := by simpa using h.self_of_nhds
    have hd : HasDerivAt (fun s : ℝ => c * (Circle.exp s : ℂ)) (c * Complex.I) 0 := by
      have h1 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I).cexp).const_mul c
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)).congr_deriv ?_
      · simp [Circle.coe_exp]
      · simp
    have he : mvfderiv 𝓘(ℝ, ℝ) (F ∘ γ) 0 (1 : ℝ) = c * Complex.I := by
      show mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (F ∘ γ) 0 (1 : ℝ) = _
      rw [mfderiv_eq_fderiv, h.fderiv_eq, hd.hasFDerivAt.fderiv]
      exact one_smul ℝ _
    show (2 * π)⁻¹ * ((starRingEnd ℂ) ((F ∘ γ) 0) *
      mvfderiv 𝓘(ℝ, ℝ) (F ∘ γ) 0 (1 : ℝ)).im = _
    rw [he, hF0]
  have h3 : (0 : ℝ) = (2 * π)⁻¹ * ((starRingEnd ℂ) c * (c * Complex.I)).im := h1.symm.trans h2
  rw [← mul_assoc, Complex.conj_mul', hc] at h3
  simp [Real.pi_ne_zero] at h3

end Angular

/-- The cut-off of the levels: `0` up to `1/3` and `1` from `1/2`. -/
def levelCut (σ : ℝ) : ℝ := Real.smoothTransition (6 * σ - 2)

/-- The cut-off is smooth. -/
theorem contDiff_levelCut : ContDiff ℝ ∞ levelCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The cut-off vanishes up to `1/3`. -/
theorem levelCut_of_le {σ : ℝ} (h : σ ≤ 1 / 3) : levelCut σ = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off is `1` from `1/2`. -/
theorem levelCut_of_ge {σ : ℝ} (h : 1 / 2 ≤ σ) : levelCut σ = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Minus the exponential of a number of absolute value below `1` is not `1`. -/
theorem neg_exp_ne_one {h : ℝ} (hh : |h| < 1) : -(Circle.exp (π * h) : ℂ) ≠ 1 := by
  intro e
  obtain ⟨h0, h1⟩ := abs_lt.1 hh
  have := congrArg Complex.arg (neg_eq_iff_eq_neg.1 e)
  rw [Circle.arg_exp (by nlinarith [pi_pos]) (by nlinarith [pi_pos]), Complex.arg_neg_one] at this
  nlinarith [pi_pos]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The height in the square of a point, cut off away from the boundary of the shell. -/
def squareHeight (y : M) : ℝ := levelCut (shellLevel T y) * (shellSquare T y).im

/-- On the exterior the height is at most `1` in absolute value, and below it off the boundary. -/
theorem abs_squareHeight_le {y : M} (hy : y ∈ T.exterior) :
    |squareHeight T y| ≤ 1 ∧ (shellLevel T y < 1 → |squareHeight T y| < 1) := by
  have hc0 : 0 ≤ levelCut (shellLevel T y) := Real.smoothTransition.nonneg _
  have hc1 : levelCut (shellLevel T y) ≤ 1 := Real.smoothTransition.le_one _
  by_cases h : y ∈ range (T 0)
  · obtain ⟨⟨t, w⟩, rfl⟩ := h
    obtain ⟨h0, h1⟩ := inv_sq_mem (T.apply_mem_exterior_iff.1 hy)
    obtain ⟨-, hv, hlt⟩ := squarePoint_mem h0 h1 (circle_re_sq_add (Circle.exp t))
    rw [(shell_data T).1] at hc0 hc1
    rw [squareHeight, (shell_data T).1, (shell_data T).2, abs_mul, abs_of_nonneg hc0]
    exact ⟨mul_le_one₀ hc1 (abs_nonneg _) ((sq_le_one_iff_abs_le_one _).1 hv), fun hl =>
      (mul_le_of_le_one_left (abs_nonneg _) hc1).trans_lt
        ((sq_lt_one_iff_abs_lt_one _).1 (hlt hl).2)⟩
  · have hd : discCoord T y = 0 := extend_apply' _ _ _ h
    simp [squareHeight, shellLevel, hd, levelCut_of_le (show (0 : ℝ) ≤ 1 / 3 by norm_num)]

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

omit [T2Space M] in
/-- The height is smooth near a point of the tube off the core and the corners. -/
theorem contMDiffAt_squareHeight_apply {t : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hd : 0 < 1 - 4 * (‖w‖ ^ 2)⁻¹ *
      ((Circle.exp t : ℂ).re ^ 2 * (Circle.exp t : ℂ).im ^ 2)) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (squareHeight T) (T 0 (t, w)) := by
  have h : ContDiffAt ℝ ∞ (fun a : ℝ × ℂ => levelCut a.1 * (squarePoint a.1 a.2).im)
      (shellLevel T (T 0 (t, w)), (angleCoord T (T 0 (t, w)) : ℂ)) := by
    rw [(shell_data T).1, angleCoord_apply]
    exact (contDiff_levelCut.contDiffAt.comp _ contDiffAt_fst).mul
      (Complex.imCLM.contDiff.contDiffAt.comp _ (contDiffAt_squarePoint (by positivity) hd))
  exact h.contMDiffAt.comp (T 0 (t, w)) ((contMDiffAt_shellLevel T hw).prodMk_space
    (contMDiff_coe_sphere.contMDiffAt.comp (T 0 (t, w))
      (contMDiffAt_angleCoord T (mem_range_self _))))

/-- The height is smooth on the complement of the closed tube. -/
theorem contMDiffAt_squareHeight {y : M} (hy : y ∈ exteriorInterior T) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (squareHeight T) y := by
  by_cases h : y ∈ range (T 0)
  · obtain ⟨⟨t, w⟩, rfl⟩ := h
    have hw := (apply_mem_exteriorInterior_iff T t w).1 hy
    exact contMDiffAt_squareHeight_apply T (norm_pos_iff.1 (one_pos.trans hw))
      (discriminant_pos (by positivity) (circle_re_sq_add _)
        (Or.inl (inv_lt_one_of_one_lt₀ (by nlinarith))))
  · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(T.isCompact_image_closedBall 0 2).isClosed.isOpen_compl.mem_nhds
      fun hc => h (image_subset_range _ _ hc)] with z hz
    rw [squareHeight, levelCut_of_le, zero_mul]
    by_cases hz' : z ∈ range (T 0)
    · obtain ⟨⟨t, w⟩, rfl⟩ := hz'
      have hw : 2 < ‖w‖ := not_le.1 fun hw => hz ⟨(t, w), ⟨trivial, by simpa using hw⟩, rfl⟩
      rw [(shell_data T).1, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    · simp [shellLevel, show discCoord T z = 0 from extend_apply' _ _ _ hz']

/-- The dual function on the complement of the closed tube. -/
def outerDual (x : exteriorInterior T) : ℂ := -(Circle.exp (π * squareHeight T x.1) : ℂ)

open Classical in
/-- The dual function on the torus. -/
def innerDual (y : T3) : ℂ :=
  if y ∈ openSquare then
    -(Circle.exp (π * (levelCut (squareLevel (squareCoord y)) * (squareCoord y).im)) : ℂ)
  else -(torusCoord 2 y : ℂ)

/-- Off the sublevel `1/2` the dual function is minus the last coordinate. -/
theorem innerDual_of_notMem {y : T3} (hy : y ∉ squareSublevel (1 / 2)) :
    innerDual y = -(torusCoord 2 y : ℂ) := by
  rw [innerDual]
  split_ifs with h
  · have hl : 1 / 2 ≤ squareLevel (squareCoord y) := le_of_lt <| not_le.1 fun hl =>
      hy ((mem_squareSublevel_iff (by norm_num)).2 ⟨h, hl⟩)
    conv_rhs => rw [← (squareCoord_mem h).2]
    rw [levelCut_of_ge hl, one_mul, squareInTorus, torusCoord_two]
  · rfl

/-- The dual function on the torus is smooth at the points of the piece. -/
theorem contMDiffAt_innerDual (y : piece) : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ innerDual y.1 := by
  by_cases hy : y.1 ∈ openSquare
  · have hz := contMDiffAt_squareCoord hy
    have hc : ContDiffAt ℝ ∞ (fun z : ℂ => π * (levelCut (squareLevel z) * z.im))
        (squareCoord y.1) := by
      have : ContDiff ℝ ∞ squareLevel :=
        ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub
          ((Complex.reCLM.contDiff.pow 2).mul (Complex.imCLM.contDiff.pow 2))
      exact (contDiff_const.mul ((contDiff_levelCut.comp this).mul
        Complex.imCLM.contDiff)).contDiffAt
    refine ((contMDiff_neg_complex.comp (contMDiff_coe_sphere.comp contMDiff_circleExp)).contMDiffAt.comp
      y.1 (hc.contMDiffAt.comp y.1 hz)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_openSquare.mem_nhds hy] with z hz
    rw [innerDual, if_pos hz]
    rfl
  · refine ((contMDiff_neg_complex.comp
      (contMDiff_coe_sphere.comp (contMDiff_torusCoord 2))).contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_squareSublevel (1 / 2)).isOpen_compl.mem_nhds
      fun h => hy ((mem_squareSublevel_iff (by norm_num)).1 h).1] with z hz
    exact innerDual_of_notMem hz
where
  contMDiff_neg_complex : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun z : ℂ => -z :=
    contDiff_neg.contMDiff

/-- The two dual functions agree on the shell. -/
theorem innerDual_toPiece {x : exteriorInterior T} (hx : x ∈ shellBand T) :
    innerDual (toPiece T x.1).1 = outerDual T x := by
  obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hx
  obtain ⟨hm, hc, hl⟩ := toTorus_mem_openSquare T (t := t) h₁
  rw [outerDual, squareHeight, ← e, coe_toPiece T h₁.le h₂, innerDual, if_pos hm, hl, hc,
    (shell_data T).1]

/-- The function dual to the surface. -/
def surfaceDual : Closed T → ℂ := glueFun T (outerDual T) fun y => innerDual y.1

/-- The dual function is smooth. -/
theorem contMDiff_surfaceDual : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (surfaceDual T) := by
  refine contMDiff_glueFun T (fun x => ?_)
    (fun y => (contMDiffAt_innerDual y).comp y (contMDiff_subtype_val y))
    fun x hx => innerDual_toPiece T hx
  exact ((contDiff_neg.contMDiff.comp (contMDiff_coe_sphere.comp
    (contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff))).contMDiffAt.comp _
      ((contMDiffAt_squareHeight T x.2).comp x (contMDiff_subtype_val x)))

/-- The dual function has values in the circle. -/
theorem norm_surfaceDual (p : Closed T) : ‖surfaceDual T p‖ = 1 := by
  obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
  · exact (norm_neg _).trans (Circle.norm_coe _)
  · show ‖glueFun T _ _ ((gluing T).inr y)‖ = 1
    rw [glueFun_inr T fun x hx => innerDual_toPiece T hx, innerDual]
    split_ifs <;> exact (norm_neg _).trans (Circle.norm_coe _)

/-- Inside the piece the fibre over `1` is the surface `b = -1`. -/
theorem surfaceDual_inr_eq_one_iff (y : piece) :
    surfaceDual T ((gluing T).inr y) = 1 ↔ torusCoord 2 y.1 = Circle.exp π := by
  rw [surfaceDual, glueFun_inr T fun x hx => innerDual_toPiece T hx, innerDual]
  have hb : ∀ b : Circle, -(b : ℂ) = 1 ↔ b = Circle.exp π := fun b => by
    rw [← Circle.coe_inj, Circle.coe_exp, Complex.exp_pi_mul_I, neg_eq_iff_eq_neg]
  split_ifs with h
  · obtain ⟨⟨-, hv⟩, he⟩ := squareCoord_mem h
    refine iff_of_false (neg_exp_ne_one ?_) fun e => ?_
    · rw [abs_mul, abs_of_nonneg (show 0 ≤ levelCut _ from Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans_lt
        ((sq_lt_one_iff_abs_lt_one _).1 hv)
    · rw [← he, squareInTorus, torusCoord_two] at e
      exact neg_exp_ne_one ((sq_lt_one_iff_abs_lt_one _).1 hv) ((hb _).2 e)
  · exact hb _

/-- The fibre over `1` of the dual function is the surface `b = -1` of the piece. -/
theorem surfaceDual_eq_one_iff (p : Closed T) :
    surfaceDual T p = 1 ↔
      p ∈ (gluing T).inr '' {y | torusCoord 2 y.1 = Circle.exp π} := by
  constructor
  · intro hp
    obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
    · refine absurd hp (neg_exp_ne_one ((abs_squareHeight_le T ?_).2 ?_))
      · exact (mem_exterior_iff T _).2 (le_of_lt x.2)
      · by_cases hr : x.1 ∈ range (T 0)
        · obtain ⟨⟨t, w⟩, e⟩ := hr
          have hw := (apply_mem_exteriorInterior_iff T t w).1 (e ▸ x.2)
          rw [← e, (shell_data T).1]
          exact inv_lt_one_of_one_lt₀ (by nlinarith)
        · simp [shellLevel, show discCoord T x.1 = 0 from extend_apply' _ _ _ hr]
    · exact ⟨y, (surfaceDual_inr_eq_one_iff T y).1 hp, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact (surfaceDual_inr_eq_one_iff T y).2 hy

/-- The surface is a regular fibre. -/
theorem surfaceDual_regular {p : Closed T} (hp : surfaceDual T p = 1) :
    Manifold.angularForm (𝓡 3) (surfaceDual T) p ≠ 0 := by
  obtain ⟨y, hy, rfl⟩ := (surfaceDual_eq_one_iff T p).1 hp
  intro h0
  set γ : ℝ → T3 := fun s => torusPoint (torusCoord 0 y.1) (torusCoord 1 y.1)
    (torusCoord 2 y.1 * Circle.exp s)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := fun s =>
    contMDiffAt_torusPoint contMDiffAt_const contMDiffAt_const
      ((contMDiff_const.mul contMDiff_circleExp) s)
  have hγ0 : γ 0 = y.1 := by simp [γ, torusPoint_torusCoord]
  have hnot : y.1 ∉ squareSublevel (1 / 2) := fun hs => by
    obtain ⟨hq, -⟩ := (mem_squareSublevel_iff (by norm_num)).1 hs
    obtain ⟨⟨-, hv⟩, he⟩ := squareCoord_mem hq
    replace hy : torusCoord 2 y.1 = Circle.exp π := hy
    rw [← he, squareInTorus, torusCoord_two] at hy
    refine neg_exp_ne_one ((sq_lt_one_iff_abs_lt_one _).1 hv) ?_
    rw [hy, Circle.coe_exp, Complex.exp_pi_mul_I, neg_neg]
  have hne : Manifold.angularForm (𝓡 3) innerDual (γ 0) ≠ 0 := by
    refine angularForm_ne_zero_of_curve (c := -(torusCoord 2 y.1 : ℂ))
      ((norm_neg _).trans (Circle.norm_coe _)) (hγ.mdifferentiableAt (by simp)) ?_ ?_
    · rw [hγ0]
      exact (contMDiffAt_innerDual y).mdifferentiableAt (by simp)
    · filter_upwards [hγ.continuous.continuousAt.eventually
        ((isClosed_squareSublevel _).isOpen_compl.mem_nhds (by rw [hγ0]; exact hnot))] with s hs
      rw [comp_apply, innerDual_of_notMem hs]
      simp [γ]
  rw [hγ0] at hne
  refine hne ?_
  have hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (surfaceDual T) ((gluing T).inr y) :=
    (contMDiff_surfaceDual T _).mdifferentiableAt (by simp)
  ext v
  obtain ⟨u, hu⟩ : ∃ u : TangentSpace (𝓡 3) y,
      mfderiv (𝓡 3) (𝓡 3) (Subtype.val : piece → T3) y u = v 0 := ⟨v 0, by
    rw [Manifold.mfderiv_opens_subtype_val]; rfl⟩
  have h1 := angularForm_comp (F := innerDual) ((contMDiffAt_innerDual y).mdifferentiableAt (by simp))
    ((contMDiff_subtype_val (n := ∞) y).mdifferentiableAt (by simp)) u
  have h2 := angularForm_comp hF
    ((((gluing T).contMDiff_inr (isSmooth_gluing T)) y).mdifferentiableAt (by simp)) u
  rw [show surfaceDual T ∘ (gluing T).inr = innerDual ∘ Subtype.val from
    funext fun z => glueFun_inr T (g := fun y => innerDual y.1)
      (fun x hx => innerDual_toPiece T hx) z, h0] at h2
  rw [show v = fun _ => v 0 from funext fun i => by rw [Fin.eq_zero i], ← hu, ← h1, h2]
  rfl

/-- The function of the exterior extended over the piece as a function of the first
coordinate. -/
def cappedFun (θ : M → ℂ) (g : ℂ → ℂ) : Closed T → ℂ :=
  glueFun T (fun x => θ x.1) fun y => g (torusCoord 0 y.1 : ℂ)

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- In the shell the direction of the disc coordinate is the first coordinate. -/
theorem torusCoord_zero_toTorus (t : ℝ) (w : ℂ) :
    torusCoord 0 (toTorus T (T 0 (t, w))) = phase w := by
  simp [toTorus, squareInTorus, discCoord_apply]

/-- The capped function on the piece. -/
theorem cappedFun_inr {θ : M → ℂ} {g : ℂ → ℂ}
    (hT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 2 → θ (T 0 (t, w)) = g (w / ‖w‖)) (y : piece) :
    cappedFun T θ g ((gluing T).inr y) = g (torusCoord 0 y.1 : ℂ) := by
  refine glueFun_inr T (fun x hx => ?_) y
  obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hx
  have hw : w ≠ 0 := norm_pos_iff.1 (one_pos.trans h₁)
  rw [← e, coe_toPiece T h₁.le h₂, torusCoord_zero_toTorus, coe_phase hw, hT t w hw h₂.le]

end GaugeAnalysis.KnotClosure

end
