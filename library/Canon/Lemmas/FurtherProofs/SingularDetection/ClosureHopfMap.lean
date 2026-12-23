/-
The Hopf map of the closure of a knot with a curve that crosses a torus once.
-/
import Canon.Lemmas.FurtherProofs.SingularDetection.ClosureCurve

/-!
# The Hopf map of the closure of a knot

The closure of a knot with its closed curve is described by a map to pairs of complex numbers other
than `0`: near the torus it is given by the first two coordinates, and away from it by the Seifert
map and a constant.

## Main results

* `FarTopology.Excision.contMDiffAt_closurePoint`: points given by their coordinates are smooth.
* `FurtherProofs.InstantonKnot.IsSeifertMap.exists_isHopfMap`: the map of the closure.
-/

open scoped Manifold ContDiff ComplexOrder
open Set Topology Metric Real Function Filter

noncomputable section

namespace FarTopology.Excision

open GaugeAnalysis.KnotClosure

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

/-- A point of the closure with given coordinates is smooth where they are. -/
theorem contMDiffAt_closurePoint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {f g h : N → Circle} {x : N} (hf : ContMDiffAt J (𝓡 1) ∞ f x)
    (hg : ContMDiffAt J (𝓡 1) ∞ g x) (hh : ContMDiffAt J (𝓡 1) ∞ h x)
    (hx : torusPoint (f x) (g x) (h x) ∈ piece) :
    ContMDiffAt J (𝓡 3) ∞ (fun z => closurePoint T (f z) (g z) (h z)) x := by
  have h1 := contMDiffAt_torusPoint hf hg hh
  refine ((gluing T).contMDiff_inr (isSmooth_gluing T)).contMDiffAt.comp x
    (Manifold.contMDiffWithinAt_opens_iff.2 (h1.congr_of_eventuallyEq ?_))
  filter_upwards [h1.continuousAt.eventually (piece.isOpen.mem_nhds hx)] with z hz
  exact congrArg Subtype.val (dif_pos (show torusPoint (f z) (g z) (h z) ∈ piece from hz))

end FarTopology.Excision

namespace FurtherProofs.InstantonKnot

open GaugeAnalysis GaugeAnalysis.KnotClosure FarTopology.Excision

attribute [local instance] finrank_real_complex_fact' Manifold.fact_finrank_euclideanSpace_succ

/-- The cut-off on the torus: `0` near the part that is taken out, and `1` where the second
coordinate is on the left or the third near `-1`. -/
private def torusCut (y : T3) : ℝ :=
  1 - smoothTransition (4 * (torusCoord 1 y : ℂ).re - 1) *
    smoothTransition (4 * (torusCoord 2 y : ℂ).re + 3)

/-- The cut-off is smooth. -/
private theorem contMDiff_torusCut : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ torusCut := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ × ℂ => 4 * z.1.re - 1 :=
    (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_fst)).sub contDiff_const
  have h2 : ContDiff ℝ ∞ fun z : ℂ × ℂ => 4 * z.2.re + 3 :=
    (contDiff_const.mul (Complex.reCLM.contDiff.comp contDiff_snd)).add contDiff_const
  have h : ContDiff ℝ ∞ fun z : ℂ × ℂ =>
      1 - smoothTransition (4 * z.1.re - 1) * smoothTransition (4 * z.2.re + 3) :=
    contDiff_const.sub ((smoothTransition.contDiff.comp h1).mul (smoothTransition.contDiff.comp h2))
  have hc : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y : T3 => (torusCoord k y : ℂ) := fun k =>
    contMDiff_coe_sphere.comp (contMDiff_torusCoord k)
  exact ContMDiff.comp (f := fun y : T3 => ((torusCoord 1 y : ℂ), (torusCoord 2 y : ℂ)))
    h.contMDiff ((hc 1).prodMk_space (hc 2))

/-- A function on the torus that changes from `u` near the part that is taken out to `v`. -/
private def blend (u v : T3 → ℂ) (y : T3) : ℂ := (1 - torusCut y) • u y + torusCut y • v y

/-- The function is smooth. -/
private theorem contMDiff_blend {u v : T3 → ℂ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ u)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ v) : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (blend u v) :=
  ((contMDiff_const.sub contMDiff_torusCut).smul hu).add (contMDiff_torusCut.smul hv)

/-- The cut-off is `1` where the second coordinate is on the left. -/
private theorem torusCut_of_re_nonpos {y : T3} (h : (torusCoord 1 y : ℂ).re ≤ 0) :
    torusCut y = 1 := by
  rw [torusCut, smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]

/-- The cut-off is `1` where the third coordinate is near `-1`. -/
private theorem torusCut_of_re_le {y : T3} (h : (torusCoord 2 y : ℂ).re ≤ -3 / 4) :
    torusCut y = 1 := by
  rw [torusCut, smoothTransition.zero_of_nonpos (x := 4 * (torusCoord 2 y : ℂ).re + 3)
    (by linarith), mul_zero, sub_zero]

/-- The cut-off has values between `0` and `1`. -/
private theorem torusCut_mem (y : T3) : torusCut y ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _)
    (smoothTransition.le_one _)), sub_le_self _ (mul_nonneg (smoothTransition.nonneg _)
      (smoothTransition.nonneg _))⟩

/-- The cut-off vanishes near the part that is taken out. -/
private theorem torusCut_squareInTorus (p : Circle) {z : ℂ} (hu : z.re ^ 2 ≤ 3 / 10)
    (hv : z.im ^ 2 ≤ 3 / 10) : torusCut (squareInTorus p z) = 0 := by
  have hπ := pi_lt_d2
  have h0 := pi_pos
  have h2 : π ^ 2 ≤ 10 := by nlinarith
  have ha : 1 / 2 ≤ (torusCoord 1 (squareInTorus p z) : ℂ).re := by
    rw [squareInTorus, torusCoord_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    refine le_trans ?_ (one_sub_sq_div_two_le_cos (x := π / 2 * z.re))
    nlinarith [sq_nonneg z.re, mul_le_mul h2 hu (sq_nonneg _) (by norm_num)]
  have hb : -1 / 2 ≤ (torusCoord 2 (squareInTorus p z) : ℂ).re := by
    rw [squareInTorus, torusCoord_two, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    refine le_trans ?_ (one_sub_sq_div_two_le_cos (x := π * z.im))
    nlinarith [sq_nonneg z.im, mul_le_mul h2 hv (sq_nonneg _) (by norm_num)]
  rw [torusCut, smoothTransition.one_of_one_le (by linarith),
    smoothTransition.one_of_one_le (by linarith), one_mul, sub_self]

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {F : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} {δ : ℝ}
  {θ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ}

/-- The cut-off vanishes near the boundary of the shell. -/
private theorem torusCut_toTorus {t : ℝ} {w : ℂ} (hw : 19 / 10 < ‖w‖) :
    torusCut (toTorus T (T 0 (t, w))) = 0 := by
  have h1 : 1 < ‖w‖ := by linarith
  obtain ⟨hu, hv⟩ := shellSquare_mem T (t := t) h1
  have hl : squareLevel (shellSquare T (T 0 (t, w))) ≤ 3 / 10 := by
    rw [(shell_data T).2, squareLevel_squarePoint (inv_sq_mem h1.le).1 (inv_sq_mem h1.le).2
      (circle_re_sq_add _), inv_le_comm₀ (by positivity) (by norm_num)]
    nlinarith
  rw [squareLevel] at hl
  have ha := mul_nonneg (sq_nonneg (shellSquare T (T 0 (t, w))).re) (sub_nonneg.2 hv.le)
  have hb := mul_nonneg (sq_nonneg (shellSquare T (T 0 (t, w))).im) (sub_nonneg.2 hu.le)
  exact torusCut_squareInTorus _ (by linarith) (by linarith)

open Classical in
/-- The function on the closure that is `f` on the exterior and changes to `v` on the torus. -/
private def glued (T : Knot.Tube K) (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ)
    (u v : T3 → ℂ) : Closed T → ℂ :=
  glueFun T (fun x => if x ∈ shellBand T then blend u v (toPiece T x.1).1 else f x.1)
    fun y => blend u v y.1

/-- Its values on the torus. -/
private theorem glued_inr (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ) (u v : T3 → ℂ)
    (y : piece) : glued T f u v ((gluing T).inr y) = blend u v y.1 :=
  glueFun_inr T (g := fun y => blend u v y.1) (fun _ hx => (if_pos hx).symm) y

/-- Its values off the torus. -/
private theorem glued_inl (f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ) (u v : T3 → ℂ)
    {x : exteriorInterior T} (hx : x ∉ shellBand T) :
    glued T f u v ((gluing T).inl x) = f x.1 :=
  if_neg hx

/-- The function is smooth when `u` and `f` agree near the boundary of the shell. -/
private theorem contMDiff_glued {f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ} {u v : T3 → ℂ}
    (hf : ∀ x ∈ exteriorInterior T, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f x)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ u) (hv : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ v)
    (h : ∀ (t : ℝ) (w : ℂ), 1 < ‖w‖ → ‖w‖ < 2 → u (toTorus T (T 0 (t, w))) = f (T 0 (t, w))) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (glued T f u v) := by
  have hb := contMDiff_blend hu hv
  refine contMDiff_glueFun T (fun x => ?_) (hb.comp contMDiff_subtype_val)
    fun _ hx => (if_pos hx).symm
  by_cases hx : x ∈ shellBand T
  · refine (((hb _).comp _ (contMDiff_subtype_val _)).comp x
      ((isSmooth_gluing T).1 x hx)).congr_of_eventuallyEq ?_
    filter_upwards [(shellBand T).isOpen.mem_nhds hx] with z hz
    exact if_pos hz
  · refine ((hf x.1 x.2).comp x (contMDiff_subtype_val x)).congr_of_eventuallyEq ?_
    filter_upwards [((T.isCompact_image_closedBall 0 (19 / 10)).isClosed.isOpen_compl.preimage
      continuous_subtype_val).mem_nhds (notMem_image_closedBall T hx (by norm_num))] with z hz
    split_ifs with hzs
    · obtain ⟨t, w, h₁, h₂, e⟩ := exists_of_mem_shellBand T hzs
      have hw : 19 / 10 < ‖w‖ := not_le.1 fun hw => hz ⟨(t, w), ⟨trivial, by simpa using hw⟩, e⟩
      rw [← e, coe_toPiece T h₁.le h₂, blend, torusCut_toTorus hw, sub_zero, one_smul, zero_smul,
        add_zero, h t w h₁ h₂, comp_apply, ← e]
    · rfl

/-- A number between the collapse of a point of the circle and the point is positive only at `1`. -/
private theorem eq_one_of_nonneg_collapse (hδ : 0 < δ) (hδ1 : δ ≤ 1) {c : ℝ}
    (hc : c ∈ Icc (0 : ℝ) 1) {z : ℂ} (hz : ‖z‖ = 1)
    (h : 0 ≤ (1 - c) • collapse δ z + c • z) : z = 1 := by
  by_cases h0 : z.im = 0
  · rcases eq_one_or_eq_neg_one_of_im_eq_zero hz h0 with h1 | rfl
    · exact h1
    · have h1 := (Complex.nonneg_iff.1 h).1
      rw [collapse_of_re_le hδ (by simp; linarith)] at h1
      norm_num at h1
  · obtain ⟨hr, hi⟩ := Complex.nonneg_iff.1 h
    have hp : 0 < ‖collapseVec δ z‖⁻¹ :=
      inv_pos.2 (norm_pos_iff.2 (collapseVec_ne_zero hδ hδ1 hz))
    have hk : 0 ≤ collapseCutoff δ z.re := smoothTransition.nonneg _
    have h1 : (1 - c) * (‖collapseVec δ z‖⁻¹ * collapseCutoff δ z.re) + c = 0 := by
      refine (mul_eq_zero.1 (Eq.trans ?_ hi.symm)).resolve_left h0
      simp [collapse, collapseVec_im]
      ring
    have h2 := mul_nonneg (sub_nonneg.2 hc.2) (mul_nonneg hp.le hk)
    obtain rfl : c = 0 := by linarith [hc.1]
    have h3 : collapseCutoff δ z.re = 0 := by
      refine (mul_eq_zero.1 (?_ : ‖collapseVec δ z‖⁻¹ * _ = 0)).resolve_left hp.ne'
      linarith
    exact absurd (by simpa [collapse, collapseVec_re, h3] using hr) (collapseVec_ne_zero hδ hδ1 hz)

/-- A map of the closure is a submersion where it reads as two sines in two parameters. -/
private theorem surjective_mfderiv_of_sin {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {f : N → ℝ × ℝ} {γ : ℝ × ℝ → N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f (γ 0))
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) γ 0)
    (h : f ∘ γ =ᶠ[𝓝 0] fun s => (sin s.1, sin s.2)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) f (γ 0)) := by
  have h1 : HasFDerivAt (fun s : ℝ × ℝ => (sin s.1, sin s.2))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
    refine (((hasDerivAt_sin _).comp_hasFDerivAt _ hasFDerivAt_fst).prodMk
      ((hasDerivAt_sin _).comp_hasFDerivAt _ hasFDerivAt_snd)).congr_fderiv ?_
    ext <;> simp
  have h3 := mfderiv_comp (0 : ℝ × ℝ) hf hγ
  rw [h.mfderiv_eq, mfderiv_eq_fderiv, h1.fderiv] at h3
  exact fun v => ⟨mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) γ 0 v, (DFunLike.congr_fun h3 v).symm⟩

/-- Where the second component is positive the second coordinate is `-1`. -/
private theorem eq_neg_one_of_nonneg_blend {y : T3}
    (h : 0 ≤ blend (fun _ => -1) (fun y => -(torusCoord 1 y : ℂ)) y) : torusCoord 1 y = -1 := by
  by_cases ha : (torusCoord 1 y : ℂ).re ≤ 0
  · rw [blend, torusCut_of_re_nonpos ha, sub_self, zero_smul, zero_add, one_smul] at h
    rcases eq_one_or_eq_neg_one_of_im_eq_zero (Circle.norm_coe (torusCoord 1 y))
      (by simpa using (Complex.nonneg_iff.1 h).2.symm) with h1 | h1
    · rw [h1] at ha
      norm_num at ha
    · exact Circle.ext (by simpa using h1)
  · have h1 := (Complex.nonneg_iff.1 h).1
    obtain ⟨h2, h3⟩ := torusCut_mem y
    simp only [blend, Complex.add_re, Complex.smul_re, Complex.neg_re, Complex.one_re,
      smul_eq_mul] at h1
    nlinarith [mul_nonneg h2 (not_le.1 ha).le]

/-- The points of the curve on the torus. -/
private theorem inr_mem_closureCurve_iff (y : piece) : (gluing T).inr y ∈ closureCurve T ↔
    torusCoord 0 y.1 = 1 ∧ torusCoord 1 y.1 = -1 := by
  constructor
  · rintro ⟨b, hb⟩
    rw [closurePoint_of_mem T (mem_piece_of_re_nonpos (by simp))] at hb
    rw [← (gluing T).inr_injective hb]
    simp
  · rintro ⟨h0, h1⟩
    have h2 : torusPoint 1 (-1) (torusCoord 2 y.1) = y.1 := by
      rw [← h1, ← h0, torusPoint_torusCoord]
    exact ⟨torusCoord 2 y.1, (closurePoint_of_mem T (mem_piece_of_re_nonpos (by simp))).trans
      (congrArg _ (Subtype.ext h2))⟩

/-- The curve in the closure of a knot is described by the Seifert map and the second coordinate. -/
theorem IsSeifertMap.exists_isHopfMap (h : IsSeifertMap T F δ θ)
    (hw : InstantonFloer.IsLinkLocus ∅ (closureCurve T)) :
    ∃ ψ, (TwistedLink.ofCurve (seifertClosure h).orientation hw).IsHopfMap ψ ∧
      ∀ k : ℝ → ℝ, (∀ s, |k s| ≤ 1 / 8) → ∀ q, ψ (closureCollar T k q) = (↑q.1.1, ↑q.1.2) := by
  have hc : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ fun y : T3 => (torusCoord k y : ℂ) := fun k =>
    contMDiff_coe_sphere.comp (contMDiff_torusCoord k)
  let f : Closed T → ℂ := glued T θ (fun y => collapse δ (torusCoord 0 y)) fun y => torusCoord 0 y
  let g : Closed T → ℂ := glued T (fun _ => -1) (fun _ => -1) fun y => -(torusCoord 1 y : ℂ)
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f := by
    refine contMDiff_glued (fun x hx => h.contMDiffAt (IsSeifertMap.notMem ⟨x, hx⟩))
      (fun y => h.contMDiffAt_collapse y) (hc 0) fun t w h₁ h₂ => ?_
    have hw0 : w ≠ 0 := norm_pos_iff.1 (one_pos.trans h₁)
    rw [torusCoord_zero_toTorus, coe_phase hw0, h.apply_tube t w hw0 h₂.le]
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g :=
    contMDiff_glued (fun _ _ => contMDiffAt_const) contMDiff_const
      (contDiff_neg.contMDiff.comp (hc 1)) fun _ _ _ _ => rfl
  have hinr : ∀ y : piece, f ((gluing T).inr y) = blend (fun y => collapse δ (torusCoord 0 y))
      (fun y => torusCoord 0 y) y.1 ∧ g ((gluing T).inr y) = blend (fun _ => -1)
        (fun y => -(torusCoord 1 y : ℂ)) y.1 := fun y => ⟨glued_inr _ _ _ y, glued_inr _ _ _ y⟩
  have hinl : ∀ x : exteriorInterior T, x ∉ shellBand T → f ((gluing T).inl x) = θ x.1 ∧
      g ((gluing T).inl x) = -1 := fun x hx => ⟨glued_inl _ _ _ hx, glued_inl _ _ _ hx⟩
  have hcases : ∀ z : Closed T, (∃ y, (gluing T).inr y = z) ∨
      ∃ x ∉ shellBand T, (gluing T).inl x = z := by
    intro z
    obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj z
    · by_cases hx : x ∈ shellBand T
      · exact Or.inl ⟨_, (gluing T).inr_σ hx⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    · exact Or.inl ⟨y, rfl⟩
  have hpoint : ∀ {p a b : Circle} (hm : torusPoint p a b ∈ piece),
      torusCut (torusPoint p a b) = 1 → f (closurePoint T p a b) = p ∧
        g (closurePoint T p a b) = -(a : ℂ) := fun hm h1 => by
    rw [closurePoint_of_mem T hm, (hinr _).1, (hinr _).2]
    simp only [blend, h1, sub_self, zero_smul, zero_add, one_smul, torusCoord_zero,
      torusCoord_one, and_self]
  have hone : ∀ b, f (closurePoint T 1 (-1) b) = 1 ∧ g (closurePoint T 1 (-1) b) = 1 := fun b => by
    simpa using hpoint (p := 1) (a := -1) (b := b) (mem_piece_of_re_nonpos (by simp))
      (torusCut_of_re_nonpos (by simp))
  have hfst : ∀ y : piece, 0 ≤ f ((gluing T).inr y) → torusCoord 0 y.1 = 1 := fun y hy =>
    Circle.ext (eq_one_of_nonneg_collapse h.pos h.le_one (torusCut_mem _) (Circle.norm_coe _)
      ((hinr y).1 ▸ hy))
  have hsnd : ∀ y : piece, 0 ≤ g ((gluing T).inr y) → torusCoord 1 y.1 = -1 := fun y hy =>
    eq_neg_one_of_nonneg_blend ((hinr y).2 ▸ hy)
  have hcurve : ∀ z : Closed T, z ∈ closureCurve T ↔ 0 ≤ f z ∧ 0 ≤ g z := by
    intro z
    constructor
    · rintro ⟨b, rfl⟩
      rw [(hone b).1, (hone b).2]
      simp
    · rintro ⟨h0, h1⟩
      rcases hcases z with ⟨y, rfl⟩ | ⟨x, hx, rfl⟩
      · exact (inr_mem_closureCurve_iff y).2 ⟨hfst y h0, hsnd y h1⟩
      · rw [(hinl x hx).2] at h1
        norm_num [Complex.nonneg_iff] at h1
  have hf0 : ∀ z, f z ≠ 0 := by
    intro z e
    rcases hcases z with ⟨y, rfl⟩ | ⟨x, hx, rfl⟩
    · have h1 := hfst y e.ge
      rw [(hinr y).1, blend, h1, Circle.coe_one, collapse_one h.pos, ← add_smul, sub_add_cancel,
        one_smul] at e
      exact one_ne_zero e
    · have h1 := h.norm_eq_one x.1 (IsSeifertMap.notMem x)
      rw [← (hinl x hx).1, e, norm_zero] at h1
      exact zero_ne_one h1
  have hg0 : ∀ z, g z ≠ 0 := by
    intro z e
    rcases hcases z with ⟨y, rfl⟩ | ⟨x, hx, rfl⟩
    · have h1 := hsnd y e.ge
      rw [(hinr y).2, blend, torusCut_of_re_nonpos (by rw [h1]; simp), h1] at e
      simp at e
    · rw [(hinl x hx).2] at e
      norm_num at e
  refine ⟨fun z => (f z, g z), ⟨hf.prodMk_space hg, fun z e => hf0 z (congrArg Prod.fst e),
    fun z => ⟨fun hz => hz.elim, fun hz => (hz.elim (hf0 z) (hg0 z)).elim⟩, hcurve,
    fun z e => absurd e (hf0 z), fun z e => absurd e (hg0 z), fun z hz _ => ?_⟩, fun k hk q => ?_⟩
  · obtain ⟨b, rfl⟩ := hz
    let γ : ℝ × ℝ → Closed T := fun s => closurePoint T (Circle.exp s.1) (-Circle.exp s.2) b
    have hγ0 : γ 0 = closurePoint T 1 (-1) b := by simp [γ]
    have hγ : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ γ 0 := by
      have h0 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s : ℝ => (-1 : Circle) * Circle.exp s :=
        contMDiff_const.mul contMDiff_circleExp
      have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞ fun s : ℝ => -Circle.exp s := by
        simpa only [neg_one_mul] using h0
      exact contMDiffAt_closurePoint
        ((contMDiff_circleExp _).comp _ contDiff_fst.contMDiff.contMDiffAt)
        ((h1 _).comp _ contDiff_snd.contMDiff.contMDiffAt) contMDiffAt_const
        (mem_piece_of_re_nonpos (by simp))
    have he : (fun z => ((f z).im, (g z).im)) ∘ γ =ᶠ[𝓝 0] fun s => (sin s.1, sin s.2) := by
      have hcos : ∀ᶠ s : ℝ × ℝ in 𝓝 0, 0 < cos s.2 :=
        (continuous_cos.comp continuous_snd).continuousAt.eventually (lt_mem_nhds (by simp))
      filter_upwards [hcos] with s hs
      have h1 : (torusCoord 1 (torusPoint (Circle.exp s.1) (-Circle.exp s.2) b) : ℂ).re ≤ 0 := by
        rw [torusCoord_one, Circle.coe_neg, Complex.neg_re, Circle.coe_exp,
          Complex.exp_ofReal_mul_I_re]
        linarith
      obtain ⟨h2, h3⟩ := hpoint (mem_piece_of_re_nonpos h1) (torusCut_of_re_nonpos h1)
      simp only [comp_apply, γ, h2, h3, Circle.coe_neg, neg_neg, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_im]
    have h1 := surjective_mfderiv_of_sin (f := fun z => ((f z).im, (g z).im)) (γ := γ)
      (((Complex.imCLM.contDiff.contMDiff.comp hf).prodMk_space
        (Complex.imCLM.contDiff.contMDiff.comp hg)).mdifferentiableAt (by simp))
      (hγ.mdifferentiableAt (by simp)) he
    rwa [hγ0] at h1
  · have h3 : (torusCoord 2 (torusPoint q.1.1 (-q.1.2) (-Circle.exp (π * k q.2))) : ℂ).re ≤
        -3 / 4 := by
      have h4 := one_sub_sq_div_two_le_cos (x := π * k q.2)
      have h5 := pi_lt_d2
      have h6 := pi_pos
      have h7 : k q.2 ^ 2 ≤ (1 / 8) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hk _) 2
      have h8 : π ^ 2 ≤ 10 := by nlinarith
      have h9 := mul_le_mul h8 h7 (sq_nonneg _) (by norm_num)
      rw [torusCoord_two, Circle.coe_neg, Complex.neg_re, Circle.coe_exp,
        Complex.exp_ofReal_mul_I_re]
      nlinarith
    have h1 := hpoint (p := q.1.1) (a := -q.1.2) (b := -Circle.exp (π * k q.2))
      (by_contra fun hm => by linarith [(coord_of_notMem_piece hm).2]) (torusCut_of_re_le h3)
    exact Prod.ext h1.1 (h1.2.trans (by simp))

end FurtherProofs.InstantonKnot
