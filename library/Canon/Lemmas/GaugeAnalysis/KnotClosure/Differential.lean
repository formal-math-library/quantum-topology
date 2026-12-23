/-
The differential of the map of the exterior of a knot to the closed manifold.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Inclusions
import Canon.Lemmas.Manifold.CircleExp

/-!
# The map of the exterior off the corners

Off the corners of the square the map of the exterior is smooth with bijective differential and
preserves orientation, and the dual of the surface reads on it as the height in the square.

## Main results

* `GaugeAnalysis.KnotClosure.contMDiffAt_inclM`, `GaugeAnalysis.KnotClosure.bijective_mfderiv_inclM`,
  `GaugeAnalysis.KnotClosure.preservesAt_inclM`: the map off the corners.
* `GaugeAnalysis.KnotClosure.surfaceDual_inclM`: the dual on the exterior.
-/

open Set Filter Topology Real Function
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

open KnotExterior

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

/-- At a point of the tube off the corners the ray misses the diagonals or the level is below
`1`. -/
def IsSmoothPoint (x : Shell T) : Prop :=
  ∀ (t : ℝ) (w : ℂ), x.val = T 0 (t, w) → ‖w‖ = 1 →
    (Circle.exp t : ℂ).re ^ 2 ≠ (Circle.exp t : ℂ).im ^ 2

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The discriminant at a smooth point is positive. -/
theorem IsSmoothPoint.discriminant {x : Shell T} (hx : IsSmoothPoint x) {t : ℝ} {w : ℂ}
    (h : x.val = T 0 (t, w)) :
    0 < 1 - 4 * (‖w‖ ^ 2)⁻¹ * ((Circle.exp t : ℂ).re ^ 2 * (Circle.exp t : ℂ).im ^ 2) := by
  have hw := one_le_norm_of_val h
  refine discriminant_pos (by positivity) (circle_re_sq_add _) ?_
  rcases hw.eq_or_lt with e | e
  · exact Or.inr ⟨by rw [← e]; norm_num, hx t w h e.symm⟩
  · exact Or.inl (inv_lt_one_of_one_lt₀ (by nlinarith))

/-- The place in the square is smooth at a smooth point. -/
theorem contMDiffAt_shellSquare_val {x : Shell T} (hx : IsSmoothPoint x) {t : ℝ} {w : ℂ}
    (h : x.val = T 0 (t, w)) :
    ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞ (fun y : Shell T => shellSquare T y.val) x := by
  have hs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ (shellSquare T) (T 0 (t, w)) := by
    have hw : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le (one_le_norm_of_val h))
    have h2 : ContDiffAt ℝ ∞ (fun a : ℝ × ℂ => squarePoint a.1 a.2)
        (shellLevel T (T 0 (t, w)), (angleCoord T (T 0 (t, w)) : ℂ)) := by
      rw [(shell_data T).1, angleCoord_apply]
      exact contDiffAt_squarePoint (by positivity) (hx.discriminant h)
    exact h2.contMDiffAt.comp (T 0 (t, w)) ((contMDiffAt_shellLevel T hw).prodMk_space
      (contMDiff_coe_sphere.contMDiffAt.comp (T 0 (t, w))
        (contMDiffAt_angleCoord T (mem_range_self _))))
  rw [← h] at hs
  exact hs.comp x Shell.contMDiff_val.contMDiffAt

/-- Near a point of the tube the map of the exterior is the square, read in the torus. -/
theorem eventually_toPiece {x : Shell T} {t : ℝ} {w : ℂ} (hw : ‖w‖ < 2) (h : x.val = T 0 (t, w)) :
    ∀ᶠ y in 𝓝 x, ∃ (s : ℝ) (v : ℂ), y.val = T 0 (s, v) ∧ ‖v‖ < 2 ∧
      (toPiece T y.val).1 = toTorus T y.val := by
  have hO : IsOpen (T 0 '' (univ ×ˢ Metric.ball 0 2)) :=
    (T.isOpenMap 0) _ (isOpen_univ.prod Metric.isOpen_ball)
  filter_upwards [Shell.contMDiff_val.continuous.continuousAt.eventually
    (hO.mem_nhds ⟨(t, w), ⟨trivial, by simpa using hw⟩, h.symm⟩)] with y hy
  obtain ⟨⟨s, v⟩, ⟨-, hv⟩, e⟩ := hy
  refine ⟨s, v, e.symm, by simpa using hv, ?_⟩
  rw [← e]
  exact coe_toPiece T (one_le_norm_of_val e.symm) (by simpa using hv)

/-- Near the tube boundary the map of the exterior is smooth at a smooth point. -/
theorem contMDiffAt_toPiece_val {x : Shell T} (hx : IsSmoothPoint x) {t : ℝ} {w : ℂ}
    (hw : ‖w‖ < 2) (h : x.val = T 0 (t, w)) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ (fun y : Shell T => toPiece T y.val) x := by
  refine Manifold.contMDiffWithinAt_opens_iff.2 ?_
  have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (toTorus T) x.val := by
    rw [h]
    exact contMDiffAt_toTorus T (norm_pos_iff.1 (one_pos.trans_le (one_le_norm_of_val h)))
      (hx.discriminant h)
  refine (hs.comp x Shell.contMDiff_val.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [eventually_toPiece hw h] with y ⟨_, _, _, _, e⟩
  exact e

open Classical in
/-- A point of the exterior, as a point of the complement of the closed tube where it is one. -/
def toInterior (x : Shell T) : exteriorInterior T :=
  if h : x.val ∈ exteriorInterior T then ⟨x.val, h⟩ else basePoint T

/-- Inside, the map of the exterior is the inclusion. -/
theorem inclM_eventuallyEq_inl {x : Shell T} (h : x.val ∈ exteriorInterior T) :
    inclM =ᶠ[𝓝 x] (gluing T).inl ∘ toInterior ∧
      Subtype.val ∘ toInterior =ᶠ[𝓝 x] (Shell.val : Shell T → M) := by
  have := Shell.contMDiff_val.continuous.continuousAt.eventually
    ((exteriorInterior T).isOpen.mem_nhds h)
  constructor <;> filter_upwards [this] with y hy <;>
    replace hy : y.val ∈ exteriorInterior T := hy
  · rw [comp_apply, toInterior, dif_pos hy]
    exact dif_pos hy
  · rw [comp_apply, toInterior, dif_pos hy]

/-- The point of the complement of the closed tube is smooth inside. -/
theorem contMDiffAt_toInterior {x : Shell T} (h : x.val ∈ exteriorInterior T) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ (toInterior : Shell T → exteriorInterior T) x :=
  Manifold.contMDiffWithinAt_opens_iff.2
    (Shell.contMDiff_val.contMDiffAt.congr_of_eventuallyEq (inclM_eventuallyEq_inl h).2)

/-- The map of the exterior is smooth at smooth points. -/
theorem contMDiffAt_inclM {x : Shell T} (hx : IsSmoothPoint x) :
    ContMDiffAt (𝓡∂ 3) (𝓡 3) ∞ inclM x := by
  rcases mem_exteriorInterior_or x with h | ⟨t, w, hw, h⟩
  · exact (((gluing T).contMDiff_inl (isSmooth_gluing T) _).comp x
      (contMDiffAt_toInterior h)).congr_of_eventuallyEq (inclM_eventuallyEq_inl h).1
  · exact (((gluing T).contMDiff_inr (isSmooth_gluing T) _).comp x
      (contMDiffAt_toPiece_val hx (by linarith) h)).congr_of_eventuallyEq
        (inclM_eventuallyEq (by linarith) h)

/-- The map of the exterior has bijective differential at smooth points. -/
theorem bijective_mfderiv_inclM {x : Shell T} (hx : IsSmoothPoint x) :
    Bijective (mfderiv (𝓡∂ 3) (𝓡 3) inclM x) := by
  rcases mem_exteriorInterior_or x with h | ⟨t, w, hw, h⟩
  · have hl := (gluing T).isLocalDiffeomorphAt_inl (isSmooth_gluing T) (toInterior x)
    have e := inclM_eventuallyEq_inl h
    refine bijective_mfderiv_of_comp (g := Subtype.val ∘ hl.localInverse) (h := Shell.val) ?_
      ((contMDiffAt_inclM hx).mdifferentiableAt (by simp)) ?_ (Shell.bijective_mfderiv_val x)
    · rw [show inclM x = (gluing T).inl (toInterior x) from e.1.self_of_nhds]
      exact ((contMDiff_subtype_val (n := ∞) _).comp _
        hl.localInverse_contMDiffAt).mdifferentiableAt (by simp)
    · have h2 := (contMDiffAt_toInterior h).continuousAt.eventually hl.localInverse_eventuallyEq_left
      filter_upwards [e.1, e.2, h2] with y h₁ h₂ h₃
      simp only [comp_apply] at h₁ h₂ h₃ ⊢
      rw [h₁, h₃]
      exact h₂
  · have hl := (gluing T).isLocalDiffeomorphAt_inr (isSmooth_gluing T) (toPiece T x.val)
    set z₀ := shellSquare T x.val with hz₀
    set ψ : T3 → M := fun q => fromSquare T (torusCoord 0 q)
      ⟨2 / π * (Complex.arg ((torusCoord 1 q : ℂ) * (Circle.exp (π / 2 * z₀.re) : ℂ)⁻¹) +
          π / 2 * z₀.re),
        (Complex.arg ((torusCoord 2 q : ℂ) * (Circle.exp (π * z₀.im) : ℂ)⁻¹) + π * z₀.im) / π⟩
    have hsc := (contMDiffAt_shellSquare_val hx h).continuousAt
    have hloc : ∀ᶠ y in 𝓝 x, π / 2 * (shellSquare T y.val).re ∈
        Ioo (π / 2 * z₀.re - π) (π / 2 * z₀.re + π) ∧
        π * (shellSquare T y.val).im ∈ Ioo (π * z₀.im - π) (π * z₀.im + π) := by
      refine ((continuousAt_const.mul (Complex.continuous_re.continuousAt.comp hsc)).eventually
        (Ioo_mem_nhds ?_ ?_)).and ((continuousAt_const.mul
          (Complex.continuous_im.continuousAt.comp hsc)).eventually (Ioo_mem_nhds ?_ ?_))
      all_goals (show _ < _; simp only [Function.comp_def, Pi.mul_apply, hz₀]; linarith [pi_pos])
    have hsquare : ∀ y : Shell T, π / 2 * (shellSquare T y.val).re ∈
        Ioo (π / 2 * z₀.re - π) (π / 2 * z₀.re + π) →
        π * (shellSquare T y.val).im ∈ Ioo (π * z₀.im - π) (π * z₀.im + π) →
        ψ (toTorus T y.val) = fromSquare T (phase (discCoord T y.val)) (shellSquare T y.val) := by
      intro y h₁ h₂
      simp only [ψ, toTorus, squareInTorus, torusCoord_zero, torusCoord_one, torusCoord_two,
        Manifold.arg_circleExp_mul_inv_add h₁, Manifold.arg_circleExp_mul_inv_add h₂]
      congr 1
      apply Complex.ext <;> simp only <;> field_simp
    have hψ : ∀ᶠ y in 𝓝 x, ψ (toPiece T y.val).1 = y.val := by
      filter_upwards [hloc, eventually_toPiece (by linarith) h] with y hy ⟨s, v, hv, hv2, he⟩
      rw [he, hsquare y hy.1 hy.2, hv, discCoord_apply,
        fromSquare_shellSquare T (one_le_norm_of_val hv)]
    have hψs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ψ (toPiece T x.val).1 := by
      have hmem : ∀ a : ℝ, ((Circle.exp a : Circle) : ℂ) * (Circle.exp a : ℂ)⁻¹ ∈ Complex.slitPlane :=
        fun a => by rw [mul_inv_cancel₀ (Circle.coe_ne_zero _)]; exact Complex.one_mem_slitPlane
      have hq : (toPiece T x.val).1 = toTorus T x.val := by
        rw [h]; exact coe_toPiece T hw.ge (by linarith)
      have hbr : ∀ (k : Fin 3) (a : ℝ), torusCoord k (toTorus T x.val) = Circle.exp a →
          ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun q : T3 =>
            Complex.arg ((torusCoord k q : ℂ) * (Circle.exp a : ℂ)⁻¹) + a) (toTorus T x.val) :=
        fun k a ha => ((Manifold.contMDiffOn_arg_mul_inv_add a).contMDiffAt
          ((isOpen_slitPlane_mul a).mem_nhds (ha ▸ hmem a))).comp _ (contMDiff_torusCoord k _)
      rw [hq]
      refine contMDiffAt_fromSquare T (contMDiff_torusCoord 0 _) ?_ ?_
      · have h1 := hbr 1 (π / 2 * z₀.re) (by simp [toTorus, squareInTorus, hz₀])
        have h2 := hbr 2 (π * z₀.im) (by simp [toTorus, squareInTorus, hz₀])
        have hc : ContDiff ℝ ∞ fun a : ℝ × ℝ =>
            Complex.equivRealProdCLM.symm (2 / π * a.1, a.2 / π) :=
          Complex.equivRealProdCLM.symm.contDiff.comp
            ((contDiff_const.mul contDiff_fst).prodMk (contDiff_snd.div_const π))
        exact ContMDiffAt.comp (g := fun a : ℝ × ℝ =>
          Complex.equivRealProdCLM.symm (2 / π * a.1, a.2 / π)) _ hc.contMDiff.contMDiffAt
          (h1.prodMk_space h2)
      · have hlev : squareLevel z₀ = 1 := by
          rw [hz₀, h, (shell_data T).2, hw, one_pow, inv_one]
          exact squareLevel_squarePoint one_pos le_rfl (circle_re_sq_add _)
        refine lt_of_lt_of_eq one_pos (hlev.symm.trans ?_)
        congr 1
        simp only [toTorus, squareInTorus, torusCoord_one, torusCoord_two, ← hz₀]
        rw [Manifold.arg_circleExp_mul_inv_add (by constructor <;> linarith [pi_pos]),
          Manifold.arg_circleExp_mul_inv_add (by constructor <;> linarith [pi_pos])]
        apply Complex.ext <;> simp only <;> field_simp
    refine bijective_mfderiv_of_comp (g := ψ ∘ Subtype.val ∘ hl.localInverse) (h := Shell.val) ?_
      ((contMDiffAt_inclM hx).mdifferentiableAt (by simp)) ?_ (Shell.bijective_mfderiv_val x)
    · rw [inclM_of_norm_eq hw h]
      refine (ContMDiffAt.comp _ ?_ ((contMDiff_subtype_val (n := ∞) _).comp _
        hl.localInverse_contMDiffAt)).mdifferentiableAt (by simp)
      rw [comp_apply, show hl.localInverse ((gluing T).inr (toPiece T x.val)) = toPiece T x.val from
        hl.localInverse_left_inv hl.localInverse_mem_target]
      exact hψs
    · have h2 := (contMDiffAt_toPiece_val hx (by linarith) h).continuousAt.eventually
        hl.localInverse_eventuallyEq_left
      filter_upwards [inclM_eventuallyEq (by linarith) h, h2, hψ] with y h₁ h₂ h₃
      simp only [comp_apply] at h₂ ⊢
      rw [h₁, h₂]
      exact h₃
where
  /-- Where a branch of the argument is defined is open. -/
  isOpen_slitPlane_mul (a : ℝ) :
      IsOpen {z : Circle | (z : ℂ) * (Circle.exp a : ℂ)⁻¹ ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)

/-- On the exterior the dual of the surface is the height in the square. -/
theorem surfaceDual_inclM (x : Shell T) :
    surfaceDual T (inclM x) = -(Circle.exp (π * squareHeight T x.val) : ℂ) := by
  rcases mem_exteriorInterior_or x with h | ⟨t, w, hw, h⟩
  · rw [inclM, dif_pos h]
    rfl
  · rw [inclM_of_norm_eq hw h, surfaceDual, glueFun_inr T fun x hx => innerDual_toPiece T hx]
    have hn : (toPiece T x.val).1 ∉ openSquare := h ▸ toPiece_boundary_notMem hw
    rw [innerDual, if_neg hn, h, coe_toPiece_boundary hw, squareInTorus, torusCoord_two,
      squareHeight, (shell_data T).1, (shell_data T).2, hw, one_pow, inv_one,
      levelCut_of_ge (by norm_num), one_mul]

/-- The map of the exterior preserves orientation at smooth points. -/
theorem preservesAt_inclM {oM : Manifold.Orientation (𝓡 3) M}
    {oY : Manifold.Orientation (𝓡 3) (Closed T)}
    (hY : (oM.restrictOpens (exteriorInterior T)).Preserves oY (gluing T).inl)
    {x : Shell T} (hx : IsSmoothPoint x) :
    (shellOrientation T oM).PreservesAt oY inclM x := by
  have hin : ∀ y : Shell T, y.val ∈ exteriorInterior T →
      (shellOrientation T oM).PreservesAt oY inclM y := by
    intro y hy
    have e := inclM_eventuallyEq_inl hy
    have hd := (contMDiffAt_toInterior hy).mdifferentiableAt (by simp)
    have h1 : (shellOrientation T oM).PreservesAt oM (Subtype.val ∘ toInterior) y :=
      (preserves_val y).congr_of_eventuallyEq e.2.symm
    have h2 := Manifold.Orientation.PreservesAt.of_comp_left
      (oM.restrictOpens_preserves (exteriorInterior T) _) h1
      ((contMDiff_subtype_val (n := ∞) _).mdifferentiableAt (by simp)) hd
    exact ((hY (toInterior y)).comp h2
      (((gluing T).contMDiff_inl (isSmooth_gluing T) _).mdifferentiableAt (by simp))
      hd).congr_of_eventuallyEq e.1.symm
  rcases mem_exteriorInterior_or x with h | ⟨t, w, hw, h⟩
  · exact hin x h
  let seg : Icc (1 : ℝ) (3 / 2) → Shell T := fun s =>
    (⟨T 0 (t, (s : ℝ) • w), T.apply_mem_exterior_iff.2 (by
      rw [norm_smul, hw, mul_one, Real.norm_of_nonneg (by linarith [s.2.1])]
      exact s.2.1)⟩ : ↥T.exterior)
  have hseg : Continuous seg := Continuous.subtype_mk
    ((T.contMDiff_self 0).continuous.comp (f := fun s : Icc (1 : ℝ) (3 / 2) => (t, (s : ℝ) • w))
      (by fun_prop)) _
  have h1 : (1 : ℝ) ∈ Icc (1 : ℝ) (3 / 2) := ⟨le_rfl, by norm_num⟩
  have hx0 : seg ⟨1, h1⟩ = x := Shell.isEmbedding_val.injective
    (by show T 0 (t, (1 : ℝ) • w) = x.val; rw [one_smul, h])
  have hgood : ∀ y ∈ range seg, IsSmoothPoint y := by
    rintro _ ⟨s, rfl⟩ t' w' e' hw'
    replace e' : T 0 (t, (s : ℝ) • w) = T 0 (t', w') := e'
    obtain ⟨-, hww, k, hk⟩ := T.apply_eq_iff.1 e'
    rw [← hww, norm_smul, hw, mul_one, Real.norm_of_nonneg (by linarith [s.2.1])] at hw'
    rw [show Circle.exp t' = Circle.exp t from Circle.exp_eq_exp.2 ⟨-k, by push_cast; linarith⟩]
    exact hx t w h hw
  have h32 : (3 / 2 : ℝ) ∈ Icc (1 : ℝ) (3 / 2) := ⟨by norm_num, le_rfl⟩
  have : PreconnectedSpace (Icc (1 : ℝ) (3 / 2)) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  exact (hin (seg ⟨3 / 2, h32⟩) ((apply_mem_exteriorInterior_iff T _ _).2 (by
      rw [norm_smul, hw]; norm_num))).of_isPreconnected (isPreconnected_range hseg)
    (fun y hy => (contMDiffAt_inclM (hgood y hy)).of_le (by simp))
    (fun y hy => bijective_mfderiv_inclM (hgood y hy)) (mem_range_self _) ⟨_, hx0⟩

end GaugeAnalysis.KnotClosure

end
