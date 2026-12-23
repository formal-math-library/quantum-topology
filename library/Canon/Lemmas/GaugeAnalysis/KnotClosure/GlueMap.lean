/-
The map of a shell of the tube of a knot to the torus piece and its inverse.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.TorusPiece
import Canon.Lemmas.GaugeAnalysis.KnotExterior.TubeCoordinates
import Canon.Lemmas.Manifold.Orientation.OpensMap

/-!
# From a shell of the tube to the square

A point `T (t, w)` with `1 ≤ ‖w‖ < 2` goes to the point of the torus over the direction of `w`
whose place in the square has level `‖w‖⁻²` on the ray of `exp (i t)`.

## Main definitions and results

* `GaugeAnalysis.KnotClosure.toTorus`, `GaugeAnalysis.KnotClosure.fromTorus`: the two maps, with the
  identities that make them inverse to each other, and their smoothness.
-/

open Set Filter Topology Real Function
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

open KnotExterior

attribute [local instance] finrank_real_complex_fact'

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K)

/-- The point of the tube over the direction of `z` with disc coordinate `w`. -/
def tubePoint (z w : ℂ) : M := T 0 (Complex.arg z, w)

/-- Parameters with the same direction give the same point. -/
theorem tube_apply_eq_of_exp_eq {s t : ℝ} (h : Circle.exp s = Circle.exp t) (w : ℂ) :
    T 0 (s, w) = T 0 (t, w) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  exact T.apply_eq_iff.2 ⟨rfl, rfl, m, by linarith⟩

/-- The point of the tube over a direction. -/
theorem tubePoint_exp {r : ℝ} (hr : 0 < r) (t : ℝ) (w : ℂ) :
    tubePoint T ((r : ℂ) * Circle.exp t) w = T 0 (t, w) :=
  tube_apply_eq_of_exp_eq T (phase_ofReal_mul hr (Circle.exp t)) w

/-- The point of the tube over a direction is smooth. -/
theorem contMDiffAt_tubePoint {z : ℂ} (hz : z ≠ 0) (w : ℂ) :
    ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓡 3) ∞ (fun a : ℂ × ℂ => tubePoint T a.1 a.2) (z, w) := by
  have harg : ∀ {z : ℂ}, z ∈ Complex.slitPlane → ContDiffAt ℝ ∞ Complex.arg z := fun {z} hz => by
    rw [show Complex.arg = fun z => (Complex.log z).im from
      funext fun z => (Complex.log_im z).symm]
    exact Complex.imCLM.contDiff.contDiffAt.comp z
      ((Complex.contDiffAt_log hz).restrict_scalars ℝ)
  by_cases h : z ∈ Complex.slitPlane
  · exact (T.contMDiff_self 0).contMDiffAt.comp (z, w)
      (((harg h).comp (z, w) contDiffAt_fst).prodMk contDiffAt_snd).contMDiffAt
  · have hneg : -z ∈ Complex.slitPlane := by
      rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
      refine Or.inl ?_
      rw [Complex.neg_re, neg_pos]
      exact h.1.lt_of_ne fun e => hz (Complex.ext e h.2)
    have hc : ContDiffAt ℝ ∞ (fun a : ℂ × ℂ => (Complex.arg (-a.1) + π, a.2)) (z, w) :=
      ((((harg hneg).comp z contDiffAt_id.neg).comp (z, w) contDiffAt_fst).add
        contDiffAt_const).prodMk contDiffAt_snd
    refine ((T.contMDiff_self 0).contMDiffAt.comp (z, w) hc.contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds (show (z, w).1 ≠ 0 from hz)]
      with a (ha : a.1 ≠ 0)
    refine tube_apply_eq_of_exp_eq T ?_ a.2
    show phase a.1 = _
    refine Circle.ext ?_
    rw [coe_phase ha, Circle.exp_add, Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I]
    show _ = (phase (-a.1) : ℂ) * -1
    rw [coe_phase (neg_ne_zero.2 ha), norm_neg]
    ring

/-- The level in the square of a point of the shell. -/
def shellLevel (y : M) : ℝ := (‖discCoord T y‖ ^ 2)⁻¹

/-- The place in the square of a point of the shell. -/
def shellSquare (y : M) : ℂ := squarePoint (shellLevel T y) (angleCoord T y : ℂ)

/-- The map of the shell to the torus. -/
def toTorus (y : M) : T3 := squareInTorus (phase (discCoord T y)) (shellSquare T y)

/-- The inverse map, in the square coordinates. -/
def fromSquare (p : Circle) (z : ℂ) : M :=
  tubePoint T z (((Real.sqrt (squareLevel z))⁻¹ : ℝ) * (p : ℂ))

/-- The inverse map. -/
def fromTorus (y : T3) : M := fromSquare T (torusCoord 0 y) (squareCoord y)

/-- A unit vector. -/
theorem circle_re_sq_add (q : Circle) : (q : ℂ).re ^ 2 + (q : ℂ).im ^ 2 = 1 := by
  have h := Circle.norm_coe q
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one] at h
  exact h

/-- The data of a point of the shell. -/
theorem shell_data {t : ℝ} {w : ℂ} :
    shellLevel T (T 0 (t, w)) = (‖w‖ ^ 2)⁻¹ ∧
      shellSquare T (T 0 (t, w)) = squarePoint (‖w‖ ^ 2)⁻¹ (Circle.exp t : ℂ) := by
  simp [shellLevel, shellSquare, discCoord_apply, angleCoord_apply]

/-- The level of a point outside the core is in `(0, 1]`. -/
theorem inv_sq_mem {r : ℝ} (hr : 1 ≤ r) : 0 < (r ^ 2)⁻¹ ∧ (r ^ 2)⁻¹ ≤ 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (by nlinarith)⟩

/-- A point of the shell of radii `[1, 2)` goes into the piece. -/
theorem toTorus_mem_piece {t : ℝ} {w : ℂ} (h₁ : 1 ≤ ‖w‖) (h₂ : ‖w‖ < 2) :
    toTorus T (T 0 (t, w)) ∈ piece := by
  obtain ⟨h0, h⟩ := inv_sq_mem h₁
  have hm := squarePoint_mem h0 h (circle_re_sq_add (Circle.exp t))
  refine squareInTorus_mem_piece _ ?_ ?_ ?_
  all_goals rw [shell_data T |>.2]
  · exact hm.1
  · exact hm.2.1
  · rw [squareLevel_squarePoint h0 h (circle_re_sq_add _), one_div]
    exact inv_strictAnti₀ (by positivity) (by nlinarith)

/-- The inverse in square coordinates undoes the map. -/
theorem fromSquare_shellSquare {t : ℝ} {w : ℂ} (h₁ : 1 ≤ ‖w‖) :
    fromSquare T (phase w) (shellSquare T (T 0 (t, w))) = T 0 (t, w) := by
  obtain ⟨h0, h⟩ := inv_sq_mem h₁
  have hw : w ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h₁)
  have hs : Real.sqrt (‖w‖ ^ 2)⁻¹ = ‖w‖⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq (norm_nonneg _)]
  rw [shell_data T |>.2, fromSquare, squareLevel_squarePoint h0 h (circle_re_sq_add _), hs,
    inv_inv, coe_phase hw, mul_div_cancel₀ _ (by exact_mod_cast norm_ne_zero_iff.2 hw),
    squarePoint, tubePoint_exp T (squareRadius_pos h0)]

/-- The square data of a point of the shell of radii in `(1, 2)`. -/
theorem shellSquare_mem {t : ℝ} {w : ℂ} (h₁ : 1 < ‖w‖) :
    (shellSquare T (T 0 (t, w))).re ^ 2 < 1 ∧ (shellSquare T (T 0 (t, w))).im ^ 2 < 1 := by
  obtain ⟨h0, h⟩ := inv_sq_mem h₁.le
  rw [shell_data T |>.2]
  exact (squarePoint_mem h0 h (circle_re_sq_add _)).2.2 (inv_lt_one_of_one_lt₀ (by nlinarith))

/-- An open shell goes into the open square, with level the inverse square of the radius. -/
theorem toTorus_mem_openSquare {t : ℝ} {w : ℂ} (h₁ : 1 < ‖w‖) :
    toTorus T (T 0 (t, w)) ∈ openSquare ∧
      squareCoord (toTorus T (T 0 (t, w))) = shellSquare T (T 0 (t, w)) ∧
        squareLevel (squareCoord (toTorus T (T 0 (t, w)))) = (‖w‖ ^ 2)⁻¹ := by
  obtain ⟨hu, hv⟩ := shellSquare_mem T (t := t) h₁
  obtain ⟨hv0, hv1⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 hv)
  have hc := squareCoord_squareInTorus (phase (discCoord T (T 0 (t, w)))) hu.le ⟨hv0, hv1.le⟩
  obtain ⟨h0, h⟩ := inv_sq_mem h₁.le
  refine ⟨squareInTorus_mem_openSquare _ hu hv, hc, ?_⟩
  rw [toTorus, hc, shell_data T |>.2, squareLevel_squarePoint h0 h (circle_re_sq_add _)]

/-- The inverse undoes the map on an open shell. -/
theorem fromTorus_toTorus {t : ℝ} {w : ℂ} (h₁ : 1 < ‖w‖) :
    fromTorus T (toTorus T (T 0 (t, w))) = T 0 (t, w) := by
  rw [fromTorus, (toTorus_mem_openSquare T h₁).2.1, toTorus, squareInTorus, torusCoord_zero,
    discCoord_apply, fromSquare_shellSquare T h₁.le]

/-- The levels met by the piece inside the square lie between `1/4` and `1`. -/
theorem squareLevel_mem {y : T3} (hy : y ∈ openSquare) (hp : y ∈ piece) :
    squareLevel (squareCoord y) ∈ Ioo (1 / 4 : ℝ) 1 := by
  obtain ⟨⟨hu, hv⟩, he⟩ := squareCoord_mem hy
  refine ⟨not_le.1 fun h => hp ⟨(torusCoord 0 y, squareCoord y),
    ⟨trivial, hu.le, hv.le, h⟩, he⟩, ?_⟩
  rw [squareLevel]
  nlinarith [mul_pos (sub_pos.2 hu) (sub_pos.2 hv)]

/-- A point of the square part of the piece as image of a point of the shell. -/
theorem fromTorus_spec {y : T3} (hy : y ∈ openSquare) (hp : y ∈ piece) :
    ∃ (t : ℝ) (w : ℂ), fromTorus T y = T 0 (t, w) ∧ 1 < ‖w‖ ∧ ‖w‖ < 2 ∧
      (‖w‖ ^ 2)⁻¹ = squareLevel (squareCoord y) ∧ toTorus T (T 0 (t, w)) = y := by
  obtain ⟨hl, hl'⟩ := squareLevel_mem hy hp
  obtain ⟨⟨hu, hv⟩, he⟩ := squareCoord_mem hy
  set L := squareLevel (squareCoord y) with hL
  set z := squareCoord y
  have hz : z ≠ 0 := fun h => by
    rw [hL, h] at hl
    simp [squareLevel] at hl
    linarith
  have hs : 0 < (Real.sqrt L)⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (by linarith))
  set w : ℂ := ((Real.sqrt L)⁻¹ : ℝ) * (torusCoord 0 y : ℂ)
  have hw : ‖w‖ = (Real.sqrt L)⁻¹ := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hs.le]
  have hwl : (‖w‖ ^ 2)⁻¹ = L := by rw [hw, inv_pow, inv_inv, Real.sq_sqrt (by linarith)]
  refine ⟨Complex.arg z, w, rfl, ?_, ?_, hwl, ?_⟩
  · rw [hw, one_lt_inv₀ (Real.sqrt_pos.2 (by linarith)), Real.sqrt_lt' one_pos]
    simpa using hl'
  · rw [hw, inv_lt_comm₀ (Real.sqrt_pos.2 (by linarith)) two_pos, Real.lt_sqrt (by norm_num)]
    linarith
  · conv_rhs => rw [← he]
    rw [toTorus, shell_data T |>.2, hwl, discCoord_apply, phase_ofReal_mul hs]
    show squareInTorus _ (squarePoint _ (phase z : ℂ)) = _
    rw [coe_phase hz, squarePoint_squareLevel hz hu.le hv.le]

variable [IsManifold (𝓡 3) ∞ M]

/-- The level of the shell is smooth off the core. -/
theorem contMDiffAt_shellLevel {t : ℝ} {w : ℂ} (hw : w ≠ 0) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (shellLevel T) (T 0 (t, w)) := by
  have h : ContDiffAt ℝ ∞ (fun v : ℂ => (‖v‖ ^ 2)⁻¹) (discCoord T (T 0 (t, w))) := by
    rw [discCoord_apply]
    exact (contDiff_norm_sq ℝ).contDiffAt.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 hw))
  exact h.contMDiffAt.comp _ (contMDiffAt_discCoord T (mem_range_self _))

/-- The map of the shell to the torus is continuous outside the core up to the boundary. -/
theorem continuousAt_toTorus {t : ℝ} {w : ℂ} (hw : w ≠ 0) :
    ContinuousAt (toTorus T) (T 0 (t, w)) := by
  have ha := (contMDiffAt_angleCoord T (y := T 0 (t, w)) (mem_range_self _)).continuousAt
  have hl := (contMDiffAt_shellLevel T (t := t) hw).continuousAt
  have hd : ContinuousAt (fun y => phase (discCoord T y)) (T 0 (t, w)) :=
    ((contMDiffAt_phase (by rwa [discCoord_apply])).comp (T 0 (t, w))
      (contMDiffAt_discCoord T (mem_range_self _))).continuousAt
  have hq : ContinuousAt (fun y => (angleCoord T y : ℂ)) (T 0 (t, w)) :=
    continuous_subtype_val.continuousAt.comp ha
  have hr : ContinuousAt (fun y => squareRadius (shellLevel T y) (angleCoord T y : ℂ))
      (T 0 (t, w)) := by
    refine Real.continuous_sqrt.continuousAt.comp ((continuousAt_const.mul hl).div ?_ (by positivity))
    exact continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp (continuousAt_const.sub
      ((continuousAt_const.mul hl).mul (((Complex.continuous_re.continuousAt.comp hq).pow 2).mul
        ((Complex.continuous_im.continuousAt.comp hq).pow 2)))))
  exact continuous_squareInTorus.continuousAt.comp
    (f := fun y => (phase (discCoord T y), shellSquare T y))
    (hd.prodMk ((Complex.continuous_ofReal.continuousAt.comp hr).mul hq))

/-- The map of the shell to the torus is smooth inside and on the boundary off the diagonals. -/
theorem contMDiffAt_toTorus {t : ℝ} {w : ℂ} (hw : w ≠ 0)
    (hd : 0 < 1 - 4 * (‖w‖ ^ 2)⁻¹ *
      ((Circle.exp t : ℂ).re ^ 2 * (Circle.exp t : ℂ).im ^ 2)) :
    ContMDiffAt (𝓡 3) (𝓡 3) ∞ (toTorus T) (T 0 (t, w)) := by
  refine contMDiffAt_squareInTorus ?_ ?_
  · exact (contMDiffAt_phase (by rwa [discCoord_apply])).comp (T 0 (t, w))
      (contMDiffAt_discCoord T (mem_range_self _))
  · have h : ContDiffAt ℝ ∞ (fun a : ℝ × ℂ => squarePoint a.1 a.2)
        (shellLevel T (T 0 (t, w)), (angleCoord T (T 0 (t, w)) : ℂ)) := by
      rw [shell_data T |>.1, angleCoord_apply]
      exact contDiffAt_squarePoint (by positivity) hd
    exact h.contMDiffAt.comp (T 0 (t, w)) ((contMDiffAt_shellLevel T hw).prodMk_space
      (contMDiff_coe_sphere.contMDiffAt.comp (T 0 (t, w))
        (contMDiffAt_angleCoord T (mem_range_self _))))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The inverse in square coordinates is smooth off the centre. -/
theorem contMDiffAt_fromSquare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {f : N → Circle} {g : N → ℂ} {x : N} (hf : ContMDiffAt J (𝓡 1) ∞ f x)
    (hg : ContMDiffAt J 𝓘(ℝ, ℂ) ∞ g x) (hL : 0 < squareLevel (g x)) :
    ContMDiffAt J (𝓡 3) ∞ (fun y => fromSquare T (f y) (g y)) x := by
  have hz : g x ≠ 0 := fun h => by simp [h, squareLevel] at hL
  have hs : ContDiffAt ℝ ∞ (fun z : ℂ => ((Real.sqrt (squareLevel z))⁻¹ : ℝ)) (g x) := by
    have : ContDiff ℝ ∞ squareLevel :=
      ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub
        ((Complex.reCLM.contDiff.pow 2).mul (Complex.imCLM.contDiff.pow 2))
    exact (this.contDiffAt.sqrt hL.ne').inv (Real.sqrt_pos.2 hL).ne'
  have h2 : ContMDiffAt J 𝓘(ℝ, ℂ) ∞
      (fun y => (((Real.sqrt (squareLevel (g y)))⁻¹ : ℝ) : ℂ) * (f y : ℂ)) x := by
    have hm : ContDiff ℝ ∞ (fun a : ℂ × ℂ => a.1 * a.2) := contDiff_fst.mul contDiff_snd
    exact ContMDiffAt.comp (g := fun a : ℂ × ℂ => a.1 * a.2) x hm.contMDiff.contMDiffAt
      (((Complex.ofRealCLM.contDiff.contDiffAt.comp _ hs).contMDiffAt.comp x hg).prodMk_space
        (contMDiff_coe_sphere.contMDiffAt.comp x hf))
  exact ContMDiffAt.comp (g := fun a : ℂ × ℂ => tubePoint T a.1 a.2) x
    (contMDiffAt_tubePoint T hz _) (hg.prodMk_space h2)

end GaugeAnalysis.KnotClosure

end
