/-
The maps of the exterior of a knot and of the thickened annulus to the closed manifold.
-/
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Duals
import Canon.Lemmas.GaugeAnalysis.KnotClosure.Edges
import Canon.Sutured.Closure

/-!
# The two pieces of a closure of the exterior of a knot

The exterior goes into the closed manifold by the inclusion inside and by the square on the
boundary, and the thickened annulus `[-1, 1] × S¹ × [0, 1]` goes to the half `re a ≤ 0` of the
torus piece.

## Main definitions and results

* `GaugeAnalysis.KnotClosure.inclM`, `GaugeAnalysis.KnotClosure.inclT`: the two maps, with their injectivity,
  what they glue and cover, and the differential of the first off the corners.
-/

open Set Filter Topology Real Function
open scoped Manifold ContDiff

noncomputable section

namespace GaugeAnalysis.KnotClosure

open KnotExterior

attribute [local instance] finrank_real_complex_fact'

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

open Classical in
/-- The map of the exterior to the closed manifold. -/
def inclM (x : Shell T) : Closed T :=
  if h : x.val ∈ exteriorInterior T then (gluing T).inl ⟨x.val, h⟩
  else (gluing T).inr (toPiece T x.val)

/-- The points of the exterior are those of the complement of the closed tube and the boundary. -/
theorem mem_exteriorInterior_or (x : Shell T) :
    x.val ∈ exteriorInterior T ∨ ∃ (t : ℝ) (w : ℂ), ‖w‖ = 1 ∧ x.val = T 0 (t, w) := by
  rcases (Shell.levelFn_nonneg x).lt_or_eq with h | h
  · exact Or.inl h
  · obtain ⟨t, w, hw, e⟩ := (levelFn_eq_zero_iff T _).1 h.symm
    exact Or.inr ⟨t, w, hw, e.symm⟩

/-- The map of the exterior at its boundary. -/
theorem inclM_of_norm_eq {x : Shell T} {t : ℝ} {w : ℂ} (hw : ‖w‖ = 1) (hx : x.val = T 0 (t, w)) :
    inclM x = (gluing T).inr (toPiece T x.val) := by
  rw [inclM, dif_neg]
  rw [hx, apply_mem_exteriorInterior_iff, hw]
  exact lt_irrefl _

/-- Near the boundary the map of the exterior is the square. -/
theorem inclM_eventuallyEq {x : Shell T} {t : ℝ} {w : ℂ} (hw : ‖w‖ < 2) (hx : x.val = T 0 (t, w)) :
    inclM =ᶠ[𝓝 x] fun y : Shell T => (gluing T).inr (toPiece T y.val) := by
  have hO : IsOpen (T 0 '' (univ ×ˢ Metric.ball 0 2)) :=
    (T.isOpenMap 0) _ (isOpen_univ.prod Metric.isOpen_ball)
  filter_upwards [Shell.contMDiff_val.continuous.continuousAt.eventually
    (hO.mem_nhds ⟨(t, w), ⟨trivial, by simpa using hw⟩, hx.symm⟩)] with y hy
  rw [inclM]
  split_ifs with h
  · exact ((gluing T).inr_σ (x := ⟨y.val, h⟩) hy).symm
  · rfl

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- A point of the exterior in the tube has radius at least `1`. -/
theorem one_le_norm_of_val {y : Shell T} {t : ℝ} {w : ℂ} (h : y.val = T 0 (t, w)) : 1 ≤ ‖w‖ := by
  have hy : y.val ∈ T.exterior := (y : ↥T.exterior).2
  rw [h] at hy
  exact T.apply_mem_exterior_iff.1 hy

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The square of a boundary point is a point of the edge of the square. -/
theorem coe_toPiece_boundary {t : ℝ} {w : ℂ} (hw : ‖w‖ = 1) :
    (toPiece T (T 0 (t, w))).1 =
      squareInTorus (phase w) (squarePoint 1 (Circle.exp t : ℂ)) := by
  rw [coe_toPiece T hw.ge (by linarith), toTorus, (shell_data T).2, discCoord_apply, hw, one_pow,
    inv_one]

/-- An edge point of the square is off the open square. -/
theorem squareInTorus_edge (p : Circle) {z : ℂ} (hu : z.re ^ 2 ≤ 1)
    (hL : squareLevel z = 1) : squareInTorus p z ∉ openSquare := by
  intro h
  obtain ⟨hu0, hu1⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one z.re).1 hu)
  have e1 : (1 - z.re ^ 2) * (1 - z.im ^ 2) = 0 := by rw [squareLevel] at hL; linear_combination -hL
  rcases mul_eq_zero.1 e1 with e | e
  · have hre := h.1
    rw [squareInTorus, torusCoord_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re] at hre
    rcases (sq_eq_one_iff.1 (by linarith : z.re ^ 2 = 1)) with e | e <;> rw [e] at hre <;>
      simp at hre
  · have hb := h.2
    rw [squareInTorus, torusCoord_two, Complex.mem_slitPlane_iff_arg] at hb
    refine hb.1 ?_
    have hexp : Circle.exp (π * z.im) = Circle.exp π := by
      rcases (sq_eq_one_iff.1 (by linarith : z.im ^ 2 = 1)) with e | e
      · rw [e, mul_one]
      · rw [e, mul_neg_one]
        exact Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
    rw [hexp, Circle.arg_exp (by linarith [pi_pos]) le_rfl]

/-- The boundary goes off the open square. -/
theorem toPiece_boundary_notMem {t : ℝ} {w : ℂ} (hw : ‖w‖ = 1) :
    toPiece T (T 0 (t, w)) ∉ (gluing T).V := by
  show (toPiece T (T 0 (t, w))).1 ∉ openSquare
  rw [coe_toPiece_boundary hw]
  have hq := circle_re_sq_add (Circle.exp t)
  exact squareInTorus_edge _ (squarePoint_mem one_pos le_rfl hq).1
    (squareLevel_squarePoint one_pos le_rfl hq)

/-- The map of the exterior is continuous. -/
theorem continuous_inclM : Continuous (inclM : Shell T → Closed T) := by
  classical
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases h : ∃ (t : ℝ) (w : ℂ), ‖w‖ < 2 ∧ x.val = T 0 (t, w)
  · obtain ⟨t, w, hw, hx⟩ := h
    refine ContinuousAt.congr ?_ (inclM_eventuallyEq hw hx).symm
    have hw1 : 1 ≤ ‖w‖ := one_le_norm_of_val hx
    refine (gluing T).continuous_inr.continuousAt.comp
      (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
    have hc : ContinuousAt (toTorus T) x.val := by
      rw [hx]; exact continuousAt_toTorus T (norm_pos_iff.1 (one_pos.trans_le hw1))
    refine (hc.comp Shell.contMDiff_val.continuous.continuousAt).congr ?_
    have hO : IsOpen (T 0 '' (univ ×ˢ Metric.ball 0 2)) :=
      (T.isOpenMap 0) _ (isOpen_univ.prod Metric.isOpen_ball)
    filter_upwards [Shell.contMDiff_val.continuous.continuousAt.eventually
      (hO.mem_nhds ⟨(t, w), ⟨trivial, by simpa using hw⟩, hx.symm⟩)] with y hy
    obtain ⟨⟨s, v⟩, ⟨-, hv⟩, e⟩ := hy
    have hv1 : 1 ≤ ‖v‖ := one_le_norm_of_val e.symm
    show toTorus T y.val = (toPiece T y.val).1
    rw [← e, coe_toPiece T hv1 (by simpa using hv)]
  · have hi : x.val ∈ exteriorInterior T := (mem_exteriorInterior_or x).resolve_right
      fun ⟨t, w, hw, hx⟩ => h ⟨t, w, by linarith, hx⟩
    refine (gluing T).continuous_inl.continuousAt.comp
      (f := fun y : Shell T => if hy : y.val ∈ exteriorInterior T then (⟨y.val, hy⟩ :
        exteriorInterior T) else basePoint T) ?_ |>.congr ?_
    · refine IsInducing.subtypeVal.continuousAt_iff.2
        ((Shell.contMDiff_val.continuous.continuousAt).congr ?_)
      filter_upwards [Shell.contMDiff_val.continuous.continuousAt.eventually
        ((exteriorInterior T).isOpen.mem_nhds hi)] with y hy
      simp [show y.val ∈ exteriorInterior T from hy]
    · filter_upwards [Shell.contMDiff_val.continuous.continuousAt.eventually
        ((exteriorInterior T).isOpen.mem_nhds hi)] with y hy
      simp [inclM, show y.val ∈ exteriorInterior T from hy]

/-- A point of the thickened annulus in the piece. -/
def annulusPoint (q : Icc (-1 : ℝ) 1 × (Circle × unitInterval)) : piece :=
  ⟨torusPoint q.2.1 (Circle.exp (π / 2 * (1 + 2 * (q.2.2 : ℝ)))) (Circle.exp (π * (q.1 : ℝ))),
    mem_piece_of_re_nonpos (by
      rw [torusCoord_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        show π / 2 * (1 + 2 * (q.2.2 : ℝ)) = π * (q.2.2 : ℝ) + π / 2 by ring, Real.cos_add_pi_div_two,
        neg_nonpos]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg pi_pos.le q.2.2.2.1)
        (mul_le_of_le_one_right pi_pos.le q.2.2.2.2))⟩

/-- The map of the thickened annulus. -/
def inclT (q : Icc (-1 : ℝ) 1 × (Circle × unitInterval)) : Closed T :=
  (gluing T).inr (annulusPoint q)

/-- The map of the thickened annulus is continuous. -/
theorem continuous_inclT : Continuous (inclT : _ → Closed T) :=
  (gluing T).continuous_inr.comp <| Continuous.subtype_mk
    (continuous_torusPoint.comp (f := fun q : Icc (-1 : ℝ) 1 × (Circle × unitInterval) =>
      (q.2.1, Circle.exp (π / 2 * (1 + 2 * (q.2.2 : ℝ))), Circle.exp (π * (q.1 : ℝ)))) (by fun_prop)) _

/-- The point of the circle of the annulus over a point of the collar. -/
def turnPoint (i : Fin 2) (z : Circle) : Circle :=
  ⟨discPoint i z, mem_sphere_zero_iff_norm.2 ((norm_discPoint i _).trans (Circle.norm_coe z))⟩

/-- The side `0` or `1` of the annulus at the suture `i`. -/
def sideLevel (i : Fin 2) : unitInterval := if i = 0 then 0 else 1

/-- The collar of a suture goes to the edge of the thickened annulus. -/
theorem inclT_edge (i : Fin 2) (z : Circle) (t : Icc (-1 : ℝ) 1) :
    inclT (t, turnPoint i z, sideLevel i) = inclM (collar (T := T) i (z, (t : ℝ))) := by
  have hn : ‖discPoint i (z : ℂ)‖ = 1 := (norm_discPoint i _).trans (Circle.norm_coe z)
  rw [inclM_of_norm_eq hn (val_collar i _), inclT]
  refine congrArg _ (Subtype.ext ?_)
  rw [val_collar, coe_toPiece_boundary hn,
    squarePoint_annulusParam i ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 t.2)), squareInTorus]
  have hp : phase (discPoint i (z : ℂ)) = turnPoint i z := by
    refine Circle.ext ?_
    rw [coe_phase (norm_ne_zero_iff.1 (by rw [hn]; norm_num)), hn]
    simp [turnPoint]
  show torusPoint _ _ _ = _
  rw [hp]
  refine congrArg₂ (fun a b => torusPoint _ a b) ?_ rfl
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · simp [sideLevel, sideSign]
  · exact Circle.exp_eq_exp.2 ⟨1, by simp [sideLevel, sideSign]; ring⟩

/-- The map of the thickened annulus is injective off either end. -/
theorem injOn_inclT {s : ℝ} (hs : s = 1 ∨ s = -1) :
    InjOn (inclT : _ → Closed T)
      {q : Icc (-1 : ℝ) 1 × (Circle × unitInterval) | (q.1 : ℝ) ≠ s} := by
  rintro ⟨t, p, r⟩ ht ⟨t', p', r'⟩ ht' h
  have h' := congrArg Subtype.val ((gluing T).inr_injective h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (by simpa [annulusPoint] using congrArg (torusCoord 1) h')
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (by simpa [annulusPoint] using congrArg (torusCoord 2) h')
  have hp : p = p' := by simpa [annulusPoint] using congrArg (torusCoord 0) h'
  simp only [mem_ofPred_eq] at ht ht'
  obtain ⟨r0, r1⟩ := r.2
  obtain ⟨r0', r1'⟩ := r'.2
  obtain ⟨t0, t1⟩ := t.2
  obtain ⟨t0', t1'⟩ := t'.2
  have hr : (r : ℝ) - r' = 2 * m := mul_left_cancel₀ pi_ne_zero (by linear_combination hm)
  have htt : (t : ℝ) - t' = 2 * n := mul_left_cancel₀ pi_ne_zero (by linear_combination hn)
  have hm0 : m = 0 := by
    have h1 : (m : ℝ) < 1 := by linarith
    have h2 : (-1 : ℝ) < m := by linarith
    have g1 : m < 1 := by exact_mod_cast h1
    have g2 : -1 < m := by exact_mod_cast h2
    omega
  have hn0 : n = 0 := by
    have h1 : (n : ℝ) ≤ 1 := by linarith
    have h2 : (-1 : ℝ) ≤ n := by linarith
    have g1 : n ≤ 1 := by exact_mod_cast h1
    have g2 : -1 ≤ n := by exact_mod_cast h2
    rcases (show n = -1 ∨ n = 0 ∨ n = 1 by omega) with rfl | rfl | rfl
    · push_cast at htt
      rcases hs with rfl | rfl
      · exact absurd (by linarith : (t' : ℝ) = 1) ht'
      · exact absurd (by linarith : (t : ℝ) = -1) ht
    · rfl
    · push_cast at htt
      rcases hs with rfl | rfl
      · exact absurd (by linarith : (t : ℝ) = 1) ht
      · exact absurd (by linarith : (t' : ℝ) = -1) ht'
  subst hm0 hn0
  simp only [Int.cast_zero, mul_zero, sub_eq_zero] at hr htt
  exact Prod.ext (Subtype.ext htt) (Prod.ext hp (Subtype.ext hr))

variable (T) in
/-- The point of the exterior over given boundary parameters. -/
def boundaryPoint (t : ℝ) (w : ℂ) (hw : ‖w‖ = 1) : Shell T :=
  (⟨T 0 (t, w), T.apply_mem_exterior_iff.2 hw.ge⟩ : ↥T.exterior)

/-- The map of the exterior is injective off the top and off the bottom. -/
theorem injOn_inclM {s : ℝ} (hs : s = 1 ∨ s = -1) {A : Set (Shell T)}
    (hA : ∀ (x : Shell T) (t : ℝ) (w : ℂ), ‖w‖ = 1 → x.val = T 0 (t, w) → x ∉ A →
      (squarePoint 1 (Circle.exp t : ℂ)).im ≠ s) :
    InjOn (inclM : Shell T → Closed T) Aᶜ := by
  intro x hx y hy h
  rcases mem_exteriorInterior_or x with hxi | ⟨t, w, hw, hxv⟩ <;>
    rcases mem_exteriorInterior_or y with hyi | ⟨t', w', hw', hyv⟩
  · rw [inclM, inclM, dif_pos hxi, dif_pos hyi] at h
    exact Shell.isEmbedding_val.injective
      (congrArg (fun a : exteriorInterior T => a.1) ((gluing T).inl_injective h))
  · rw [inclM_of_norm_eq hw' hyv, inclM, dif_pos hxi] at h
    obtain ⟨hU, e⟩ := (gluing T).inl_eq_inr_iff.1 h
    exact absurd (e ▸ (gluing T).σ_mem _ hU) (hyv ▸ toPiece_boundary_notMem hw')
  · rw [inclM_of_norm_eq hw hxv, inclM, dif_pos hyi] at h
    obtain ⟨hU, e⟩ := (gluing T).inl_eq_inr_iff.1 h.symm
    exact absurd (e ▸ (gluing T).σ_mem _ hU) (hxv ▸ toPiece_boundary_notMem hw)
  · have hz := hA x t w hw hxv hx
    have hz' := hA y t' w' hw' hyv hy
    rw [inclM_of_norm_eq hw hxv, inclM_of_norm_eq hw' hyv, hxv, hyv] at h
    have h' := congrArg Subtype.val ((gluing T).inr_injective h)
    rw [coe_toPiece_boundary hw, coe_toPiece_boundary hw'] at h'
    have hq := circle_re_sq_add (Circle.exp t)
    have hq' := circle_re_sq_add (Circle.exp t')
    obtain ⟨hu, hv, -⟩ := squarePoint_mem one_pos le_rfl hq
    obtain ⟨hu', hv', -⟩ := squarePoint_mem one_pos le_rfl hq'
    obtain ⟨u0, u1⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hu)
    obtain ⟨v0, v1⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hv)
    obtain ⟨u0', u1'⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hu')
    obtain ⟨v0', v1'⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hv')
    set z := squarePoint 1 (Circle.exp t : ℂ) with hzdef
    set z' := squarePoint 1 (Circle.exp t' : ℂ) with hzdef'
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (by simpa [squareInTorus] using congrArg (torusCoord 1) h')
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (by simpa [squareInTorus] using congrArg (torusCoord 2) h')
    have hp : phase w = phase w' := by simpa [squareInTorus] using congrArg (torusCoord 0) h'
    have hre : z.re - z'.re = 4 * m :=
      mul_left_cancel₀ pi_ne_zero (by linear_combination 2 * hm)
    have him : z.im - z'.im = 2 * n := mul_left_cancel₀ pi_ne_zero (by linear_combination hn)
    have hm0 : m = 0 := by
      have h1 : (m : ℝ) < 1 := by linarith
      have h2 : (-1 : ℝ) < m := by linarith
      have g1 : m < 1 := by exact_mod_cast h1
      have g2 : -1 < m := by exact_mod_cast h2
      omega
    have hn0 : n = 0 := by
      have h1 : (n : ℝ) ≤ 1 := by linarith
      have h2 : (-1 : ℝ) ≤ n := by linarith
      have g1 : n ≤ 1 := by exact_mod_cast h1
      have g2 : -1 ≤ n := by exact_mod_cast h2
      rcases (show n = -1 ∨ n = 0 ∨ n = 1 by omega) with rfl | rfl | rfl
      · push_cast at him
        rcases hs with rfl | rfl
        · exact absurd (by linarith : z'.im = 1) hz'
        · exact absurd (by linarith : z.im = -1) hz
      · rfl
      · push_cast at him
        rcases hs with rfl | rfl
        · exact absurd (by linarith : z.im = 1) hz
        · exact absurd (by linarith : z'.im = -1) hz'
    subst hm0 hn0
    simp only [Int.cast_zero, mul_zero, sub_eq_zero] at hre him
    have hzz : phase z = phase z' := by rw [Complex.ext hre him]
    rw [hzdef, hzdef', squarePoint, squarePoint, phase_ofReal_mul (squareRadius_pos one_pos),
      phase_ofReal_mul (squareRadius_pos one_pos)] at hzz
    have hww : w = w' := by
      have := congrArg Subtype.val hp
      rwa [coe_phase (norm_ne_zero_iff.1 (by rw [hw]; norm_num)),
        coe_phase (norm_ne_zero_iff.1 (by rw [hw']; norm_num)), hw, hw', Complex.ofReal_one,
        div_one, div_one] at this
    refine Shell.isEmbedding_val.injective ?_
    rw [hxv, hyv, hww]
    exact tube_apply_eq_of_exp_eq T hzz w'

/-- Off an end of the product the pieces meet in the annuli only. -/
theorem eq_sideLevel_of_inclM_eq_inclT {x : Shell T} {q : Icc (-1 : ℝ) 1 × (Circle × unitInterval)}
    (h : inclM x = inclT q) : ∃ i, q.2.2 = sideLevel i := by
  rcases mem_exteriorInterior_or x with hxi | ⟨t, w, hw, hxv⟩
  · rw [inclM, dif_pos hxi, inclT] at h
    obtain ⟨hU, e⟩ := (gluing T).inl_eq_inr_iff.1 h
    have hm : (annulusPoint q).1 ∈ openSquare := e ▸ (gluing T).σ_mem _ hU
    have h1 := hm.1
    rw [annulusPoint, torusCoord_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      show π / 2 * (1 + 2 * (q.2.2 : ℝ)) = π * (q.2.2 : ℝ) + π / 2 by ring,
      Real.cos_add_pi_div_two, neg_pos] at h1
    exact absurd h1 (not_lt.2 (Real.sin_nonneg_of_nonneg_of_le_pi
      (mul_nonneg pi_pos.le q.2.2.2.1) (mul_le_of_le_one_right pi_pos.le q.2.2.2.2)))
  · rw [inclM_of_norm_eq hw hxv, inclT, hxv] at h
    have h' := congrArg Subtype.val ((gluing T).inr_injective h)
    rw [coe_toPiece_boundary hw] at h'
    have hu := (squarePoint_mem one_pos le_rfl (circle_re_sq_add (Circle.exp t))).1
    obtain ⟨u0, u1⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hu)
    set u := (squarePoint 1 (Circle.exp t : ℂ)).re
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1
      (by simpa only [squareInTorus, annulusPoint, torusCoord_one] using congrArg (torusCoord 1) h')
    obtain ⟨r0, r1⟩ := q.2.2.2
    have hu' : u = 1 + 2 * (q.2.2 : ℝ) + 4 * m :=
      mul_left_cancel₀ pi_ne_zero (by linear_combination 2 * hm)
    have h1 : (m : ℝ) ≤ 0 := by linarith
    have h2 : (-1 : ℝ) ≤ m := by linarith
    have g1 : m ≤ 0 := by exact_mod_cast h1
    have g2 : -1 ≤ m := by exact_mod_cast h2
    rcases (show m = 0 ∨ m = -1 by omega) with rfl | rfl <;> push_cast at hu'
    · exact ⟨0, Subtype.ext ((show (q.2.2 : ℝ) = 0 by linarith).trans (by simp [sideLevel]))⟩
    · exact ⟨1, Subtype.ext ((show (q.2.2 : ℝ) = 1 by linarith).trans (by simp [sideLevel]))⟩

/-- The two pieces fill the closed manifold. -/
theorem range_union_range : range (inclM : Shell T → Closed T) ∪ range inclT = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨x | y, rfl⟩ := (gluing T).surjective_proj p
  · refine Or.inl ⟨(⟨x.1, (mem_exterior_iff T _).2 (le_of_lt x.2)⟩ : ↥T.exterior), ?_⟩
    exact (dif_pos x.2).trans rfl
  show (gluing T).inr y ∈ _
  by_cases hV : y ∈ (gluing T).V
  · refine Or.inl ⟨(⟨((gluing T).τ y).1, (mem_exterior_iff T _).2 (le_of_lt ((gluing T).τ y).2)⟩ :
      ↥T.exterior), ?_⟩
    exact (dif_pos ((gluing T).τ y).2).trans ((gluing T).inr_of_mem hV).symm
  set α := Complex.arg (torusCoord 1 y.1 : ℂ) with hα
  set β := Complex.arg (torusCoord 2 y.1 : ℂ) with hβ
  have hb : Circle.exp (π * (β / π)) = torusCoord 2 y.1 := by
    rw [mul_div_cancel₀ _ pi_ne_zero, Circle.exp_arg]
  have hβm : β / π ∈ Icc (-1 : ℝ) 1 := by
    obtain ⟨b0, b1⟩ := abs_le.1 (Complex.abs_arg_le_pi (torusCoord 2 y.1 : ℂ))
    constructor
    · rw [le_div_iff₀ pi_pos]; linarith
    · rw [div_le_one pi_pos]; linarith
  rcases le_or_gt (torusCoord 1 y.1 : ℂ).re 0 with ha | ha
  · obtain ⟨r, hr, hexp⟩ : ∃ r ∈ Icc (0 : ℝ) 1,
        Circle.exp (π / 2 * (1 + 2 * r)) = torusCoord 1 y.1 := by
      have h0 : π / 2 ≤ |α| := not_lt.1 fun h =>
        ha.not_gt (by rcases Complex.abs_arg_lt_pi_div_two_iff.1 h with h | h
                      · exact h
                      · exact absurd h (Circle.coe_ne_zero _))
      obtain ⟨a0, a1⟩ := abs_le.1 (Complex.abs_arg_le_pi (torusCoord 1 y.1 : ℂ))
      rcases le_abs.1 h0 with h | h
      · refine ⟨α / π - 1 / 2, ⟨?_, ?_⟩, ?_⟩
        · rw [sub_nonneg, le_div_iff₀ pi_pos]; linarith
        · rw [sub_le_iff_le_add, div_le_iff₀ pi_pos]; nlinarith [pi_pos]
        · rw [show π / 2 * (1 + 2 * (α / π - 1 / 2)) = α by field_simp; ring, Circle.exp_arg]
      · refine ⟨α / π + 3 / 2, ⟨?_, ?_⟩, ?_⟩
        · rw [← sub_le_iff_le_add, le_div_iff₀ pi_pos]; nlinarith [pi_pos]
        · rw [← le_sub_iff_add_le, div_le_iff₀ pi_pos]; nlinarith [pi_pos]
        · conv_rhs => rw [← Circle.exp_arg (torusCoord 1 y.1)]
          exact Circle.exp_eq_exp.2 ⟨1, by rw [← hα]; field_simp; ring⟩
    refine Or.inr ⟨(⟨β / π, hβm⟩, torusCoord 0 y.1, ⟨r, hr⟩), congrArg _ (Subtype.ext ?_)⟩
    show torusPoint _ _ _ = _
    rw [hexp, hb, torusPoint_torusCoord]
  · have hbm : torusCoord 2 y.1 = Circle.exp π := by
      have hs : (torusCoord 2 y.1 : ℂ) ∉ Complex.slitPlane := fun hs => hV ⟨ha, hs⟩
      rw [Complex.mem_slitPlane_iff_arg, not_and_or, not_not, not_not] at hs
      rcases hs with hs | hs
      · rw [← Circle.exp_arg (torusCoord 2 y.1), hs]
      · exact absurd hs (Circle.coe_ne_zero _)
    set z : ℂ := ⟨2 / π * α, 1⟩ with hz
    have hαlt : |α| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
    have hz1 : z.re ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_mul, abs_of_pos (by positivity : 0 < 2 / π),
        div_mul_eq_mul_div, div_le_one pi_pos]
      linarith
    have hz0 : z ≠ 0 := fun e => one_ne_zero (α := ℝ) (congrArg Complex.im e)
    have hL : squareLevel z = 1 := by simp [squareLevel, hz]
    refine Or.inl ⟨boundaryPoint T (Complex.arg z) (torusCoord 0 y.1 : ℂ) (Circle.norm_coe _), ?_⟩
    rw [inclM_of_norm_eq (Circle.norm_coe _) rfl]
    refine congrArg _ (Subtype.ext ?_)
    show (toPiece T (T 0 (Complex.arg z, (torusCoord 0 y.1 : ℂ)))).1 = y.1
    rw [coe_toPiece_boundary (Circle.norm_coe _)]
    show squareInTorus _ (squarePoint 1 (phase z : ℂ)) = _
    have hsp := squarePoint_squareLevel hz0 hz1 (by simp [hz])
    rw [hL] at hsp
    rw [coe_phase hz0, hsp, squareInTorus]
    conv_rhs => rw [← torusPoint_torusCoord y.1, hbm]
    have hp : phase (torusCoord 0 y.1 : ℂ) = torusCoord 0 y.1 := by
      simpa using phase_ofReal_mul one_pos (torusCoord 0 y.1)
    rw [hp, show π / 2 * z.re = α by simp only [hz]; field_simp, show π * z.im = π by simp [hz],
      hα, Circle.exp_arg]

end GaugeAnalysis.KnotClosure

end
