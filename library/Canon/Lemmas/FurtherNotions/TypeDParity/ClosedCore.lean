/-
Maps of a bordered manifold to the circle near the marked disc and along the cores of the handles.
-/
import Canon.Lemmas.BorderedFloer.Gluing.CorePath
import Canon.Lemmas.BorderedFloer.Gluing.PieceEmbedding
import Canon.Lemmas.FloerTheory.BorderedUniqueness.NiceCode.SmoothedArcs
import Canon.Lemmas.FurtherNotions.TypeDParity.LoopDegree

/-!
# Maps to the circle along the cores

A map of a bordered manifold to the circle that is `1` on the marked disc of the boundary is, on
the punctured surface of a diagram that represents the manifold, a map that tends to `1` at the
puncture.  A logarithm of the map on the core of a handle changes along it by the degree along the
core closed by a diameter of the marked disc.

## Main definitions

* `BorderedFloer.GeneratorCount.IsClosedCore`: the core of a handle closed in the marked disc.

## Main results

* `BorderedFloer.GeneratorCount.log_core`: the logarithm on a core.
* `BorderedFloer.GeneratorCount.log_ray`: the logarithm on a ray at the puncture.
-/

open Set Filter Topology Metric Function BorderedFloer.Gluing BorderedFloer.PointedMatchedCircle
open FloerTheory.BorderedUniqueness.NiceCode
open scoped Manifold ContDiff Real

noncomputable section

namespace BorderedFloer.GeneratorCount

variable {k : ℕ} {Z : PointedMatchedCircle k} {M : Type*} [TopologicalSpace M]

/-- The turn of the point `q` of the marked circle. -/
def pointTurn (q : Fin (4 * k)) : ℝ :=
  ((q : ℝ) + 1 / 2) / (4 * k)

theorem pointTurn_mem (q : Fin (4 * k)) : pointTurn q ∈ Icc (0 : ℝ) 1 := by
  have h : ((q : ℕ) : ℝ) + 1 ≤ 4 * k := by exact_mod_cast q.2
  have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  exact ⟨div_nonneg (by linarith) (by linarith), div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- The loop runs from the centre of the marked disc out along the radius of the point `q` to the
middle of its side and back along the radius of the partner. -/
def IsClosedCore (φ : Z.Surface → M) (q : Fin (4 * k)) (γ : Circle → M) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1, γ (Circle.exp (π * r)) = φ (Surface.polar Z r (pointTurn q)) ∧
    γ (Circle.exp (-(π * r))) = φ (Surface.polar Z r (pointTurn (Z.partner q)))

/-- Every core can be closed in the marked disc. -/
theorem exists_isClosedCore {φ : Z.Surface → M} (hφ : Continuous φ) (q : Fin (4 * k)) :
    ∃ γ : C(Circle, M), IsClosedCore φ q γ := by
  let P : Fin (4 * k) → ℝ → Z.Surface := fun p r => Z.planePoint (r * sidePoint p (1 / 2))
  have hP : ∀ p, ∀ r ∈ Icc (0 : ℝ) 1, Surface.polar Z r (pointTurn p) = P p r := fun p r hr =>
    Z.polar_eq_side hr p (1 / 2)
  have hPc : ∀ p, ContinuousOn (P p) (Icc 0 1) := fun p =>
    Z.continuousOn_planePoint.comp (by fun_prop) fun r hr =>
      mem_closedBall_zero_iff.2 ((norm_smul_sidePoint hr.1 p _).trans_le hr.2)
  have h1 : P (Z.partner q) 1 = P q 1 := by
    simpa only [P, Complex.ofReal_one, one_mul] using Z.planePoint_middle q
  let g : ℝ → Z.Surface := fun t => if t ≤ 1 then P q t else P (Z.partner q) (2 - t)
  have hg : ∀ t, 1 ≤ t → g t = P (Z.partner q) (2 - t) := fun t ht => by
    rcases ht.eq_or_lt with rfl | h
    · rw [show (2 : ℝ) - 1 = 1 by norm_num, h1]
      exact if_pos le_rfl
    · exact if_neg h.not_ge
  have hgc : ContinuousOn g (Icc 0 2) := by
    rw [← Icc_union_Icc_eq_Icc zero_le_one one_le_two]
    refine ContinuousOn.union_of_isClosed ((hPc q).congr fun t ht => if_pos ht.2)
      (((hPc (Z.partner q)).comp (f := fun t : ℝ => 2 - t) (by fun_prop) fun t ht =>
        ⟨by linarith [ht.2], by linarith [ht.1]⟩).congr fun t ht => hg t ht.1) isClosed_Icc
          isClosed_Icc
  obtain ⟨γ, hγ⟩ := exists_loop (hφ.comp_continuousOn hgc) (congrArg φ (show g 2 = g 0 by
    rw [hg 2 one_le_two]
    simp [g, P]))
  refine ⟨γ, fun r hr => ⟨?_, ?_⟩⟩
  · rw [hγ r ⟨hr.1, hr.2.trans one_le_two⟩, hP q r hr]
    exact congrArg φ (if_pos hr.2)
  · rw [show -(π * r) = π * (2 - r) - 2 * π by ring, Circle.exp_sub, Circle.exp_two_pi, div_one,
      hγ _ ⟨by linarith [hr.2], by linarith [hr.1]⟩, hP _ r hr, Function.comp_apply,
      hg _ (by linarith [hr.2]), sub_sub_cancel]

/-- **The degree along a closed core.**  If the map is `1` on the marked disc and has a logarithm
on the core, the degree is the change of this logarithm along the core. -/
theorem log_core {φ : Z.Surface → M} {q : Fin (4 * k)} {γ : C(Circle, M)}
    (hγ : IsClosedCore φ q γ) {f : C(M, Circle)}
    (h1 : ∀ x ∈ Surface.markedDisc Z, f (φ x) = 1) {G : C(M, ℝ)}
    (hG : ∀ x ∈ Surface.handleCore Z (Z.matching q), f (φ x) = Circle.exp (G (φ x))) :
    G (φ (Surface.markedCircle Z (pointTurn (Z.partner q)))) =
      G (φ (Surface.markedCircle Z (pointTurn q))) + Circle.degree (f.comp γ) * (2 * π) := by
  -- the path
  have hfst : ∀ t ∈ Icc (0 : ℝ) 1, γ (Circle.exp (π * t)) = φ (Surface.polar Z t (pointTurn q)) :=
    fun t ht => (hγ t ht).1
  have hsnd : ∀ t ∈ Icc (1 : ℝ) 2, γ (Circle.exp (π * t)) =
      φ (Surface.polar Z (2 - t) (pointTurn (Z.partner q))) := fun t ht => by
    rw [← (hγ (2 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).2,
      show π * t = -(π * (2 - t)) + 2 * π by ring, Circle.exp_add, Circle.exp_two_pi, mul_one]
  have hdisc : ∀ t ∈ Icc (0 : ℝ) 2, t ≤ 1 / 2 ∨ 3 / 2 ≤ t → f (γ (Circle.exp (π * t))) = 1 := by
    rintro t ht (h | h)
    · rw [hfst t ⟨ht.1, by linarith⟩]
      exact h1 _ ⟨t, _, ⟨ht.1, h⟩, rfl⟩
    · rw [hsnd t ⟨by linarith, ht.2⟩]
      exact h1 _ ⟨2 - t, _, ⟨by linarith [ht.2], by linarith⟩, rfl⟩
  have hcore : ∀ t ∈ Icc (1 / 2 : ℝ) (3 / 2),
      f (γ (Circle.exp (π * t))) = Circle.exp (G (γ (Circle.exp (π * t)))) := fun t ht => by
    rcases le_total t 1 with h | h
    · rw [hfst t ⟨by linarith [ht.1], h⟩]
      exact hG _ ⟨q, t, rfl, ⟨ht.1, h⟩, rfl⟩
    · rw [hsnd t ⟨h, by linarith [ht.2]⟩]
      exact hG _ ⟨Z.partner q, 2 - t, Z.matching_partner q, ⟨by linarith [ht.2], by linarith⟩, rfl⟩
  let h : ℝ → ℝ := fun t => G (γ (Circle.exp (π * max (1 / 2) (min t (3 / 2)))))
  have hh : Continuous h := by fun_prop
  have he : ∀ t ∈ Icc (0 : ℝ) 2, Circle.exp (h t) = f (γ (Circle.exp (π * t))) := fun t ht => by
    rw [← hcore _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩]
    rcases le_total t (1 / 2) with h | h
    · rw [min_eq_left (by linarith), max_eq_left h, hdisc t ht (.inl h),
        hdisc _ (by norm_num) (.inl le_rfl)]
    rcases le_total t (3 / 2) with h' | h'
    · rw [min_eq_left h', max_eq_right h]
    · rw [min_eq_right h', max_eq_right (by norm_num), hdisc t ht (.inr h'),
        hdisc _ (by norm_num) (.inr le_rfl)]
  obtain ⟨d, hd⟩ := Circle.exp_eq_exp.1 (show Circle.exp (h 2) = Circle.exp (h 0) by
    rw [he 2 (by norm_num), he 0 (by norm_num), hdisc 2 (by norm_num) (.inr (by norm_num)),
      hdisc 0 (by norm_num) (.inl (by norm_num))])
  rw [degree_of_path (g := fun t => γ (Circle.exp (π * t))) (fun _ _ => rfl) f hh.continuousOn he
    hd]
  have e2 : h 2 = G (φ (Surface.markedCircle Z (pointTurn (Z.partner q)))) := by
    show G _ = _
    rw [min_eq_right (by norm_num), max_eq_right (by norm_num), hsnd _ (by norm_num)]
    norm_num [Surface.markedCircle]
  have e0 : h 0 = G (φ (Surface.markedCircle Z (pointTurn q))) := by
    show G _ = _
    rw [min_eq_left (by norm_num), max_eq_left (by norm_num), hfst _ (by norm_num)]
    rfl
  rw [← e2, ← e0, hd]

variable {H : AnalyticBorderedDiagram Z} {φ : Z.Surface → M} {e : H.Surface → M} {turn : ℝ → ℝ}

/-- The end of the punctured surface runs out to the marked circle. -/
def HasEnd (φ : Z.Surface → M) (e : H.Surface → M) (turn : ℝ → ℝ) : Prop :=
  ContinuousOn (fun v : ℝ × ℝ => if v.2 = 0 then φ (Surface.markedCircle Z v.1)
    else e (chartPolar H v.2 (turn v.1))) (Icc 0 1 ×ˢ Ico 0 1)

open Classical in
/-- The map of the punctured surface, with the value one at the puncture. -/
def collapse (H : AnalyticBorderedDiagram Z) (e : H.Surface → M) (f : C(M, Circle))
    (x : H.Surface) : Circle :=
  if x = H.puncture then 1 else f (e x)

theorem markedCircle_mem_markedDisc (t : ℝ) : Surface.markedCircle Z t ∈ Surface.markedDisc Z :=
  ⟨1 / 2, t, by norm_num, rfl⟩

theorem markedCircle_mem_handleCore (q : Fin (4 * k)) :
    Surface.markedCircle Z (pointTurn q) ∈ Surface.handleCore Z (Z.matching q) :=
  ⟨q, 1 / 2, rfl, by norm_num, rfl⟩

/-- A map that is `1` on the marked disc tends to `1` at the puncture. -/
theorem continuous_collapse (hc : ∀ x, x ≠ H.puncture → ContinuousAt e x)
    (hturn : AnalyticBorderedDiagram.IsTurn H.angle turn) (hend : HasEnd φ e turn)
    {f : C(M, Circle)} (h1 : ∀ x ∈ Surface.markedDisc Z, f (φ x) = 1) :
    Continuous (collapse H e f) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x = H.puncture
  · subst hx
    have hp : collapse H e f H.puncture = 1 := if_pos rfl
    rw [ContinuousAt, hp]
    intro U hU
    have key : ∀ᶠ r : ℝ in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 → r ∈ Ico (0 : ℝ) 1 →
        f (if r = 0 then φ (Surface.markedCircle Z t) else e (chartPolar H r (turn t))) ∈ U := by
      refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
      have h2 := eventually_nhdsWithin_iff.1 ((f.continuous.continuousAt.comp_continuousWithinAt
        (hend (t, 0) ⟨ht, le_rfl, one_pos⟩)).eventually_mem (s := U) (by
          simpa [h1 _ (markedCircle_mem_markedDisc t)] using hU))
      exact ((continuous_swap.tendsto ((0 : ℝ), t)).eventually h2).mono fun v hv h3 h4 =>
        hv ⟨h3, h4⟩
    have hp0 : Tendsto (fun x => ‖H.endChart x‖) (𝓝 H.puncture) (𝓝 0) := by
      have := (H.endChart.continuousAt H.endChart_spec.1).norm
      rwa [ContinuousAt, H.endChart_spec.2.1, norm_zero] at this
    show ∀ᶠ x in 𝓝 H.puncture, collapse H e f x ∈ U
    filter_upwards [hp0.eventually key, H.endChart.open_source.mem_nhds H.endChart_spec.1]
      with x hx hs
    by_cases hxp : x = H.puncture
    · rw [collapse, if_pos hxp]
      exact mem_of_mem_nhds hU
    obtain ⟨t, ht, hzt⟩ := exists_turn_eq (z := H.endChart x) hturn.1 hturn.2.2.1 hturn.2.2.2.1
    have hn : ‖H.endChart x‖ < 1 := by
      rw [← mem_ball_zero_iff, ← H.endChart_spec.2.2.1]
      exact H.endChart.map_source hs
    have hn0 : ‖H.endChart x‖ ≠ 0 := fun h => hxp (H.endChart.injOn hs H.endChart_spec.1
      ((norm_eq_zero.1 h).trans H.endChart_spec.2.1.symm))
    have := hx t ht ht ⟨norm_nonneg _, hn⟩
    rw [if_neg hn0, chartPolar, ← hzt, H.endChart.left_inv hs] at this
    rwa [collapse, if_neg hxp]
  · refine (f.continuous.continuousAt.comp (hc x hx)).congr ?_
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact (if_neg hy).symm

/-- **The logarithm along a ray.**  Let the map have a logarithm `G` on an arc and its core and,
on the surface, a logarithm `η` near the puncture.  Their difference on the ray of the arc is that
at the end. -/
theorem log_ray (hturn : AnalyticBorderedDiagram.IsTurn H.angle turn) (hend : HasEnd φ e turn)
    {f : C(M, Circle)} (h1 : ∀ x ∈ Surface.markedDisc Z, f (φ x) = 1) {F : C(H.Surface, Circle)}
    (hF : ∀ x, x ≠ H.puncture → F x = f (e x)) (hFp : F H.puncture = 1) {η : C(H.Surface, ℝ)}
    (hη : ∀ x ∈ disc H (1 / 2), F x = Circle.exp (η x)) {G : C(M, ℝ)} {q : Fin (4 * k)}
    (hG : ∀ y ∈ e '' (range (H.arc (Z.matching q)) \ {H.puncture}) ∪
      φ '' Surface.handleCore Z (Z.matching q), f y = Circle.exp (G y)) {r : ℝ}
    (hr : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    G (e (rayPoint H q r)) - η (rayPoint H q r) =
      G (φ (Surface.markedCircle Z (pointTurn q))) - η H.puncture := by
  have hq : turn (pointTurn q) = H.angle q := by
    rw [← hturn.2.2.2.2 q, pointTurn]
    push_cast
    rfl
  let E : ℝ → M := fun r => if r = 0 then φ (Surface.markedCircle Z (pointTurn q))
    else e (rayPoint H q r)
  have hE0 : E 0 = φ (Surface.markedCircle Z (pointTurn q)) := if_pos rfl
  have hE1 : ∀ r, r ≠ 0 → E r = e (rayPoint H q r) := fun r hr => if_neg hr
  have hE : ContinuousOn E (Icc 0 (1 / 2)) :=
    (hend.comp (f := fun r : ℝ => (pointTurn q, r)) (by fun_prop) fun r hr =>
      ⟨pointTurn_mem q, hr.1, by linarith [hr.2]⟩).congr fun r _ => by
        simp only [E, Function.comp_apply, hq]
        rfl
  have hP : ContinuousOn (rayPoint H q) (Icc 0 (1 / 2)) :=
    H.endChart.continuousOn_symm.comp (by fun_prop) fun r hr =>
      mem_endChart_target H ((Gluing.norm_polar hr.1).trans_lt (by linarith [hr.2]))
  have hP0 : rayPoint H q 0 = H.puncture := by
    rw [rayPoint, Complex.ofReal_zero, zero_mul, ← H.endChart_spec.2.1,
      H.endChart.left_inv H.endChart_spec.1]
  let u : ℝ → ℝ := fun r => G (E r) - η (rayPoint H q r)
  have hu : ContinuousOn u (Icc 0 (1 / 2)) :=
    (G.continuous.comp_continuousOn hE).sub (η.continuous.comp_continuousOn hP)
  have hu1 : ∀ r ∈ Icc (0 : ℝ) (1 / 2), Circle.exp (u r) = 1 := fun r hr => by
    rw [Circle.exp_sub, div_eq_one]
    rcases hr.1.eq_or_lt with rfl | h0
    · rw [hP0, ← hη _ (puncture_mem_disc H (by norm_num)), hFp, hE0,
        ← hG _ (.inr ⟨_, markedCircle_mem_handleCore q, rfl⟩)]
      exact h1 _ (markedCircle_mem_markedDisc _)
    · obtain ⟨-, h2, -, h3⟩ := rayPoint_spec H q (r := r) ⟨h0, by linarith [hr.2]⟩
      rw [hE1 r h0.ne', ← hG _ (.inl ⟨_, ⟨h3, h2⟩, rfl⟩), ← hF _ h2, hη]
      exact ⟨_, mem_closedBall_zero_iff.2 ((Gluing.norm_polar hr.1).trans_le hr.2), rfl⟩
  have : PreconnectedSpace (Icc (0 : ℝ) (1 / 2)) := Subtype.preconnectedSpace isPreconnected_Icc
  have h : u r = u 0 := congrFun (Circle.eq_of_exp_eq (A := Icc (0 : ℝ) (1 / 2))
    (F := fun r => u r) (G := fun _ => u 0) (continuousOn_iff_continuous_domRestrict.1 hu)
    continuous_const (fun r => by rw [hu1 r r.2, hu1 0 (by norm_num)]) ⟨0, by norm_num⟩ rfl)
    ⟨r, hr.1.le, hr.2⟩
  simpa only [u, hE0, hE1 r hr.1.ne', hP0] using h

end BorderedFloer.GeneratorCount
