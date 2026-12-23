/-
The tubes of the members of a twisted family.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Twist

/-!
# Tubes in twisted families

Below the band the orbits of a member of a twisted family are those of the field.  So its crossing
of the lower level by a box below the band is that of the field, and its crossing by the side of
the end is that of the moved point of the chart.  For the two extreme members the whole side of
the end, narrowed to the stretched square, crosses the lower level.

## Main definitions

* `HandleCalculus.Cerf.scaleBox c a b`: a box narrowed in the two normal directions;
* `HandleCalculus.Cerf.TwistData.endArg`, `endBox`: the tube of the end.

## Main results

* `HandleCalculus.Cerf.IsTwist.crossPoint_of_le`: crossings from below the band;
* `HandleCalculus.Cerf.IsTwist.crossPoint_band`: crossings from above it;
* `HandleCalculus.Cerf.IsTwist.crossPoint_side`: the side of the end;
* `HandleCalculus.Cerf.IsTwist.crossPoint_endBox`: the tube of the end in the extreme members.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

/-- A box narrowed by `a` and `b` in the real and imaginary normal directions. -/
def scaleBox {α : Type*} (c : ℂ × ℂ → α) (a b : ℝ) (q : ℂ × ℂ) : α :=
  c (q.1, ⟨a * q.2.re, b * q.2.im⟩)

/-- A normal coordinate scaled along the axes is no longer than the greater scale allows. -/
theorem norm_axes_le {a b δ : ℝ} (ha : |a| ≤ δ) (hb : |b| ≤ δ) (z : ℂ) :
    ‖(⟨a * z.re, b * z.im⟩ : ℂ)‖ ≤ δ * ‖z‖ := by
  have hδ : 0 ≤ δ := (abs_nonneg a).trans ha
  rw [Complex.norm_def, Complex.norm_def, Complex.normSq_apply, Complex.normSq_apply,
    ← Real.sqrt_sq hδ, ← Real.sqrt_mul (sq_nonneg δ), mul_add]
  refine Real.sqrt_le_sqrt (add_le_add ?_ ?_)
  · rw [show a * z.re * (a * z.re) = a ^ 2 * (z.re * z.re) by ring]
    exact mul_le_mul_of_nonneg_right (sq_abs a ▸ pow_le_pow_left₀ (abs_nonneg a) ha 2)
      (mul_self_nonneg _)
  · rw [show b * z.im * (b * z.im) = b ^ 2 * (z.im * z.im) by ring]
    exact mul_le_mul_of_nonneg_right (sq_abs b ▸ pow_le_pow_left₀ (abs_nonneg b) hb 2)
      (mul_self_nonneg _)

/-- The shift of the members which slide. -/
theorem twistGraph_slide (σ : ℝ) {x : ℝ} (hx : |x| ≤ 14) :
    twistGraph ![1, 1, σ, 1] x = -3 + 6 * σ * Real.smoothTransition ((9 - x ^ 2) / 5) := by
  rw [twistGraph, straightCut_of_le (by
    rw [div_pow, div_le_one (by norm_num)]
    nlinarith [abs_nonneg x, sq_abs x])]
  simp

/-- Narrowing fixes the first axis. -/
theorem scaleBox_zero {α : Type*} (c : ℂ × ℂ → α) (a b : ℝ) (u : ℂ) :
    scaleBox c a b (u, 0) = c (u, 0) := by
  simp [scaleBox]
  rfl

/-- A narrowed box stays in the box. -/
theorem axes_mem_boxDomain {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) {q : ℂ × ℂ}
    (hq : q ∈ boxDomain) : (q.1, (⟨a * q.2.re, b * q.2.im⟩ : ℂ)) ∈ boxDomain :=
  ⟨hq.1, ((norm_axes_le ha hb q.2).trans_eq (one_mul _)).trans_lt hq.2⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

theorem isFlowBox_scaleBox {φ : ℝ → M → M} {c : ℂ × ℂ → M} (hc : IsFlowBox φ c) {a b : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hb : 0 < b) (hb1 : b ≤ 1) : IsFlowBox φ (scaleBox c a b) := by
  set L : (ℂ × ℂ) ≃L[ℝ] ℂ × ℂ := (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr
    (LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z => (⟨a * z.re, b * z.im⟩ : ℂ)
        invFun := fun z => ⟨a⁻¹ * z.re, b⁻¹ * z.im⟩
        map_add' := fun _ _ => Complex.ext (mul_add _ _ _) (mul_add _ _ _)
        map_smul' := fun _ _ => Complex.ext (by simp [mul_left_comm]) (by simp [mul_left_comm])
        left_inv := fun _ => Complex.ext (inv_mul_cancel_left₀ ha.ne' _)
          (inv_mul_cancel_left₀ hb.ne' _)
        right_inv := fun _ => Complex.ext (mul_inv_cancel_left₀ ha.ne' _)
          (mul_inv_cancel_left₀ hb.ne' _) })
  refine isFlowBox_precomp hc L (fun p hp => axes_mem_boxDomain
    ((abs_of_pos ha).trans_le ha1) ((abs_of_pos hb).trans_le hb1) hp) fun t p => ?_
  refine Prod.ext rfl ?_
  show Real.exp t • (⟨a * p.2.re, b * p.2.im⟩ : ℂ) =
    ⟨a * (Real.exp t • p.2).re, b * (Real.exp t • p.2).im⟩
  refine Complex.ext ?_ ?_ <;> simp <;> ring

namespace TwistData

variable {M : Type*} (D : TwistData M)

/-- The point of the stretched square with the angle `s` and the normal coordinate `z` of the tube
of the end. -/
def endArg (s : ℝ) (z : ℂ) : ℂ × ℝ :=
  (⟨s / D.scale - D.shear * D.stretch * (z.im / 8), z.re / 8⟩, z.im / 8)

/-- The box of the tube of the end. -/
def endBox (c : ℂ × ℂ → M) : ℂ × ℂ → M :=
  scaleBox c (D.scale / 8) (D.scale * (D.normal * D.stretch) / 8)

end TwistData

variable [IsManifold (𝓡 4) ∞ M] {m : ℕ} {g : M → ℝ} {a b : ℝ}
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {c : Fin m → ℂ × ℂ → M} {l k : Fin m}
  {v v' : ℝ} {D : TwistData M}

namespace IsTwist

variable (T : IsTwist g a b X φ c l k v v' D)
include T

/-- The lower level is a cut of the field. -/
theorem cut_low : IsFlowCut X fun x => g x - a := T.zero ▸ T.family.isFlowCut 0

/-- The lower end of the band is a cut of the members. -/
theorem cut_member (p : Fin 4 → ℝ) : IsFlowCut (D.field p) fun x => g x - v :=
  isFlowCut_sub_const T.family.isMorse.1 (T.family.pseudo p) fun x hx e =>
    T.cut.ne_zero_of_field_eq_zero (T.pseudo.eq_zero x hx) (sub_eq_zero.2 e)

/-- A box is on one side of the band. -/
theorem box_sides (i : Fin m) :
    (∀ q ∈ boxDomain, g (c i q) < v) ∨ ∀ q ∈ boxDomain, v' < g (c i q) := by
  have hcase : ∀ q ∈ (boxDomain : Set (ℂ × ℂ)), g (c i q) < v ∨ v' < g (c i q) := fun q hq => by
    have h := T.boxes i q hq
    rw [mem_Icc, not_and_or, not_le, not_le] at h
    exact h
  have key : ∀ q ∈ (boxDomain : Set (ℂ × ℂ)), (g (c i q) < v ↔ g (c i 0) < v) := fun q hq => by
    have hmem : ∀ r ∈ Icc (0 : ℝ) 1, r • q ∈ (boxDomain : Set (ℂ × ℂ)) := fun r hr => by
      have h1 : ∀ z : ℂ, ‖z‖ < 2 → ‖r • z‖ < 2 := fun z hz => by
        rw [norm_smul, Real.norm_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt hz
      exact ⟨h1 _ hq.1, h1 _ hq.2⟩
    have hcont : ContinuousOn (fun r : ℝ => g (c i (r • q))) (Icc 0 1) := fun r hr =>
      ((T.family.isMorse.1.continuous.continuousAt.comp
        ((T.family.isFlowBox 0 i).isLocalDiffeomorphAt _ (hmem r hr)).contMDiffAt.continuousAt).comp
        (x := r) (f := fun r : ℝ => r • q) (by fun_prop)).continuousWithinAt
    by_contra h
    obtain ⟨r, hr, e⟩ : ∃ r ∈ Icc (0 : ℝ) 1, g (c i (r • q)) = v := by
      have h01 := isPreconnected_Icc.image _ hcont
      have h0 : g (c i 0) ∈ (fun r : ℝ => g (c i (r • q))) '' Icc 0 1 :=
        ⟨0, left_mem_Icc.2 zero_le_one, by simp⟩
      have h1 : g (c i q) ∈ (fun r : ℝ => g (c i (r • q))) '' Icc 0 1 :=
        ⟨1, right_mem_Icc.2 zero_le_one, by simp⟩
      rw [not_iff, not_lt] at h
      rcases le_or_gt v (g (c i q)) with hle | hlt
      · exact h01.ordConnected.out h0 h1 ⟨(h.1 hle).le, hle⟩
      · exact h01.ordConnected.out h1 h0 ⟨hlt.le, not_lt.1 fun h' => absurd (h.2 h') hlt.not_ge⟩
    rcases hcase _ (hmem r hr) with h' | h'
    · exact h'.ne e
    · exact (T.lt'.trans h').ne' e
  by_cases h0 : g (c i 0) < v
  · exact .inl fun q hq => (key q hq).2 h0
  · exact .inr fun q hq => (hcase q hq).resolve_left fun h => h0 ((key q hq).1 h)

/-- The box of the end is above the band. -/
theorem lt_endBox {q : ℂ × ℂ} (hq : q ∈ boxDomain) : v' < g (c k q) := by
  rcases T.box_sides k with h | h
  · linarith [h 0 (by simp [boxDomain]), T.lt', T.lt_centre]
  · exact h q hq

/-- From below the band the crossings of a member with the lower level are those of the field. -/
theorem crossPoint_of_le (p : Fin 4 → ℝ) {x : M} (hx : g x ≤ v) :
    (x ∈ IsFlowCut.crossed (D.flow p) (fun y => g y - a) ↔
      x ∈ IsFlowCut.crossed φ fun y => g y - a) ∧
    (x ∈ IsFlowCut.crossed φ (fun y => g y - a) →
      crossPoint (D.flow p) (fun y => g y - a) x = crossPoint φ (fun y => g y - a) x) := by
  have hh := T.family.isFlowCut p
  have hp := T.family.isFlow p
  have hlev : ∀ y, g y - a = 0 → g y ≤ v := fun y hy => (sub_eq_zero.1 hy).le.trans T.lt.le
  have key : x ∈ IsFlowCut.crossed φ (fun y => g y - a) →
      x ∈ IsFlowCut.crossed (D.flow p) (fun y => g y - a) ∧
      crossPoint (D.flow p) (fun y => g y - a) x = crossPoint φ (fun y => g y - a) x := by
    intro hc
    have hy := apply_crossPoint hc
    obtain ⟨t, ht⟩ : ∃ t, φ t x = crossPoint φ (fun y => g y - a) x := ⟨_, rfl⟩
    refine crossPoint_eq_of_flow_eq hh hp (t := t) ?_ hy
    rcases le_or_gt t 0 with h | h
    · rw [T.flow_below p t x hx h, ht]
    · have e := T.flow_below p (-t) _ (hlev _ hy) (by linarith : -t ≤ 0)
      rw [← ht, T.isFlow.neg_apply, ht] at e
      conv_lhs => rw [← e]
      exact hp.apply_neg _ _
  refine ⟨⟨fun hc => ?_, fun hc => (key hc).1⟩, fun hc => (key hc).2⟩
  have hy := apply_crossPoint hc
  obtain ⟨t, ht⟩ : ∃ t, D.flow p t x = crossPoint (D.flow p) (fun y => g y - a) x := ⟨_, rfl⟩
  refine (crossPoint_eq_of_flow_eq T.cut_low T.isFlow (t := t) ?_ hy).1
  rcases le_or_gt t 0 with h | h
  · rw [← T.flow_below p t x hx h, ht]
  · have e := T.flow_below p (-t) _ (hlev _ hy) (by linarith : -t ≤ 0)
    rw [← ht, hp.neg_apply] at e
    rw [← ht]
    conv_lhs => rw [e]
    exact T.isFlow.apply_neg _ _

/-- An orbit of a member through the band. -/
theorem crossPoint_band (p : Fin 4 → ℝ) {x y y₀ : M} {t : ℝ} (hy : g y = v) (hy₀ : g y₀ = v)
    (hstep : D.flow p (v' - v) y = φ (v' - v) y₀) (ht : φ t y₀ = x) (hx : v' < g x) :
    (x ∈ IsFlowCut.crossed (D.flow p) (fun z => g z - v) ∧
      crossPoint (D.flow p) (fun z => g z - v) x = y) ∧
    (x ∈ IsFlowCut.crossed (D.flow p) (fun z => g z - a) ↔
      y ∈ IsFlowCut.crossed φ fun z => g z - a) ∧
    (y ∈ IsFlowCut.crossed φ (fun z => g z - a) →
      crossPoint (D.flow p) (fun z => g z - a) x = crossPoint φ (fun z => g z - a) y) := by
  have hp := T.family.isFlow p
  have hm : Monotone fun s => g (φ s y₀) := monotone_height T.pseudo T.isFlow T.family.isMorse.1 y₀
  have hv' : g (φ (v' - v) y₀) = v' := by
    rw [height_eq_add T.pseudo T.isFlow T.family.isMorse.1 T.unit hy₀
      ⟨by linarith [T.lt'], le_rfl⟩]
    linarith
  have htime : v' - v ≤ t := le_of_not_gt fun h => by
    have h' := hm h.le
    simp only [ht, hv'] at h'
    linarith
  have hyx : D.flow p t y = x := by
    rw [show t = (t - (v' - v)) + (v' - v) by ring, hp.map_add,
      T.flow_above p _ _ (by rw [hstep, hv']) (by linarith), hstep, ← T.isFlow.map_add,
      sub_add_cancel,
      ht]
  have hxy : D.flow p (-t) x = y := by rw [← hyx, hp.neg_apply]
  refine ⟨crossPoint_eq_of_flow_eq (T.cut_member p) hp hxy (sub_eq_zero.2 hy), ?_, fun hc => ?_⟩
  · refine ⟨fun hc => (T.crossPoint_of_le p hy.le).1.1 ?_, fun hc => ?_⟩
    · rw [← hxy]
      exact ((T.family.isFlowCut p).crossTime_flow hp hc _).1
    · rw [← hyx]
      exact ((T.family.isFlowCut p).crossTime_flow hp ((T.crossPoint_of_le p hy.le).1.2 hc) _).1
  · rw [← (T.crossPoint_of_le p hy.le).2 hc, ← hyx]
    exact crossPoint_flow (T.family.isFlowCut p) hp ((T.crossPoint_of_le p hy.le).1.2 hc) t

/-- The stretched coordinates are injective. -/
theorem injective_coord : Injective D.coord := fun q q' e => by
  simp only [TwistData.coord, crossingChart, Prod.mk.injEq,
    mul_right_inj' T.scale_pos.ne', mul_right_inj' (Complex.ofReal_ne_zero.2 T.scale_pos.ne')] at e
  obtain ⟨e1, e2⟩ := e
  have h1 := congrArg Complex.re e2
  have h2 := congrArg Complex.im e2
  simp [T.normal_pos.ne', T.stretch_pos.ne'] at h1 h2
  refine Prod.ext (Complex.ext ?_ h1) h2
  rw [h2] at e1
  linarith

/-- The moved point of a point over the side of the end, through the band. -/
theorem move_spec (p : Fin 4 → ℝ) {q : ℂ × ℝ} (h1 : (D.coord q).1 ∈ Ioc (-Real.pi) Real.pi)
    (h2 : ‖(D.coord q).2‖ < D.side) :
    ((D.coord (D.move p q)).1 ∈ Ioc (-Real.pi) Real.pi ∧ ‖(D.coord (D.move p q)).2‖ < D.side) ∧
    g (D.point φ (fun x => g x - v) (c k) (D.move p q)) = v ∧
    D.flow p (v' - v) (D.point φ (fun x => g x - v) (c k) (D.move p q)) =
      φ (v' - v) (D.point φ (fun x => g x - v) (c k) q) := by
  have hlev : g (D.point φ (fun x => g x - v) (c k) q) = v :=
    sub_eq_zero.1 (apply_crossPoint (h := fun x => g x - v) (T.crossed _ h2))
  obtain ⟨K, -, hK, hfix, hout⟩ := T.exists_support
  have hrange : ∀ q' ∈ D.domain, (D.coord q').1 ∈ Ioc (-Real.pi) Real.pi := fun q' hq' =>
    ⟨by linarith [(abs_lt.1 hq'.1).1, Real.pi_gt_three],
      by linarith [(abs_lt.1 hq'.1).2, Real.pi_gt_three]⟩
  by_cases hq : q ∈ K
  · have hm := T.move_mem (p := p) (hK hq)
    exact ⟨⟨hrange _ hm, hm.2⟩, T.apply_point hm, T.transfer p q (hK hq)⟩
  · rw [hfix p q hq]
    refine ⟨⟨h1, h2⟩, hlev, hout p _ hlev ?_⟩
    rintro ⟨q', hq', e⟩
    exact hq (T.injective_coord (T.injOn ⟨h1, h2⟩ ⟨hrange q' (hK hq'), (hK hq').2⟩ e.symm) ▸ hq')

/-- **The side of the end**: a member crosses both levels as the field does from the moved
point. -/
theorem crossPoint_side (p : Fin 4 → ℝ) {q : ℂ × ℝ} (h1 : (D.coord q).1 ∈ Ioc (-Real.pi) Real.pi)
    (h2 : ‖(D.coord q).2‖ < D.side) :
    (c k ((Circle.exp (D.coord q).1 : ℂ), (D.coord q).2) ∈
        IsFlowCut.crossed (D.flow p) (fun z => g z - v) ∧
      crossPoint (D.flow p) (fun z => g z - v)
          (c k ((Circle.exp (D.coord q).1 : ℂ), (D.coord q).2)) =
        D.point φ (fun x => g x - v) (c k) (D.move p q)) ∧
    (c k ((Circle.exp (D.coord q).1 : ℂ), (D.coord q).2) ∈
        IsFlowCut.crossed (D.flow p) (fun z => g z - a) ↔
      D.point φ (fun x => g x - v) (c k) (D.move p q) ∈ IsFlowCut.crossed φ fun z => g z - a) ∧
    (D.point φ (fun x => g x - v) (c k) (D.move p q) ∈ IsFlowCut.crossed φ (fun z => g z - a) →
      crossPoint (D.flow p) (fun z => g z - a)
          (c k ((Circle.exp (D.coord q).1 : ℂ), (D.coord q).2)) =
        crossPoint φ (fun z => g z - a) (D.point φ (fun x => g x - v) (c k) (D.move p q))) := by
  obtain ⟨-, hy, hstep⟩ := T.move_spec p h1 h2
  obtain ⟨t, ht⟩ := T.exists_flow_point q
  exact T.crossPoint_band p hy
    (sub_eq_zero.1 (apply_crossPoint (h := fun x => g x - v) (T.crossed _ h2))) hstep ht
    (T.lt_endBox ⟨by simp, h2.trans_le (T.side_mem.2.trans one_le_two)⟩)

/-- The stretched coordinates of the tube of the end. -/
theorem coord_endArg (s : ℝ) (z : ℂ) :
    D.coord (D.endArg s z) =
      (s, ⟨D.scale / 8 * z.re, D.scale * (D.normal * D.stretch) / 8 * z.im⟩) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [TwistData.coord, TwistData.endArg, crossingChart]
  · field_simp [T.scale_pos.ne']
  · ring
  · ring

/-- The tube of the end is narrower than the side. -/
theorem end_lt_side {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖(⟨D.scale / 8 * z.re, D.scale * (D.normal * D.stretch) / 8 * z.im⟩ : ℂ)‖ < D.side := by
  have h1 := mul_pos T.scale_pos (mul_pos T.normal_pos T.stretch_pos)
  have h2 := T.scale_pos
  have h3 := T.scale_le
  have h := norm_axes_le (a := D.scale / 8) (b := D.scale * (D.normal * D.stretch) / 8)
    (δ := D.scale * (1 + D.normal * D.stretch)) (by rw [abs_of_pos (by linarith)]; linarith)
    (by rw [abs_of_pos (by linarith)]; linarith) z
  exact (h.trans (mul_le_of_le_one_right (by linarith) hz)).trans_lt h3

/-- The point of the chart to which an extreme member moves a point of the tube of the end, with
its form in the square. -/
theorem move_endArg {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : |s| < 3) {z : ℂ}
    (hz : ‖z‖ ≤ 1) :
    D.endArg s z ∈ D.domain ∧
      D.move ![1, 1, σ, 1] (D.endArg s z) =
        D.untwist 1 (twistShift ![1, 1, σ, 1] (D.straighten 1 (D.endArg s z))) ∧
      |(D.straighten 1 (D.endArg s z)).1.im| < 2 ∧ |(D.straighten 1 (D.endArg s z)).2| < 2 := by
  have hre := (Complex.abs_re_le_norm z).trans hz
  have him := (Complex.abs_im_le_norm z).trans hz
  obtain ⟨h1, h2⟩ := T.straighten_slab 1 (D.endArg s z)
    (show |z.re / 8| < 2 by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
    (show |z.im / 8| < 2 by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith)
  refine ⟨⟨by rw [T.coord_endArg]; exact hs, by rw [T.coord_endArg]; exact T.end_lt_side hz⟩,
    ?_, h1, h2⟩
  have hp : ∀ i, |(![1, 1, σ, 1] : Fin 4 → ℝ) i| ≤ 1 := fun i => by
    fin_cases i <;> simp [abs_of_nonneg hσ.1, hσ.2]
  simpa using T.move_eq _ hp (D.endArg s z) (by simpa using h1.le) (by simpa using h2.le)

/-- The tube of the end of an extreme member crosses the lower level. -/
theorem endArg_crossed {σ : ℝ} (hσ : σ = 0 ∨ σ = 1) {s : ℝ} (hs : s ∈ Ioc (-Real.pi) Real.pi)
    {z : ℂ} (hz : ‖z‖ ≤ 1) :
    D.point φ (fun x => g x - v) (c k) (D.move ![1, 1, σ, 1] (D.endArg s z)) ∈
      IsFlowCut.crossed φ fun x => g x - a := by
  have hco := T.coord_endArg s z
  by_cases hdom : D.endArg s z ∈ D.domain
  · obtain ⟨-, hmv, h1, h2⟩ := T.move_endArg (σ := σ)
      (by rcases hσ with rfl | rfl <;> simp) (s := s) (by simpa [hco] using hdom.1) hz
    rw [hmv]
    by_contra hnc
    set u := twistShift ![1, 1, σ, 1] (D.straighten 1 (D.endArg s z))
    have h0 := T.axis 1 u (.inr ⟨rfl, h2.le⟩) (hmv ▸ T.move_mem hdom) hnc
    have hx : (D.straighten 1 (D.endArg s z)).1.re = 0 := congrArg Complex.re h0
    have hy : (D.straighten 1 (D.endArg s z)).1.im +
        twistGraph ![1, 1, σ, 1] (D.straighten 1 (D.endArg s z)).1.re = 0 := congrArg Complex.im h0
    rw [hx, twistGraph_slide σ (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num)] at hy
    obtain ⟨h1, h1'⟩ := abs_lt.1 h1
    rcases hσ with rfl | rfl <;> linarith
  · obtain ⟨K, -, hK, hfix, -⟩ := T.exists_support
    rw [hfix _ _ fun h => hdom (hK h)]
    have h2 : ‖(D.coord (D.endArg s z)).2‖ < D.side := by rw [hco]; exact T.end_lt_side hz
    have hs3 : ¬|s| < 3 := fun h => hdom ⟨by rw [hco]; exact h, h2⟩
    rcases T.enter (D.coord (D.endArg s z)) (by rw [hco]; exact ⟨hs.1.le, hs.2⟩) h2 with h | ⟨h, -⟩
    · obtain ⟨t, ht⟩ := T.exists_flow_point (D.endArg s z)
      rw [← ht] at h
      rw [← T.isFlow.neg_apply t (D.point φ _ _ _)]
      exact (T.cut_low.crossTime_flow T.isFlow h _).1
    · exact absurd (by rw [hco] at h; exact h) hs3

/-- Every point of the side of the narrowed box of the end has the angle in one period. -/
theorem endBox_eq {q : ℂ × ℂ} (h1 : ‖q.1‖ = 1) :
    D.endBox (c k) q = c k ((Circle.exp (D.coord (D.endArg q.1.arg q.2)).1 : ℂ),
      (D.coord (D.endArg q.1.arg q.2)).2) := by
  rw [T.coord_endArg, circleExp_arg (norm_pos_iff.1 (h1 ▸ one_pos)), h1, Complex.ofReal_one,
    div_one]
  rfl

/-- The side of the narrowed box of the end, in an extreme member. -/
theorem crossPoint_endBox {σ : ℝ} (hσ : σ = 0 ∨ σ = 1) {q : ℂ × ℂ} (h1 : ‖q.1‖ = 1)
    (h2 : ‖q.2‖ ≤ 1) :
    D.endBox (c k) q ∈ IsFlowCut.crossed (D.flow ![1, 1, σ, 1]) (fun x => g x - a) ∧
    crossPoint (D.flow ![1, 1, σ, 1]) (fun x => g x - a) (D.endBox (c k) q) =
      crossPoint φ (fun x => g x - a)
        (D.point φ (fun x => g x - v) (c k) (D.move ![1, 1, σ, 1] (D.endArg q.1.arg q.2))) := by
  have hs : q.1.arg ∈ Ioc (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  obtain ⟨-, hiff, heq⟩ := T.crossPoint_side ![1, 1, σ, 1] (q := D.endArg q.1.arg q.2)
    (by rw [T.coord_endArg]; exact hs) (by rw [T.coord_endArg]; exact T.end_lt_side h2)
  rw [T.endBox_eq h1]
  have hc := T.endArg_crossed hσ hs h2
  exact ⟨hiff.2 hc, heq hc⟩

/-- No two points of the side of the narrowed box of the end lie on one orbit of a member. -/
theorem endBox_once (p : Fin 4 → ℝ) {q q' : ℂ × ℂ} (h1 : ‖q.1‖ = 1) (h2 : ‖q.2‖ ≤ 1)
    (h1' : ‖q'.1‖ = 1) (h2' : ‖q'.2‖ ≤ 1) {t : ℝ}
    (ht : D.flow p t (D.endBox (c k) q) = D.endBox (c k) q') : q = q' := by
  have hs : ∀ z : ℂ, z.arg ∈ Ioc (-Real.pi) Real.pi := fun z =>
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  have hr : ∀ z : ℂ × ℂ, ‖z.2‖ ≤ 1 → (D.coord (D.endArg z.1.arg z.2)).1 ∈ Ioc (-Real.pi) Real.pi ∧
      ‖(D.coord (D.endArg z.1.arg z.2)).2‖ < D.side := fun z hz => by
    rw [T.coord_endArg]; exact ⟨hs _, T.end_lt_side hz⟩
  obtain ⟨⟨hm, e⟩, -⟩ := T.crossPoint_side p (hr q h2).1 (hr q h2).2
  obtain ⟨⟨-, e'⟩, -⟩ := T.crossPoint_side p (hr q' h2').1 (hr q' h2').2
  rw [← T.endBox_eq h1] at hm e
  rw [← T.endBox_eq h1', ← ht, crossPoint_flow (T.cut_member p) (T.family.isFlow p) hm, e] at e'
  have e2 := T.injective_coord (T.injOn (T.move_spec p (hr q h2).1 (hr q h2).2).1
    (T.move_spec p (hr q' h2').1 (hr q' h2').2).1 e')
  have e3 := congrArg D.coord ((D.move p).injective e2)
  rw [T.coord_endArg, T.coord_endArg] at e3
  obtain ⟨e4, e5⟩ := Prod.mk.inj e3
  obtain ⟨e6, e7⟩ := Complex.mk.inj e5
  refine Prod.ext ?_ (Complex.ext (mul_left_cancel₀ ?_ e6) (mul_left_cancel₀ ?_ e7))
  · exact Complex.ext_norm_arg (h1.trans h1'.symm) e4
  · exact (div_pos T.scale_pos (by norm_num)).ne'
  · exact (div_pos (mul_pos T.scale_pos (mul_pos T.normal_pos T.stretch_pos)) (by norm_num)).ne'

end IsTwist

end HandleCalculus.Cerf

end
