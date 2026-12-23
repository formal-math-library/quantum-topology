/-
The short crossings in the diagram of a flow with boxes.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Proofs.BoxCoordinates
import Canon.Lemmas.FurtherProofs.TautFoliation.Comparison.Rims
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.CommonBox
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.BaseRegion
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.ShortCrossing
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.RimOrbits

/-!
# The short crossings in the diagram of a flow with boxes

In a diagram that reads the boxes of a changed flow the short crossings are the feet of the orbits
on the rims.

## Main definitions

* `RimField.RimSaddle`: the saddles of index one, box by box;
* `RimField.FlowBoxes.toRims`: the rims of the diagram.
-/

noncomputable section

open Set Filter Function Topology
open Canon Canon.MorseDynamics
open FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- The zeros on the rims where the turning functions grow. -/
abbrev RimSaddle {N : ℕ} (c : Fin N → ℂ → ℝ) : Type := Σ i, rimZeros (c i) 1

theorem side_ne_zero (b : Bool) : -side b ≠ 0 := by cases b <;> simp [side]

/-- There is a zero where a turning function grows. -/
theorem IsTurning.exists_mem_rimZeros {c : ℂ → ℝ} (hc : IsTurning c) : ∃ w, w ∈ rimZeros c 1 := by
  obtain ⟨w, hw, h0⟩ := hc.nonempty
  obtain ⟨σ, hσ, h⟩ := hc.linear w hw h0
  obtain ⟨θ, h1, hθ⟩ := ((h.filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  obtain ⟨u, w₁, w', hu, -⟩ := exists_isRimOrbit hc (v := w * Complex.exp (θ * Complex.I))
    (by rw [norm_mul, hw, Complex.norm_exp_ofReal_mul_I, one_mul])
    (by rw [h1]; exact mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) hθ)
  exact ⟨w₁, hu.source_mem⟩

section Short

variable {c : ℂ → ℝ} (hc : IsTurning c) (b : Bool) (w : rimZeros c 1)

/-- The orbit on the unit circle from a zero, anticlockwise (`false`) or clockwise (`true`). -/
def shortOrbit : ℝ → ℂ := (exists_isRimOrbit_of_source hc w.2 (side_ne_zero b)).choose

/-- The next zero on the unit circle, anticlockwise (`false`) or clockwise (`true`). -/
def nextZero : ℂ := (exists_isRimOrbit_of_source hc w.2 (side_ne_zero b)).choose_spec.choose

theorem isRimOrbit_shortOrbit : IsRimOrbit c (shortOrbit hc b w) w (nextZero hc b w) :=
  (exists_isRimOrbit_of_source hc w.2 (side_ne_zero b)).choose_spec.choose_spec.1

theorem side_mul_neg : side b * c (shortOrbit hc b w 0) < 0 := by
  have h := (exists_isRimOrbit_of_source hc w.2 (side_ne_zero b)).choose_spec.choose_spec.2
  rw [neg_mul] at h
  exact neg_pos.1 h

end Short

namespace FlowBoxes

variable {M : ClosedOrientedManifold 3} {N : ℕ} {B : FlowBoxes M.carrier N}

/-- The orbits on a rim. -/
theorem flow_rim {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField) (i : Fin N)
    {u : ℝ → ℂ} {w w' : ℂ} (hu : IsRimOrbit (B.turning i) u w w') (t : ℝ) :
    ψ t (B.point i (u 0, 0)) = B.point i (u t, 0) := by
  have hp : ∀ τ, toPlane (u τ, 0) = (1, 0) := fun τ => by
    simp [toPlane, Complex.normSq_eq_norm_sq, hu.norm_eq]
  have hl : level (1, 0) ≤ 1 + B.thickness := by simp [level, B.thickness_pos.le]
  have hγ : ∀ τ, HasDerivAt (fun τ => (u τ, (0 : ℝ)))
      (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (u τ, 0)) τ := fun τ => by
    refine ((hu.hasDerivAt τ).prodMk (hasDerivAt_const τ (0 : ℝ))).congr_deriv ?_
    simp only [spaceField, hp, cut_eq_one B.thickness_pos hl, lift_eq B.thickness_pos hl]
    simp [level]
  have hb : ∀ τ, (u τ, (0 : ℝ)) ∈ box B.thickness := fun τ => B.mem_box_rim (hu.norm_eq τ)
  rcases le_total 0 t with ht | ht
  · simpa using B.flow_point hψ i hγ ht fun σ _ => hb σ
  · have h1 := B.flow_point hψ i hγ ht fun σ _ => hb σ
    rw [zero_sub] at h1
    have h2 := hψ.neg_apply (-t) (B.point i (u t, 0))
    rwa [neg_neg, h1] at h2

/-- An orbit on a rim comes from a saddle of index one and goes to one of index two. -/
theorem tendsto_rim {ψ : ℝ → M.carrier → M.carrier} (hψ : IsFlowOf ψ B.newField) (i : Fin N)
    {u : ℝ → ℂ} {w w' : ℂ} (hu : IsRimOrbit (B.turning i) u w w') :
    Tendsto (fun t => ψ t (B.point i (u 0, 0))) atBot (𝓝 (B.point i (w, 0))) ∧
      Tendsto (fun t => ψ t (B.point i (u 0, 0))) atTop (𝓝 (B.point i (w', 0))) := by
  simp only [flow_rim hψ i hu]
  refine ⟨?_, ?_⟩
  · exact (B.continuousAt_point i (B.mem_box_rim hu.source_mem.1)).tendsto.comp
      (hu.tendsto_atBot.prodMk_nhds tendsto_const_nhds)
  · exact (B.continuousAt_point i (B.mem_box_rim hu.target_mem.1)).tendsto.comp
      (hu.tendsto_atTop.prodMk_nhds tendsto_const_nhds)

/-- A point of a rim determines the box and the point of the unit circle. -/
theorem eq_of_point_rim {i j : Fin N} {w w' : ℂ} (hw : ‖w‖ = 1) (hw' : ‖w'‖ = 1)
    (h : B.point i (w, 0) = B.point j (w', 0)) : i = j ∧ w = w' := by
  obtain rfl : i = j := eq_of_point_mem_unitBall (B := B) (i := j) (j := i) (B.mem_box_rim hw)
    ⟨(w', 0), by simp [level, toPlane, Complex.normSq_eq_norm_sq, hw'], h.symm⟩
  refine ⟨rfl, ?_⟩
  have h1 := congrArg (B.coord i) h
  rw [B.coord_point i (B.mem_box_rim hw), B.coord_point i (B.mem_box_rim hw')] at h1
  exact congrArg Prod.fst h1

variable (h : B.Settles) (h' : B.reverse.Settles)

/-- The saddles of index one of the changed flow are those on the rims. -/
def saddleEquiv : RimSaddle B.turning ≃ (toLinearZeroFlow h h').zeros 1 :=
  Equiv.ofBijective (fun l => ⟨B.point l.1 (l.2, 0),
    (B.finite_zerosOf 1).mem_toFinset.2 (mem_iUnion.2 ⟨l.1, l.2, l.2.2, rfl⟩)⟩) <| by
    refine ⟨fun l l' hl => ?_, fun ⟨x, hx⟩ => ?_⟩
    · obtain ⟨i, w⟩ := l
      obtain ⟨j, w'⟩ := l'
      obtain ⟨rfl, h1⟩ := eq_of_point_rim w.2.1 w'.2.1 (congrArg Subtype.val hl)
      rw [Subtype.ext h1]
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 ((B.finite_zerosOf 1).mem_toFinset.1 hx)
      exact ⟨⟨i, w, hw⟩, rfl⟩

/-- The saddle of index two next to a saddle of index one on its rim. -/
def nextSaddle (b : Bool) (l : RimSaddle B.turning) : (toLinearZeroFlow h h').zeros 2 :=
  ⟨B.point l.1 (nextZero (B.isTurning l.1) b l.2, 0), (B.finite_zerosOf 2).mem_toFinset.2
    (mem_iUnion.2 ⟨l.1, _, (isRimOrbit_shortOrbit (B.isTurning l.1) b l.2).target_mem, rfl⟩)⟩

theorem nextSaddle_injective (b : Bool) : Injective (nextSaddle h h' b) := fun l l' hl => by
  obtain ⟨i, w⟩ := l
  obtain ⟨j, w'⟩ := l'
  have hu := isRimOrbit_shortOrbit (B.isTurning i) b w
  have hv := isRimOrbit_shortOrbit (B.isTurning j) b w'
  obtain ⟨rfl, h1⟩ := eq_of_point_rim hu.target_mem.1 hv.target_mem.1 (congrArg Subtype.val hl)
  rw [← h1] at hv
  obtain ⟨s, hs⟩ := hu.exists_add' (B.isTurning i) hv (by
    have h2 := side_mul_neg (B.isTurning i) b w
    have h3 := side_mul_neg (B.isTurning i) b w'
    cases b <;> simp only [side, cond_true, cond_false] at h2 h3 <;> nlinarith)
  have h2 : (w : ℂ) = w' := tendsto_nhds_unique
    (hu.tendsto_atBot.comp (tendsto_atBot_add_const_right atBot s tendsto_id))
    (hv.tendsto_atBot.congr hs)
  rw [Subtype.ext h2]

/-- The foot of an orbit on a rim lies in the closure of the region under the middle disc. -/
theorem exists_foot_rim {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] {C : X × ℝ → M.carrier} (hC : IsFlowCollar E (toLinearZeroFlow h h') C)
    {i : Fin N} {u : ℝ → ℂ} {w w' : ℂ} (hu : IsRimOrbit (B.turning i) u w w') :
    ∃ z ∈ closure (B.middleFeet C i (Metric.ball 0 1)), ∃ t, C (z, t) = B.point i (u 0, 0) := by
  have ht := tendsto_rim (toLinearZeroFlow h h').isFlow i hu
  have hr : B.point i (u 0, 0) ∈ range C := hC.mem_range_of_tendsto
    ((B.finite_zerosOf 1).mem_toFinset.2 (mem_iUnion.2 ⟨i, w, hu.source_mem, rfl⟩)) le_rfl
    ((B.finite_zerosOf 2).mem_toFinset.2 (mem_iUnion.2 ⟨i, w', hu.target_mem, rfl⟩)) le_rfl
    ht.1 ht.2
  have : Nonempty X := ⟨hr.choose.1⟩
  refine ⟨(coords C (B.point i (u 0, 0))).1, ?_, _, IsFlowCollar.collar_coords hr⟩
  have h1 : Tendsto (fun r : ℝ => B.point i (r * u 0, 0)) (𝓝[<] 1) (𝓝 (B.point i (u 0, 0))) := by
    have h2 : Continuous fun r : ℝ => ((r * u 0 : ℂ), (0 : ℝ)) := by fun_prop
    have h3 := (B.continuousAt_point i (B.mem_box_rim (hu.norm_eq 0))).tendsto.comp
      (h2.tendsto' 1 _ (by simp))
    exact h3.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ((continuous_fst.tendsto _).comp
    ((hC.contMDiffAt_coords hr).continuousAt.tendsto.comp h1)) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  have h2 : ‖(r : ℂ) * u 0‖ < 1 := by
    rw [norm_mul, hu.norm_eq, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact hr.2
  exact ⟨_, _, mem_ball_zero_iff.2 h2, IsFlowCollar.collar_coords
    (hC.range_eq ▸ notMem_graphs_of_middle h h' i h2)⟩

/-- Between the graphs the model turns on the rims. -/
theorem turning_ne_zero {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace X]
    [ChartedSpace E X] {C : X × ℝ → M.carrier} (hC : IsFlowCollar E (toLinearZeroFlow h h') C)
    {i : Fin N} {v : ℂ} (hv : ‖v‖ = 1) (hr : B.point i (v, 0) ∈ range C) : B.turning i v ≠ 0 :=
  fun h0 => by
    obtain ⟨σ, hσ, h1⟩ := (B.isTurning i).linear v hv h0
    obtain ⟨h2, h3⟩ := hC.mem_range_iff.1 hr
    rcases hσ with rfl | rfl
    · have h4 := (B.finite_zerosOf 1).mem_toFinset.2 (mem_iUnion.2 ⟨i, v, ⟨hv, h1⟩, rfl⟩)
      exact h2 (.inr ⟨_, h4, LinearZeroFlow.tendsto_atTop_self h4⟩)
    · have h4 := (B.finite_zerosOf 2).mem_toFinset.2 (mem_iUnion.2 ⟨i, v, ⟨hv, h1⟩, rfl⟩)
      exact h3 (.inr ⟨_, h4, LinearZeroFlow.tendsto_atBot_self h4⟩)

namespace ReadsBoxes

variable {h h'} {H : LinearZeroFlow M} {D : PointedDiagram} {R : FlowReading H D}
  {C : D.Surface × ℝ → M.carrier} (hB : ReadsBoxes h h' R C)
include hB

/-- The orbits on the rims are common. -/
theorem flow_rim {i : Fin N} {u : ℝ → ℂ} {w w' : ℂ} (hu : IsRimOrbit (B.turning i) u w w') :
    B.point i (u 0, 0) ∈ range R.collar ∧
      ∀ t, H.flow t (B.point i (u 0, 0)) = B.point i (u t, 0) := by
  obtain ⟨z, hz, t, ht⟩ := exists_foot_rim h h' hB.isFlowCollar hu
  have h1 := (hB.eventually_eq i z hz).self_of_nhds
  refine ⟨⟨(z, t), (h1 t).trans ht⟩, fun s => ?_⟩
  have h2 := FlowBoxes.flow_rim (toLinearZeroFlow h h').isFlow i hu s
  rw [← ht, hB.isFlowCollar.flow_collar, ← h1] at h2
  rw [← h2, ← ht, ← h1, R.isFlowCollar.flow_collar]

/-- The lower circles are numbered by the saddles on the rims. -/
def low : RimSaddle B.turning ≃ Fin D.d :=
  (saddleEquiv h h').trans
    ((Equiv.subtypeEquivRight fun x => by rw [hB.zeros_eq]).trans R.lowIndex.symm)

/-- The upper circle through a short crossing. -/
def high (b : Bool) : RimSaddle B.turning ≃ Fin D.d :=
  Equiv.ofBijective (fun l => R.highIndex.symm
    ⟨nextSaddle h h' b l, by rw [hB.zeros_eq]; exact (nextSaddle h h' b l).2⟩) <| by
    have : Finite (RimSaddle B.turning) := .of_equiv _ hB.low.symm
    refine Injective.bijective_of_nat_card_le (fun l l' hl => ?_) (Nat.card_congr hB.low).ge
    have h1 := R.highIndex.symm.injective hl
    exact nextSaddle_injective h h' b (Subtype.ext (congrArg (fun x : H.zeros 2 => x.1) h1))

omit hB in
variable (R) in
/-- The short crossings. -/
def shortPoint (b : Bool) (l : RimSaddle B.turning) : D.Surface :=
  R.foot (B.point l.1 (shortOrbit (B.isTurning l.1) b l.2 0, 0))

theorem shortPoint_mem (b : Bool) (l : RimSaddle B.turning) :
    shortPoint R b l ∈ range (D.lower (hB.low l)) ∩ range (D.upper (hB.high b l)) := by
  have hu := isRimOrbit_shortOrbit (B.isTurning l.1) b l.2
  have ht := tendsto_rim (toLinearZeroFlow h h').isFlow l.1 hu
  obtain ⟨hr, hf⟩ := hB.flow_rim hu
  simp only [FlowBoxes.flow_rim (toLinearZeroFlow h h').isFlow l.1 hu] at ht
  refine ⟨(R.foot_mem_lower_iff hr _).2 ?_, (R.foot_mem_upper_iff hr _).2 ?_⟩
  · rw [low, Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    simp only [hf]
    exact ht.1
  · rw [high, Equiv.ofBijective_apply, Equiv.apply_symm_apply]
    simp only [hf]
    exact ht.2

theorem shortPoint_ne (l : RimSaddle B.turning) : shortPoint R false l ≠ shortPoint R true l :=
  fun hl => by
    have hu := isRimOrbit_shortOrbit (B.isTurning l.1) false l.2
    have hv := isRimOrbit_shortOrbit (B.isTurning l.1) true l.2
    obtain ⟨t, ht⟩ := (R.foot_eq_iff (hB.flow_rim hu).1 (hB.flow_rim hv).1).1 hl
    rw [(hB.flow_rim hu).2] at ht
    have h1 := (eq_of_point_rim (hu.norm_eq t) (hv.norm_eq 0) ht).2
    have h2 := hu.turning_mul_pos (B.isTurning l.1) 0 t
    rw [h1] at h2
    have h3 := side_mul_neg (B.isTurning l.1) false l.2
    have h4 := side_mul_neg (B.isTurning l.1) true l.2
    simp only [side, cond_true, cond_false] at h3 h4
    nlinarith

/-- A crossing on a rim is a short crossing. -/
theorem exists_shortPoint {i : Fin N} {v : ℂ} (hv : ‖v‖ = 1) {p : D.Surface} {t : ℝ}
    (hp : C (p, t) = B.point i (v, 0)) (hp' : R.collar (p, t) = C (p, t)) :
    ∃ (b : Bool) (l : RimSaddle B.turning), l.1 = i ∧ shortPoint R b l = p := by
  have h0 := turning_ne_zero h h' hB.isFlowCollar hv ⟨_, hp⟩
  obtain ⟨u, w, w', hu, rfl⟩ := exists_isRimOrbit (B.isTurning i) hv h0
  obtain ⟨b, hb⟩ : ∃ b, side b * B.turning i (u 0) < 0 := by
    rcases h0.lt_or_gt with h1 | h1
    · exact ⟨true, by simpa [side] using h1⟩
    · exact ⟨false, by simpa [side] using h1⟩
  refine ⟨b, ⟨i, w, hu.source_mem⟩, rfl, ?_⟩
  have hv' := isRimOrbit_shortOrbit (B.isTurning i) b ⟨w, hu.source_mem⟩
  obtain ⟨s, hs⟩ := hv'.exists_add (B.isTurning i) hu (by
    have h2 := side_mul_neg (B.isTurning i) b ⟨w, hu.source_mem⟩
    cases b <;> simp only [side, cond_true, cond_false] at h2 hb <;> nlinarith)
  have h2 : R.foot (B.point i (u 0, 0)) = p := by rw [← hp, ← hp', R.foot_collar]
  rw [← h2]
  exact (R.foot_eq_iff (hB.flow_rim hv').1 (hB.flow_rim hu).1).2
    ⟨s, by rw [(hB.flow_rim hv').2, hs, zero_add]⟩

/-- Coordinates at a short crossing. -/
theorem exists_chart (hl : B.HasLines) (hl' : B.reverse.HasLines)
    (ho : ∀ i, ∀ x ∈ (B.chart i).source, (Manifold.Orientation.ofOther M.orientation).PreservesAt
      (Manifold.Orientation.euclidean 3) (B.chart i) x) (b : Bool) (l : RimSaddle B.turning) :
    ∃ Ψ, IsStraightening 1 (shortPoint R b l) Ψ ∧
      (∀ z ∈ Ψ.source, z ∈ ⋃ i, range (D.lower i) ↔ (Ψ z).im = 0) ∧
      (∀ z ∈ Ψ.source, z ∈ ⋃ i, range (D.upper i) ↔ (Ψ z).re = 0) ∧
      ∀ z ∈ Ψ.source, z ∈ B.middleFeet C l.1 (Metric.ball 0 1) ↔
        (Ψ z).im < 0 ∧ 0 < side b * (Ψ z).re := by
  have hu := isRimOrbit_shortOrbit (B.isTurning l.1) b l.2
  have hs := side_mul_neg (B.isTurning l.1) b l.2
  obtain ⟨e, he, -, hmid⟩ := exists_isCrossingBox h h' hl hl' (ho l.1) hu (σ := -side b)
    (by linarith)
  obtain ⟨z, hz, t, ht⟩ := exists_foot_rim h h' hB.isFlowCollar hu
  obtain ⟨V, hV, hVo, hzV⟩ := eventually_nhds_iff.1 (hB.eventually_eq l.1 z hz)
  set O : Set M.carrier := C '' (V ×ˢ univ)
  have hO : IsOpen O :=
    hB.isFlowCollar.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap _ (hVo.prod isOpen_univ)
  have hflow : ∀ x ∈ O, ∀ s, H.flow s x = (toLinearZeroFlow h h').flow s x := by
    rintro _ ⟨⟨y, r⟩, hy, rfl⟩ s
    rw [hB.isFlowCollar.flow_collar, ← hV y hy.1, ← hV y hy.1, R.isFlowCollar.flow_collar]
  have he' := he.restr hB.zeros_eq hO ⟨(z, t), ⟨hzV, mem_univ t⟩, ht⟩ hflow
  have hzp : z = shortPoint R b l := by rw [shortPoint, ← ht, ← hV z hzV, R.foot_collar]
  rw [← ht, ← hV z hzV] at he'
  obtain ⟨r, Ψ, hr, hΨ, hΨV, hΨe⟩ := R.exists_isStraightening
    (hB.zeros_eq ▸ (B.finite_zerosOf 1).mem_toFinset.2
      (mem_iUnion.2 ⟨l.1, l.2, hu.source_mem, rfl⟩))
    (hB.zeros_eq ▸ (B.finite_zerosOf 2).mem_toFinset.2
      (mem_iUnion.2 ⟨l.1, _, hu.target_mem, rfl⟩)) he' (hVo.mem_nhds hzV)
  refine ⟨Ψ, hzp ▸ hΨ, fun y hy => (hΨe y hy).2.2.2.1, fun y hy => (hΨe y hy).2.2.2.2,
    fun y hy => ?_⟩
  obtain ⟨h1, h2, h3, -, -⟩ := hΨe y hy
  rw [hV y (hΨV hy)] at h1 h2 h3
  have h4 := hmid (C (y, t)) (e.restr_source' O hO ▸ h1).1
  rw [e.restr_apply] at h2 h3
  rw [h2, h3] at h4
  have h5 : y ∈ B.middleFeet C l.1 (Metric.ball 0 1) ↔ ∃ s, ∃ v : ℂ, ‖v‖ < 1 ∧
      (toLinearZeroFlow h h').flow s (C (y, t)) = B.point l.1 (v, 0) := by
    simp only [hB.isFlowCollar.flow_collar, middleFeet, mem_ball_zero_iff, mem_ofPred_eq]
    exact ⟨fun ⟨s, hs⟩ => ⟨s - t, by simpa using hs⟩, fun ⟨s, hs⟩ => ⟨s + t, hs⟩⟩
  rw [h5, h4, and_comm, neg_mul, neg_lt_zero, mul_left_comm, mul_pos_iff_of_pos_left hr]
  exact and_congr_left fun _ => smul_neg_iff_of_pos_left hr

/-- **The rims of the boxes** in a diagram that reads them, with the basepoints under the middle
discs. -/
def toRims (e : Fin D.k ≃ Fin N) (hw : ∀ m, D.w m ∈ B.middleFeet C (e m) (Metric.ball 0 1))
    (hl : B.HasLines) (hl' : B.reverse.HasLines)
    (ho : ∀ i, ∀ x ∈ (B.chart i).source, (Manifold.Orientation.ofOther M.orientation).PreservesAt
      (Manifold.Orientation.euclidean 3) (B.chart i) x) : Rims D (RimSaddle B.turning) where
  low := hB.low
  high := hB.high
  disc l := e.symm l.1
  surjective_disc m := by
    obtain ⟨w, hw⟩ := (B.isTurning (e m)).exists_mem_rimZeros
    exact ⟨⟨e m, w, hw⟩, e.symm_apply_apply m⟩
  disc_eq l l' hl := by
    have h1 := R.highIndex.symm.injective hl
    exact congrArg e.symm (eq_of_point_rim
      (isRimOrbit_shortOrbit (B.isTurning l.1) false l.2).target_mem.1
      (isRimOrbit_shortOrbit (B.isTurning l'.1) true l'.2).target_mem.1
      (congrArg (fun x : H.zeros 2 => x.1) h1)).1
  point := shortPoint R
  point_mem := hB.shortPoint_mem
  point_ne := hB.shortPoint_ne
  chart b l := (hB.exists_chart hl hl' ho b l).choose
  isStraightening b l := (hB.exists_chart hl hl' ho b l).choose_spec.1
  mem_lower_iff b l := (hB.exists_chart hl hl' ho b l).choose_spec.2.1
  mem_upper_iff b l := (hB.exists_chart hl hl' ho b l).choose_spec.2.2.1
  mem_baseRegion_iff b l z hz := by
    rw [hB.baseRegion_eq (hw (e.symm l.1)), e.apply_symm_apply]
    exact (hB.exists_chart hl hl' ho b l).choose_spec.2.2.2 z hz
  nonempty_homeomorph m := hB.nonempty_homeomorph (hw m)
  exists_eq_point m p hp hlu := by
    obtain ⟨v, hv, h1, h2⟩ := hB.exists_rim_of_mem_closure (hw m) hp hlu 0
    obtain ⟨b, l, hl, h3⟩ := hB.exists_shortPoint hv h1 h2
    exact ⟨b, l, by rw [hl, e.symm_apply_apply], h3⟩

end ReadsBoxes

end FlowBoxes

end FurtherProofs.TautFoliation.RimField

end
