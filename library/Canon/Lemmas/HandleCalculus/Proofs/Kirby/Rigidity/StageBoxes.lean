/-
The orbits of boxes above a cut.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing

/-!
# Orbits of boxes over a cut

Boxes above a cut whose sides cross it are carried along the flow to open sets whose points name
their box and coordinates.  The points of the second axis are above the cut and are not crossed;
all the others are crossed, at the crossings of the sides.

## Main definitions

* `HandleCalculus.AreBoxesAbove X φ h c`: the boxes.
* `HandleCalculus.sidePoint q`: the side point on the orbit of `q` and the time from it to `q`.

## Main results

* `HandleCalculus.AreBoxesAbove.eq_of_boxExtend_eq`.
* `HandleCalculus.AreBoxesAbove.crossed_iff`, `HandleCalculus.AreBoxesAbove.crossTime_boxExtend`.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {m : ℕ} {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}
  {c : Fin m → ℂ × ℂ → M}

/-- Boxes whose sides cross the cut, no two points of which lie on one orbit, with different
centres. -/
structure AreBoxesAbove (X : M → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → M → M) (h : M → ℝ)
    (c : Fin m → ℂ × ℂ → M) : Prop where
  /-- The flow is that of the field. -/
  isFlow : IsFlowOf φ X
  /-- The field is smooth. -/
  contMDiff_field : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 4) M)
  /-- The cut is crossed upwards. -/
  isFlowCut : IsFlowCut X h
  /-- They are boxes. -/
  isFlowBox : ∀ i, IsFlowBox φ (c i)
  /-- The sides are crossed. -/
  isCrossedSide : ∀ i, IsCrossedSide φ h (c i)
  /-- The sides lie on different orbits. -/
  once : ∀ i j, ∀ q q' : ℂ × ℂ, ‖q.1‖ = 1 → ‖q.2‖ < 1 → ‖q'.1‖ = 1 → ‖q'.2‖ < 1 →
    ∀ t, φ t (c i q) = c j q' → i = j ∧ q = q'
  /-- The centres differ. -/
  center_injective : Injective fun i => c i 0

/-- The point of the side on the orbit of a box coordinate off the second axis, and the time from
it. -/
def sidePoint (q : ℂ × ℂ) : (ℂ × ℂ) × ℝ :=
  ((‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2), -Real.log ‖q.1‖)

/-- The side point of a box coordinate is a point of the side, which flows to it in its time. -/
theorem sidePoint_spec {q : ℂ × ℂ} (hq : q ∈ boxOrbits) (h1 : q.1 ≠ 0) :
    ‖(sidePoint q).1.1‖ = 1 ∧ ‖(sidePoint q).1.2‖ < 1 ∧
      boxFlow (sidePoint q).2 (sidePoint q).1 = q := by
  have hn : (0 : ℝ) < ‖q.1‖ := norm_pos_iff.2 h1
  refine ⟨?_, ?_, ?_⟩
  · simp [sidePoint, hn.ne']
  · rw [sidePoint, norm_smul, Real.norm_of_nonneg hn.le]
    exact hq
  · simp only [sidePoint, boxFlow_apply, neg_neg, Real.exp_log hn, Real.exp_neg, smul_smul,
      mul_inv_cancel₀ hn.ne', inv_mul_cancel₀ hn.ne', one_smul]

namespace AreBoxesAbove

variable (H : AreBoxesAbove X φ h c)
include H

/-- A box coordinate off the second axis is its side point carried by the flow. -/
theorem boxExtend_eq_flow_side {i : Fin m} {q : ℂ × ℂ} (hq : q ∈ boxOrbits) (h1 : q.1 ≠ 0) :
    boxExtend φ (c i) q = φ (sidePoint q).2 (c i (sidePoint q).1) := by
  obtain ⟨e1, e2, e3⟩ := sidePoint_spec hq h1
  have hm : (sidePoint q).1 ∈ boxOrbits := by
    show ‖_‖ * ‖_‖ < 1
    rw [e1, one_mul]
    exact e2
  have hd : (sidePoint q).1 ∈ boxDomain :=
    ⟨by rw [e1]; exact one_lt_two, e2.trans one_lt_two⟩
  conv_lhs => rw [← e3]
  rw [← (H.isFlowBox i).flow_boxExtend H.isFlow hm, (H.isFlowBox i).boxExtend_of_mem H.isFlow hm hd]

/-- Off the second axis the points are crossed, at the crossing of the side and the time from it
later. -/
theorem crossTime_boxExtend {i : Fin m} {q : ℂ × ℂ} (hq : q ∈ boxOrbits) (h1 : q.1 ≠ 0) :
    boxExtend φ (c i) q ∈ IsFlowCut.crossed φ h ∧
      IsFlowCut.crossTime φ h (boxExtend φ (c i) q) =
        IsFlowCut.crossTime φ h (c i (sidePoint q).1) + (sidePoint q).2 ∧
      crossPoint φ h (boxExtend φ (c i) q) = crossPoint φ h (c i (sidePoint q).1) := by
  obtain ⟨e1, e2, -⟩ := sidePoint_spec hq h1
  rw [H.boxExtend_eq_flow_side hq h1]
  have hx := H.isCrossedSide i _ e1 e2
  exact ⟨(H.isFlowCut.crossTime_flow H.isFlow hx _).1, (H.isFlowCut.crossTime_flow H.isFlow hx _).2,
    crossPoint_flow H.isFlowCut H.isFlow hx _⟩

omit H in
/-- Back along the second axis an orbit of a box comes to the centre. -/
theorem tendsto_boxExtend_axis (H : AreBoxesAbove X φ h c) (i : Fin m) (v : ℂ) :
    Tendsto (fun t => φ t (boxExtend φ (c i) ((0 : ℂ), v))) atBot (𝓝 (c i 0)) := by
  have hv : (((0 : ℂ), v) : ℂ × ℂ) ∈ boxOrbits := by simp [boxOrbits]
  have h0 : (0 : ℂ × ℂ) ∈ boxOrbits := by simp [boxOrbits]
  have hlim : Tendsto (fun t : ℝ => boxFlow t (((0 : ℂ), v) : ℂ × ℂ)) atBot (𝓝 0) := by
    simp only [boxFlow_apply, smul_zero]
    have := Real.tendsto_exp_atBot.smul_const v
    rw [zero_smul] at this
    exact tendsto_const_nhds.prodMk_nhds this
  have hc : ContinuousAt (boxExtend φ (c i)) 0 :=
    ((H.isFlowBox i).isLocalDiffeomorphAt_boxExtend H.isFlow h0).contMDiffAt.continuousAt
  rw [← (H.isFlowBox i).boxExtend_of_mem H.isFlow h0 (by simp [boxDomain])]
  exact (hc.tendsto.comp hlim).congr fun t => ((H.isFlowBox i).flow_boxExtend H.isFlow hv t).symm

/-- The centres are above the cut. -/
theorem center_pos (i : Fin m) : 0 < h (c i 0) := by
  have hu : (((1 : ℂ), (0 : ℂ)) : ℂ × ℂ).1 ≠ 0 := one_ne_zero
  obtain ⟨t, ht⟩ := H.isCrossedSide i ((1 : ℂ), (0 : ℂ)) (by simp) (by simp)
  have hlim := box_tendsto_center (H.isFlowBox i) (x := (1 : ℂ)) (by simp)
  have hge : 0 ≤ h (c i 0) := ge_of_tendsto
    ((H.isFlowCut.contMDiff.continuous.tendsto _).comp hlim)
    ((eventually_gt_atTop t).mono fun s hs => (H.isFlowCut.pos_of_lt H.isFlow ht.ge hs).le)
  refine hge.lt_of_ne fun e => ?_
  -- the centre is fixed, so it is not on the level
  have hfix : φ 1 (c i 0) = c i 0 := by
    have := (H.isFlowBox i).flow_eq 0 (by simp [boxDomain]) 1 (by simp [boxDomain])
    rwa [map_zero] at this
  have := H.isFlowCut.pos_of_lt H.isFlow (x := c i 0) (s := 0) (t := 1)
    (by rw [H.isFlow.map_zero]; exact e.le) one_pos
  rw [hfix, ← e] at this
  exact lt_irrefl _ this

/-- The points of the second axes are above the cut and are not crossed. -/
theorem axis_pos_notMem (i : Fin m) (v : ℂ) :
    0 < h (boxExtend φ (c i) ((0 : ℂ), v)) ∧
      boxExtend φ (c i) ((0 : ℂ), v) ∉ IsFlowCut.crossed φ h := by
  set x := boxExtend φ (c i) ((0 : ℂ), v)
  have hev : ∀ᶠ t in atBot, 0 < h (φ t x) :=
    (((H.isFlowCut.contMDiff.continuous.tendsto _).comp (H.tendsto_boxExtend_axis i v)).eventually
      (eventually_gt_nhds (H.center_pos i)))
  obtain ⟨T, hT⟩ := eventually_atBot.1 hev
  refine ⟨?_, fun ⟨t, ht⟩ => ?_⟩
  · have hs : min T 0 - 1 < 0 := by linarith [min_le_right T 0]
    have := H.isFlowCut.pos_of_lt H.isFlow
      (hT (min T 0 - 1) (by linarith [min_le_left T 0])).le hs
    rwa [H.isFlow.map_zero] at this
  · have := H.isFlowCut.pos_of_lt H.isFlow (hT (min T t - 1) (by linarith [min_le_left T t])).le
      (show min T t - 1 < t by linarith [min_le_right T t])
    exact this.ne' ht

/-- The points of a box are crossed exactly off the second axis. -/
theorem crossed_iff {i : Fin m} {q : ℂ × ℂ} (hq : q ∈ boxOrbits) :
    boxExtend φ (c i) q ∈ IsFlowCut.crossed φ h ↔ q.1 ≠ 0 := by
  refine ⟨fun hx h1 => ?_, fun h1 => (H.crossTime_boxExtend hq h1).1⟩
  obtain ⟨a, v⟩ := q
  obtain rfl : a = 0 := h1
  exact (H.axis_pos_notMem i v).2 hx

/-- A point names its box and its coordinates. -/
theorem eq_of_boxExtend_eq [T2Space M] {i j : Fin m} {q q' : ℂ × ℂ} (hq : q ∈ boxOrbits)
    (hq' : q' ∈ boxOrbits) (e : boxExtend φ (c i) q = boxExtend φ (c j) q') : i = j ∧ q = q' := by
  have hiff : q.1 ≠ 0 ↔ q'.1 ≠ 0 := by rw [← H.crossed_iff hq, e, H.crossed_iff hq']
  by_cases h1 : q.1 = 0
  · have h1' : q'.1 = 0 := not_not.1 fun hn => hiff.2 hn h1
    obtain ⟨a, v⟩ := q
    obtain ⟨a', v'⟩ := q'
    obtain rfl : a = 0 := h1
    obtain rfl : a' = 0 := h1'
    obtain rfl : i = j := H.center_injective
      (tendsto_nhds_unique (H.tendsto_boxExtend_axis i v) (e ▸ H.tendsto_boxExtend_axis j v'))
    refine ⟨rfl, ?_⟩
    -- carry both into the box
    have hlim : ∀ w : ℂ, ∀ᶠ t : ℝ in atBot, boxFlow t (((0 : ℂ), w) : ℂ × ℂ) ∈ boxDomain :=
      fun w => by
        have h2 : Tendsto (fun t : ℝ => ‖Real.exp t • w‖) atBot (𝓝 0) := by
          simpa using (Real.tendsto_exp_atBot.smul_const w).norm
        filter_upwards [h2.eventually (eventually_lt_nhds two_pos)] with t ht
        exact ⟨by simp [boxFlow_apply], by simpa [boxFlow_apply] using ht⟩
    obtain ⟨t, ht, ht'⟩ := ((hlim v).and (hlim v')).exists
    have e' := congrArg (φ t) e
    rw [(H.isFlowBox i).flow_boxExtend H.isFlow hq, (H.isFlowBox i).flow_boxExtend H.isFlow hq',
      (H.isFlowBox i).boxExtend_of_mem H.isFlow (boxFlow_mem_boxOrbits hq t) ht,
      (H.isFlowBox i).boxExtend_of_mem H.isFlow (boxFlow_mem_boxOrbits hq' t) ht'] at e'
    exact (boxFlow t).injective ((H.isFlowBox i).injOn ht ht' e')
  · have h1' := hiff.1 h1
    obtain ⟨a1, a2, a3⟩ := sidePoint_spec hq h1
    obtain ⟨b1, b2, b3⟩ := sidePoint_spec hq' h1'
    rw [H.boxExtend_eq_flow_side hq h1, H.boxExtend_eq_flow_side hq' h1'] at e
    have e' : φ (-(sidePoint q').2 + (sidePoint q).2) (c i (sidePoint q).1) =
        c j (sidePoint q').1 := by
      rw [H.isFlow.map_add, e, H.isFlow.neg_apply]
    obtain ⟨rfl, e2⟩ := H.once i j _ _ a1 a2 b1 b2 _ e'
    refine ⟨rfl, ?_⟩
    have ht : (sidePoint q).2 = (sidePoint q').2 := by
      have t1 := (H.isFlowCut.crossTime_flow H.isFlow (H.isCrossedSide i _ a1 a2)
        (-(sidePoint q').2 + (sidePoint q).2)).2
      rw [e', e2] at t1
      linarith
    rw [← a3, ← b3, e2, ht]

end AreBoxesAbove

end HandleCalculus

end
