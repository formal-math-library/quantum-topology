/-
Tubes about the ascending circles of boxes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldNodes.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.UpperLevel

/-!
# Tubes about ascending circles

The second axis of a box leaves the centre.  Where its unit circle crosses a cut it is the core of
a tube there: the tube of the box with exchanged coordinates for the reversed flow.  A point of
this tube off the core lies on the orbit of a point of the side of the box.

## Main definitions

* `HandleCalculus.Cerf.axisSide`, `axisTube φ h c`: the tube about the ascending circle;
* `HandleCalculus.Cerf.IsCrossedAxis φ h c`: the orbits of this part of the box cross the cut.

## Main results

* `HandleCalculus.Cerf.isFlowBox_swap`: reversing the flow;
* `HandleCalculus.Cerf.isTubeSystem_axisTube`, `box_axis_flow_side`;
* `HandleCalculus.Cerf.exists_flow_eq_axis`: the orbits out of the centre meet the unit circle.
-/

noncomputable section

open Set Filter Function Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}
  {c : ℂ × ℂ → M}

omit [IsManifold (𝓡 4) ∞ M] in
/-- A box with exchanged coordinates is a box of the reversed flow. -/
theorem isFlowBox_swap (hc : IsFlowBox φ c) :
    IsFlowBox (fun t => φ (-t)) fun q => c (q.2, q.1) := by
  let L : (ℂ × ℂ) ≃L[ℝ] (ℂ × ℂ) := ContinuousLinearEquiv.prodComm ℝ ℂ ℂ
  have hm : ∀ q ∈ boxDomain, L q ∈ (boxDomain : Set (ℂ × ℂ)) := fun q hq => ⟨hq.2, hq.1⟩
  refine ⟨fun q hq => (L.toDiffeomorph.isLocalDiffeomorph q).comp (K := 𝓡 4) (P := M) (g := c)
    (hg := hc.isLocalDiffeomorphAt _ (hm q hq)),
    hc.injOn.comp L.injective.injOn fun q hq => hm q hq, fun q hq t ht => ?_⟩
  have e : boxFlow (-t) (L q) = L (boxFlow t q) := by
    simp [L, boxFlow_apply]
  show φ (-t) (c (L q)) = c (L (boxFlow t q))
  rw [hc.flow_eq _ (hm q hq) _ (e ▸ hm _ ht), e]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- The reversed flow crosses the negative cut where the flow crosses the cut. -/
theorem crossed_reverse : IsFlowCut.crossed (fun t => φ (-t)) (fun x => -h x) =
    IsFlowCut.crossed φ h :=
  Set.ext fun x => ⟨fun ⟨t, ht⟩ => ⟨-t, neg_eq_zero.1 ht⟩,
    fun ⟨t, ht⟩ => ⟨-t, neg_eq_zero.2 (show h (φ (- -t) x) = 0 by simpa using ht)⟩⟩

/-- The two crossings are one point. -/
theorem crossPoint_reverse (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {x : M}
    (hx : x ∈ IsFlowCut.crossed φ h) :
    crossPoint (fun t => φ (-t)) (fun y => -h y) x = crossPoint φ h x :=
  (crossPoint_eq_of_flow_eq (isFlowCut_neg hh) hφ.reverse
    (t := IsFlowCut.crossTime φ h x) rfl (neg_eq_zero.2 (apply_crossPoint hx))).2

/-- The part of a box about the unit circle of the second axis, the disc filled by the plane. -/
def axisSide (p : ℝ × ℂ) : ℂ × ℂ := (squash p.2, (Circle.exp p.1 : ℂ))

/-- A point of this part lies over the unit circle. -/
theorem norm_axisSide_snd (p : ℝ × ℂ) : ‖(axisSide p).2‖ = 1 := Circle.norm_coe _

/-- The tube of a box about the ascending circle in a cut. -/
def axisTube (φ : ℝ → M → M) (h : M → ℝ) (c : ℂ × ℂ → M) (p : ℝ × ℂ) : M :=
  crossPoint φ h (c (axisSide p))

/-- The orbits about the second unit circle of a box cross the cut. -/
def IsCrossedAxis (φ : ℝ → M → M) (h : M → ℝ) (c : ℂ × ℂ → M) : Prop :=
  ∀ q : ℂ × ℂ, ‖q.2‖ = 1 → ‖q.1‖ < 1 → c q ∈ IsFlowCut.crossed φ h

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- The orbits from the part parametrised cross the cut. -/
theorem IsCrossedAxis.axisSide_mem (hc : IsCrossedAxis φ h c) (p : ℝ × ℂ) :
    c (axisSide p) ∈ IsFlowCut.crossed φ h :=
  hc _ (norm_axisSide_snd p) (norm_squash_lt_one p.2)

/-- Tubes about ascending circles of crossed boxes no two points of which lie on one orbit. -/
theorem isTubeSystem_axisTube (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {m : ℕ}
    {c : Fin m → ℂ × ℂ → M} (hc : ∀ i, IsFlowBox φ (c i)) (hs : ∀ i, IsCrossedAxis φ h (c i))
    (honce : ∀ i j, ∀ q q' : ℂ × ℂ, ‖q.2‖ = 1 → ‖q.1‖ < 1 → ‖q'.2‖ = 1 → ‖q'.1‖ < 1 →
      ∀ t, φ t (c i q) = c j q' → i = j ∧ q = q') :
    IsTubeSystem {x | h x = 0} fun i => axisTube φ h (c i) := by
  have hs' : ∀ i, IsCrossedSide (fun t => φ (-t)) (fun x => -h x) fun q => c i (q.2, q.1) :=
    fun i q h1 h2 => by rw [crossed_reverse]; exact hs i _ h1 h2
  have key := isTubeSystem_sideTube (isFlowCut_neg hh) hφ.reverse (fun i => isFlowBox_swap (hc i))
    hs' fun i j q q' h1 h2 h1' h2' t ht => by
      obtain ⟨hij, e⟩ := honce i j (q.2, q.1) (q'.2, q'.1) h1 h2 h1' h2' (-t) ht
      exact ⟨hij, Prod.ext (congrArg Prod.snd e :) (congrArg Prod.fst e :)⟩
  have e : (fun i => sideTube (fun t => φ (-t)) (fun x => -h x) fun q => c i (q.2, q.1)) =
      fun i => axisTube φ h (c i) :=
    funext fun i => funext fun p => crossPoint_reverse hh hφ ((hs i).axisSide_mem p)
  rw [e, show {x | -h x = 0} = {x | h x = 0} from Set.ext fun x => neg_eq_zero] at key
  exact key

omit [IsManifold (𝓡 4) ∞ M] in
/-- A point about the second unit circle off the axis lies on the orbit of a point of the side. -/
theorem box_axis_flow_side (hc : IsFlowBox φ c) {q : ℂ × ℂ} (h2 : ‖q.2‖ = 1) (h1 : ‖q.1‖ < 1)
    (h0 : q.1 ≠ 0) : φ (Real.log ‖q.1‖) (c q) = c (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2) := by
  have hn : 0 < ‖q.1‖ := norm_pos_iff.2 h0
  have e : boxFlow (Real.log ‖q.1‖) q = (‖q.1‖⁻¹ • q.1, ‖q.1‖ • q.2) := by
    rw [boxFlow_apply, Real.exp_neg, Real.exp_log hn]
  rw [hc.flow_eq q ⟨h1.trans one_lt_two, h2.trans_lt one_lt_two⟩ _ ?_, e]
  rw [e]
  refine ⟨?_, ?_⟩
  · simp only
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    norm_num
  · simp only
    rw [norm_smul, norm_norm, h2, mul_one]
    linarith

/-- An orbit out of the centre of a box, other than the centre, meets the second unit circle. -/
theorem exists_flow_eq_axis (hc : IsFlowBox φ c) (hφ : IsFlowOf φ X) {x : M}
    (hfix : ∀ t, φ t (c 0) = c 0) (hx : x ≠ c 0)
    (hlim : Tendsto (fun t => φ t x) atBot (𝓝 (c 0))) :
    ∃ (t : ℝ) (e : ℂ), ‖e‖ = 1 ∧ φ t x = c (0, e) := by
  obtain ⟨t, u, hu, ht⟩ := (isFlowBox_swap hc).exists_flow_eq_fst hφ.reverse (x := x)
    (by simpa [Prod.mk_zero_zero, comp_def] using hlim.comp tendsto_neg_atTop_atBot)
  rcases eq_or_ne u 0 with rfl | hne
  · refine absurd ?_ hx
    have e : φ (-t) x = c 0 := by simpa [Prod.mk_zero_zero] using ht
    rw [← hφ.apply_neg t x, e, hfix]
  have hn : 0 < ‖u‖ := norm_pos_iff.2 hne
  refine ⟨-Real.log ‖u‖ + -t, ‖u‖⁻¹ • u, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'], ?_⟩
  have e : boxFlow (-Real.log ‖u‖) ((0 : ℂ), u) = (0, ‖u‖⁻¹ • u) := by
    rw [boxFlow_apply, Real.exp_neg (Real.log ‖u‖), Real.exp_log hn, smul_zero]
  rw [hφ.map_add, show φ (-t) x = c (0, u) from ht,
    hc.flow_eq _ ⟨by simp, hu⟩ _ (by
      rw [e]
      refine ⟨by simp, ?_⟩
      simp only
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
      norm_num), e]

end HandleCalculus.Cerf

end
