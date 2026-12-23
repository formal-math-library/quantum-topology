/-
The part of the boundary of a slab ball over the component of the nodes is connected.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Exchange.Band

/-!
# The core of a slab ball

A compact set over a connected set is connected if its fibres are. Hence the zeros of the slab
function over the boxes and the component of the nodes of the plane function, in the inner
heights, form one connected set; it holds all the boundary there over the larger boxes.

## Main definitions and results

* `HandleCalculus.Gamma4.isPreconnected_of_fibres`
* `HandleCalculus.Gamma4.SaddlePair.core`, `isPreconnected_core`, `mem_core_of_mem_box`
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Gamma4

/-- A compact set with preconnected fibres over a preconnected set is preconnected. -/
theorem isPreconnected_of_fibres {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T2Space β] {f : α → β} (hf : Continuous f) {s : Set α}
    (hs : IsCompact s) (himg : IsPreconnected (f '' s))
    (hfib : ∀ y ∈ f '' s, IsPreconnected (s ∩ f ⁻¹' {y})) : IsPreconnected s := by
  rw [isPreconnected_closed_iff]
  intro t t' ht ht' hcov ⟨a, has, hat⟩ ⟨b, hbs, hbt'⟩
  have hc : ∀ {u : Set α}, IsClosed u → IsClosed (f '' (s ∩ u)) := fun hu =>
    ((hs.inter_right hu).image hf).isClosed
  obtain ⟨y, ⟨z, hzs, hzy⟩, ⟨p, ⟨hps, hpt⟩, hpy⟩, ⟨q, ⟨hqs, hqt⟩, hqy⟩⟩ :=
    isPreconnected_closed_iff.1 himg _ _ (hc ht) (hc ht')
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact (hcov hx).imp (fun h => ⟨x, ⟨hx, h⟩, rfl⟩) fun h => ⟨x, ⟨hx, h⟩, rfl⟩)
      ⟨f a, ⟨a, has, rfl⟩, a, ⟨has, hat⟩, rfl⟩ ⟨f b, ⟨b, hbs, rfl⟩, b, ⟨hbs, hbt'⟩, rfl⟩
  obtain ⟨x, ⟨hxs, -⟩, hx⟩ := isPreconnected_closed_iff.1 (hfib y ⟨z, hzs, hzy⟩) t t' ht ht'
    (fun x hx => hcov hx.1) ⟨p, ⟨hps, hpy⟩, hpt⟩ ⟨q, ⟨hqs, hqy⟩, hqt⟩
  exact ⟨x, hxs, hx⟩

namespace SaddlePair

variable (X : SaddlePair)

/-- The component of the nodes among the zeros of the plane function. -/
def nodeComponent : Set ℂ :=
  connectedComponentIn {v | X.planeFun v = 0} (X.chart 0 0)

/-- The plane under the core: the component of the nodes and the boxes. -/
def coreBase : Set ℂ :=
  X.nodeComponent ∪ ⋃ i, X.chart i '' closedBall 0 2

/-- The zeros of the slab function in the inner heights over that. -/
def core : Set (ℂ × ℝ) :=
  {p | |X.relHeight p| ≤ 5 / 2 ∧ X.slabFun (3 / 2) (-(3 / 2)) p = 0 ∧ p.1 ∈ X.coreBase}

/-- The zeros of the plane function form a compact set. -/
theorem isCompact_planeZeros : IsCompact {v | X.planeFun v = 0} := by
  obtain ⟨R, hR⟩ := X.exists_outside
  refine (isCompact_closedBall (0 : ℂ) |R|).of_isClosed_subset
    (isClosed_eq X.contDiff_planeFun.continuous continuous_const) fun v (hv : _ = 0) => ?_
  rw [mem_closedBall_zero_iff]
  by_contra hlt
  have := hR v ((le_abs_self R).trans (le_of_lt (not_le.1 hlt)))
  simp [hv] at this

/-- The centre of the first box is a node. -/
theorem planeFun_centre (i : Fin 2) : X.planeFun (X.chart i 0) = 0 := by
  simp [X.planeFun_chart i 0 (by simp), saddleForm]

/-- The component of the nodes is closed. -/
theorem isClosed_nodeComponent : IsClosed X.nodeComponent := by
  have hcl : IsClosed {v | X.planeFun v = 0} := isClosed_eq X.contDiff_planeFun.continuous
      continuous_const
  refine closure_subset_iff_isClosed.1 (isPreconnected_connectedComponentIn.closure
    |>.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn (X.planeFun_centre 0))) ?_)
  exact hcl.closure_subset_iff.2 (connectedComponentIn_subset _ _)

/-- The base of the core is compact. -/
theorem isCompact_coreBase : IsCompact X.coreBase :=
  (X.isCompact_planeZeros.of_isClosed_subset X.isClosed_nodeComponent
    (connectedComponentIn_subset _ _)).union
    (isCompact_iUnion fun i => (isCompact_closedBall _ _).image (X.chart i).continuous)

/-- Zeros of the plane function over a box are in the component of the nodes, when that holds
both centres. -/
theorem mem_nodeComponent_of_box (hconn : X.chart 1 0 ∈ X.nodeComponent) {i : Fin 2} {w : ℂ}
    (hw : ‖w‖ ≤ 2) (h : saddleForm w = 0) : X.chart i w ∈ X.nodeComponent := by
  have hi : X.chart i 0 ∈ X.nodeComponent := by
    match i with
    | 0 => exact mem_connectedComponentIn (X.planeFun_centre 0)
    | 1 => exact hconn
  rw [nodeComponent, connectedComponentIn_eq hi]
  refine (((convex_segment (0 : ℂ) w).isPreconnected).image _
    (X.chart i).continuous.continuousOn).subset_connectedComponentIn
    ⟨0, left_mem_segment ℝ 0 w, rfl⟩ ?_ ⟨w, right_mem_segment ℝ 0 w, rfl⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [segment_eq_image ℝ (0 : ℂ) w] at hu
  obtain ⟨θ, hθ, rfl⟩ := hu
  have hn : ‖(1 - θ) • (0 : ℂ) + θ • w‖ ≤ 2 := by
    rw [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hθ.1]
    nlinarith [norm_nonneg w, hθ.2]
  rw [mem_ofPred_eq, X.planeFun_chart i _ hn]
  simp [saddleForm] at h ⊢
  right
  linear_combination θ ^ 2 * h

/-- The slab function over a box. -/
theorem slabFun_chart (r r' : ℝ) (i : Fin 2) {w : ℂ} (hw : ‖w‖ ≤ 2) (z : ℝ) :
    X.slabFun r r' (X.chart i w, z) = X.side * (X.factor i * (saddleForm w +
      ![saddleWeight (X.relHeight (X.chart i w, z) - r),
        -saddleWeight (X.relHeight (X.chart i w, z) - r')] i * saddleBump w)) := by
  rw [slabFun, ← X.sectionFun_chart ![saddleWeight (X.relHeight (X.chart i w, z) - r),
    -saddleWeight (X.relHeight (X.chart i w, z) - r')] i hw]
  rfl

/-- Where the saddle is small against the bump some inner height is a zero of the slab function,
and conversely. -/
theorem exists_zero_chart_iff {i : Fin 2} {w : ℂ} (hw : ‖w‖ ≤ 2) :
    (∃ z, |X.relHeight (X.chart i w, z)| ≤ 5 / 2 ∧
      X.slabFun (3 / 2) (-(3 / 2)) (X.chart i w, z) = 0) ↔
      |saddleForm w| ≤ saddleBump w / 100 := by
  have hb := saddleBump_mem_Icc w
  constructor
  · rintro ⟨z, -, h⟩
    rw [X.slabFun_chart _ _ i hw] at h
    have h := ((mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left X.side_ne_zero)).resolve_left
      (X.factor_pos i).ne')
    set c := ![saddleWeight (X.relHeight (X.chart i w, z) - 3 / 2),
      -saddleWeight (X.relHeight (X.chart i w, z) - -(3 / 2))] i with hc
    have hc' : |c| ≤ 1 / 100 := by
      fin_cases i <;> simp only [hc] <;>
        simpa using abs_le.2 (saddleWeight_mem_Icc _)
    rw [show saddleForm w = -(c * saddleBump w) by linarith, abs_neg, abs_mul, abs_of_nonneg hb.1]
    nlinarith [hb.1, abs_nonneg c]
  · intro h
    set q := if saddleBump w = 0 then 0 else -saddleForm w / saddleBump w
    have hq : |q| ≤ 1 / 100 ∧ saddleForm w + q * saddleBump w = 0 := by
      by_cases h0 : saddleBump w = 0
      · simp only [q, if_pos h0, abs_zero, zero_mul, add_zero]
        rw [h0, zero_div, abs_nonpos_iff] at h
        exact ⟨by norm_num, h⟩
      · simp only [q, if_neg h0]
        have hpos : 0 < saddleBump w := lt_of_le_of_ne hb.1 (Ne.symm h0)
        refine ⟨?_, by field_simp; ring⟩
        rw [abs_div, abs_neg, abs_of_pos hpos, div_le_iff₀ hpos]
        linarith
    have hW : ∀ r, ∀ y ∈ Icc (-(1 / 100) : ℝ) (1 / 100), ∃ t ∈ Icc (r - 1 / 2) (r + 1 / 2),
        saddleWeight (t - r) = y := fun r y hy => by
      have := intermediate_value_Icc (f := fun t => saddleWeight (t - r))
        (by linarith : r - 1 / 2 ≤ r + 1 / 2)
        (contDiff_saddleWeight.continuous.comp (continuous_id.sub continuous_const)).continuousOn
      simp only [sub_sub_cancel_left, add_sub_cancel_left] at this
      rw [saddleWeight_of_le (by norm_num), saddleWeight_of_ge le_rfl] at this
      exact this hy
    have key : ∀ t : ℝ, |t| ≤ 5 / 2 → ![saddleWeight (t - 3 / 2), -saddleWeight (t - -(3 / 2))] i =
        q →
        ∃ z, |X.relHeight (X.chart i w, z)| ≤ 5 / 2 ∧
          X.slabFun (3 / 2) (-(3 / 2)) (X.chart i w, z) = 0 := fun t ht he => by
      have e : X.relHeight (X.chart i w, X.level + X.unit * t) = t := by
        simp [relHeight, X.unit_ne_zero]
      refine ⟨X.level + X.unit * t, e.symm ▸ ht, ?_⟩
      rw [X.slabFun_chart _ _ i hw, e, he, hq.2, mul_zero, mul_zero]
    match i with
    | 0 =>
      obtain ⟨t, ht, e⟩ := hW (3 / 2) q (abs_le.1 hq.1)
      exact key t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by simpa using e)
    | 1 =>
      obtain ⟨t, ht, e⟩ := hW (-(3 / 2)) (-q) ⟨by linarith [(abs_le.1 hq.1).2],
        by linarith [(abs_le.1 hq.1).1]⟩
      exact key t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        (by simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith)

/-- The inner boundary over the boxes is in the core. -/
theorem mem_core_of_mem_box {i : Fin 2} {p : ℂ × ℝ} (h : |X.relHeight p| ≤ 5 / 2)
    (h0 : X.slabFun (3 / 2) (-(3 / 2)) p = 0) (hp : p.1 ∈ X.chart i '' closedBall 0 2) :
    p ∈ X.core :=
  ⟨h, h0, .inr (mem_iUnion.2 ⟨i, hp⟩)⟩

/-- The shadow of the core. -/
theorem image_core :
    Prod.fst '' X.core = X.nodeComponent ∪
      ⋃ i, X.chart i '' {w | ‖w‖ ≤ 2 ∧ |saddleForm w| ≤ saddleBump w / 100} := by
  ext v
  constructor
  · rintro ⟨⟨v, z⟩, ⟨hz, h0, hb⟩, rfl⟩
    rcases hb with hb | hb
    · exact .inl hb
    · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 hb
      rw [mem_closedBall_zero_iff] at hw
      exact .inr (mem_iUnion.2 ⟨i, w, ⟨hw, (X.exists_zero_chart_iff hw).1 ⟨z, hz, h0⟩⟩, rfl⟩)
  · rintro (hv | hv)
    · by_cases hb : ∃ i, v ∈ X.chart i '' closedBall 0 1
      · obtain ⟨i, w, hw, rfl⟩ := hb
        rw [mem_closedBall_zero_iff] at hw
        have h0 : saddleForm w = 0 := by
          have h1 : X.chart i w ∈ {v | X.planeFun v = 0} := connectedComponentIn_subset _ _ hv
          rw [mem_ofPred_eq, X.planeFun_chart i w (by linarith)] at h1
          exact (mul_eq_zero.1 h1).resolve_left (X.factor_pos i).ne'
        obtain ⟨z, hz, hz0⟩ := (X.exists_zero_chart_iff (i := i) (by linarith : ‖w‖ ≤ 2)).2
          (by rw [h0, abs_zero]; linarith [(saddleBump_mem_Icc w).1])
        exact ⟨_, ⟨hz, hz0, .inl hv⟩, rfl⟩
      · push Not at hb
        refine ⟨(v, X.level), ⟨by simp [relHeight]; norm_num, ?_, .inl hv⟩, rfl⟩
        have h1 : v ∈ {v | X.planeFun v = 0} := connectedComponentIn_subset _ _ hv
        rw [mem_ofPred_eq] at h1
        simp [slabFun, X.sectionFun_of_notMem (hb 0) (hb 1), h1]
    · obtain ⟨i, w, ⟨hw, hwb⟩, rfl⟩ := mem_iUnion.1 hv
      obtain ⟨z, hz, hz0⟩ := (X.exists_zero_chart_iff hw).2 hwb
      exact ⟨_, X.mem_core_of_mem_box hz hz0 ⟨w, mem_closedBall_zero_iff.2 hw, rfl⟩, rfl⟩

/-- **The core is connected.** -/
theorem isPreconnected_core (hconn : X.chart 1 0 ∈ X.nodeComponent) : IsPreconnected X.core := by
  have hcore : IsCompact X.core := by
    refine (X.isCompact_coreBase.prod (isCompact_Icc (a := X.level - 5 / 2 * |X.unit|)
      (b := X.level + 5 / 2 * |X.unit|))).of_isClosed_subset ?_ ?_
    · exact (isClosed_le X.contDiff_relHeight.continuous.abs continuous_const).inter
        ((isClosed_eq (X.contDiff_slabFun _ _).continuous continuous_const).inter
          (X.isCompact_coreBase.isClosed.preimage continuous_fst))
    · rintro ⟨v, z⟩ ⟨hz, -, hv⟩
      have : |z - X.level| ≤ 5 / 2 * |X.unit| := by
        rwa [relHeight, abs_div, div_le_iff₀ (abs_pos.2 X.unit_ne_zero)] at hz
      exact ⟨hv, by linarith [(abs_le.1 this).1], by linarith [(abs_le.1 this).2]⟩
  refine isPreconnected_of_fibres continuous_fst hcore ?_ ?_
  · rw [X.image_core, union_iUnion]
    refine isPreconnected_iUnion ⟨X.chart 0 0, mem_iInter.2 fun i =>
      .inl (mem_connectedComponentIn (X.planeFun_centre 0))⟩ fun i => ?_
    refine IsPreconnected.union (X.chart i 0) (X.mem_nodeComponent_of_box hconn (by simp)
      (by simp [saddleForm])) ?_ isPreconnected_connectedComponentIn ?_
    · exact ⟨0, ⟨by simp, by simp [saddleForm, saddleBump_eq_one]⟩, rfl⟩
    · refine IsPreconnected.image ?_ _ (X.chart i).continuous.continuousOn
      have hz : (0 : ℂ) ∈ {w : ℂ | ‖w‖ ≤ 2 ∧ |saddleForm w| ≤ saddleBump w / 100} :=
        ⟨by simp, by simp [saddleForm, saddleBump_eq_one]⟩
      refine (StarConvex.isPathConnected (a := (0 : ℂ)) ?_ hz).isConnected.isPreconnected
      intro w ⟨hw, hwb⟩ a b ha hb hab
      rw [smul_zero, zero_add]
      have hn : ‖b • w‖ ≤ ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg hb]
        nlinarith [norm_nonneg w]
      refine ⟨hn.trans hw, ?_⟩
      have h1 : saddleForm (b • w) = b ^ 2 * saddleForm w := by simp [saddleForm]; ring
      have h2 : saddleBump w ≤ saddleBump (b • w) := Real.smoothTransition.monotone (by
        nlinarith [norm_nonneg (b • w), norm_nonneg w])
      rw [h1, abs_mul, abs_of_nonneg (sq_nonneg b)]
      calc b ^ 2 * |saddleForm w| ≤ 1 * |saddleForm w| := by
            gcongr; nlinarith
        _ ≤ _ := by linarith
  · rintro v ⟨q, hq, rfl⟩
    have hfib : X.core ∩ Prod.fst ⁻¹' {q.1} =
        (fun z => (q.1, z)) '' {z | (q.1, z) ∈ X.core} := by
      ext ⟨v, z⟩
      constructor
      · rintro ⟨h, rfl : v = q.1⟩
        exact ⟨z, h, rfl⟩
      · rintro ⟨z', h, e⟩
        cases e
        exact ⟨h, rfl⟩
    rw [hfib]
    refine IsPreconnected.image ?_ _ (Continuous.continuousOn (by fun_prop))
    refine Set.OrdConnected.isPreconnected ⟨fun a ha b hb c hc => ?_⟩
    obtain ⟨ha1, ha0, -⟩ := ha
    obtain ⟨hb1, hb0, hbase⟩ := hb
    have hmono : Monotone (fun z : ℝ => X.relHeight (q.1, z)) ∨
        Antitone (fun z : ℝ => X.relHeight (q.1, z)) := by
      rcases lt_or_gt_of_ne X.unit_ne_zero with h | h
      · exact .inr fun s t hst => div_le_div_of_nonpos_of_le h.le (by linarith)
      · exact .inl fun s t hst => div_le_div_of_nonneg_right (by linarith) h.le
    refine ⟨?_, ?_, hbase⟩
    · rcases hmono with h | h
      · exact abs_le.2 ⟨(abs_le.1 ha1).1.trans (h hc.1), (h hc.2).trans (abs_le.1 hb1).2⟩
      · exact abs_le.2 ⟨(abs_le.1 hb1).1.trans (h hc.2), (h hc.1).trans (abs_le.1 ha1).2⟩
    · -- in the heights the slab function is monotone over each point
      set P := X.planeFun q.1
      set u := X.factor 0 * saddleBump ((X.chart 0).symm q.1)
      set u' := X.factor 1 * saddleBump ((X.chart 1).symm q.1)
      have hu : 0 ≤ u := mul_nonneg (X.factor_pos 0).le (saddleBump_mem_Icc _).1
      have hu' : 0 ≤ u' := mul_nonneg (X.factor_pos 1).le (saddleBump_mem_Icc _).1
      have huu : u = 0 ∨ u' = 0 := by
        by_contra hne
        simp only [u, u', not_or, mul_eq_zero, (X.factor_pos _).ne', false_or] at hne
        have h0 : ∀ {j}, saddleBump ((X.chart j).symm q.1) ≠ 0 → ‖(X.chart j).symm q.1‖ ≤ 1 :=
          fun h => le_of_lt (not_le.1 fun h' => h (saddleBump_eq_zero h'))
        exact X.chart_notMem (i := 0) (j := 1) (by decide) ((h0 hne.1).trans one_le_two)
          ⟨(X.chart 1).symm q.1, mem_closedBall_zero_iff.2 (h0 hne.2),
            by rw [Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]⟩
      set G : ℝ → ℝ := fun z => P + saddleWeight (X.relHeight (q.1, z) - 3 / 2) * u +
        -saddleWeight (X.relHeight (q.1, z) - -(3 / 2)) * u'
      have hG : ∀ z, X.slabFun (3 / 2) (-(3 / 2)) (q.1, z) = X.side * G z := fun z => rfl
      have hGm : Monotone G ∨ Antitone G := by
        rcases huu with h | h <;> rcases hmono with hm | hm
        · exact .inr fun s t hst => by
            simp only [G, h, mul_zero, add_zero]
            nlinarith [monotone_saddleWeight (sub_le_sub_right (hm hst) (-(3 / 2)))]
        · exact .inl fun s t hst => by
            simp only [G, h, mul_zero, add_zero]
            nlinarith [monotone_saddleWeight (sub_le_sub_right (hm hst) (-(3 / 2)))]
        · exact .inl fun s t hst => by
            simp only [G, h, mul_zero, add_zero]
            nlinarith [monotone_saddleWeight (sub_le_sub_right (hm hst) (3 / 2))]
        · exact .inr fun s t hst => by
            simp only [G, h, mul_zero, add_zero]
            nlinarith [monotone_saddleWeight (sub_le_sub_right (hm hst) (3 / 2))]
      have ga : G a = 0 := (mul_eq_zero.1 ((hG a).symm.trans ha0)).resolve_left X.side_ne_zero
      have gb : G b = 0 := (mul_eq_zero.1 ((hG b).symm.trans hb0)).resolve_left X.side_ne_zero
      show X.slabFun (3 / 2) (-(3 / 2)) (q.1, c) = 0
      rw [hG]
      rcases hGm with h | h <;>
        rw [show G c = 0 by linarith [h hc.1, h hc.2], mul_zero]

end SaddlePair

end HandleCalculus.Gamma4

end
