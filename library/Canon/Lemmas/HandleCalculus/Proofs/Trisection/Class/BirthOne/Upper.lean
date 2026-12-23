/-
An upper cut which is large above the level in the chart of a birth.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.BirthNodes.Guard
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Faces.Belt
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.CutSlide

/-!
# Upper cuts near a chart off a guard

A point off a guard which is not below the cut does not run to a zero of index two, so on a compact
set off the guard some upper cut is as large as wanted from slightly below the cut on.

## Main results

* `HandleCalculus.Trisect.not_tendsto_two_of_notMem_guard`: such orbits avoid index two.
* `HandleCalculus.Trisect.exists_upper_large`: the upper cut.
-/

noncomputable section

open Set Filter Metric Function Canon Canon.FlowHandle HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {X : M → EuclideanSpace ℝ (Fin 4)}
  {φ : ℝ → M → M} {N : Node M} {c : Fin N.count → ℂ × ℂ → M} {T r : ℝ}

omit [CompactSpace M] in
/-- A point off the guard and not below the cut does not run to a zero of index two. -/
theorem not_tendsto_two_of_notMem_guard (hN : IsFieldNode X φ N) (hg : IsGuard X φ N c T r)
    {x : M} (hx : x ∉ guardSet φ c T r) (h0 : 0 ≤ N.cut x) {p : M} (hp : IsLinearZero X p 2) :
    ¬Tendsto (fun t => φ t x) atTop (𝓝 p) := fun hlim => by
  obtain ⟨i, rfl⟩ := (hg.center p).1 hp
  have hr := hg.radius_pos.le
  have hne : x ≠ c i 0 := fun e => hx (e ▸ mem_iUnion.2 ⟨i, .inl ⟨0,
    ⟨mem_closedBall_self zero_le_one, mem_closedBall_self hr⟩, rfl⟩⟩)
  obtain ⟨t, u, hu, e⟩ := exists_flow_core hN.contMDiff_field hN.isFlow (hg.isFlowBox i)
    hp.field_eq_zero hne hlim
  have hx' : φ (-t) (c i (u, 0)) = x := by rw [← e, hN.isFlow.neg_apply]
  rcases le_or_gt (-t) T with h | h
  · rcases lt_or_ge (-t) (-T) with h' | h'
    · have h1 := hg.below i u 0 hu (by simpa using hr)
      have h2 := hN.isFlowCut.pos_of_lt hN.isFlow (x := c i (u, 0)) (by rwa [hx']) h'
      exact h1.not_gt h2
    · exact hx (mem_iUnion.2 ⟨i, .inr ⟨(-t, u, 0), ⟨⟨h', h⟩, mem_sphere_zero_iff_norm.2 hu,
        mem_closedBall_self hr⟩, hx'⟩⟩)
  · have ht : 0 ≤ -t := hg.time_pos.le.trans h.le
    have hv : ‖Real.exp (-(-t)) • u‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, hu, mul_one]
      exact Real.exp_le_one_iff.2 (by linarith)
    have hflow := (hg.isFlowBox i).flow_eq (u, 0) ⟨by rw [hu]; norm_num, by simp⟩ (-t)
      ⟨by simpa [boxFlow_apply] using hv.trans_lt one_lt_two, by simp [boxFlow_apply]⟩
    refine hx (mem_iUnion.2 ⟨i, .inl ⟨(Real.exp (-(-t)) • u, 0),
      ⟨mem_closedBall_zero_iff.2 hv, mem_closedBall_self hr⟩, ?_⟩⟩)
    rw [← hx', hflow]
    simp [boxFlow_apply]

omit [CompactSpace M] in
/-- On a compact set off the guard some upper cut is as large as wanted from slightly below the cut
on, and positive where a given one is not negative. -/
theorem exists_upper_large (hN : IsFieldNode X φ N) (hflow : IsConvergentFlow X φ)
    (hg : IsGuard X φ N c T r) {v : M → ℝ} (hv : IsFlowCut X v)
    (hvneg : ∀ p i, IsLinearZero X p i → (v p < 0 ↔ i ≤ 2)) {K : Set M} (hK : IsCompact K)
    (hKg : ∀ x ∈ K, x ∉ guardSet φ c T r) (L : ℝ) :
    ∃ w, IsFlowCut X w ∧ (∀ p i, IsLinearZero X p i → (w p < 0 ↔ i ≤ 2)) ∧
      (∀ y, 0 < v y → 0 < w y) ∧ ∃ η₀, 0 < η₀ ∧ ∀ x ∈ K, -η₀ ≤ N.cut x → L ≤ w x := by
  have hc := hN.isFlowCut.contMDiff.continuous
  set A : Set M := K ∩ {x | 0 ≤ N.cut x}
  obtain ⟨S, hS⟩ := hflow.exists_forall_pos hv (hK.inter_right (isClosed_le continuous_const hc))
    (A := A) fun y hy b hb hlim => by
      obtain ⟨i, hi⟩ := hN.isLinearZero b hb
      refine (hv.ne_zero_of_field_eq_zero hb).lt_or_gt.resolve_left fun hneg => ?_
      have hi2 := (hvneg b i hi).1 hneg
      have hb0 := hflow.pos_of_tendsto hN.isFlowCut hy.2 hb hlim
      have hi1 : ¬i ≤ 1 := fun h => hb0.not_gt ((hN.neg_iff b i hi).2 h)
      obtain rfl : i = 2 := by omega
      exact not_tendsto_two_of_notMem_guard hN hg (hKg y hy.1) hy.2 hi hlim
  set s := max S 0
  set u : M → ℝ := fun y => v (φ s y)
  have hu : IsFlowCut X u := hv.comp_flow hflow.isFlow s
  have hmax : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ x ∈ K, -η ≤ N.cut x → 0 < u x :=
    eventually_nhdsWithin_of_eventually_nhds <| hK.eventually_forall_of_forall_eventually
      fun x hx => by
        rcases le_or_gt 0 (N.cut x) with h | h
        · filter_upwards [((hu.contMDiff.continuous.comp continuous_snd).tendsto
            ((0 : ℝ), x)).eventually (eventually_gt_nhds (hS s (le_max_left _ _) x ⟨hx, h⟩))]
            with z hz
          exact fun _ => hz
        · filter_upwards [((continuous_fst.add (hc.comp continuous_snd)).tendsto
            ((0 : ℝ), x)).eventually (eventually_lt_nhds (show (0 : ℝ) + N.cut x < 0 by linarith))]
            with z hz
          exact fun h' => absurd hz (by simp only [Pi.add_apply, comp_apply]; linarith)
  obtain ⟨η₀, hη₀, (hη : 0 < η₀)⟩ := (hmax.and self_mem_nhdsWithin).exists
  obtain ⟨m, hm, hmin⟩ := (hK.inter_right (isClosed_le continuous_const hc)).exists_forall_le'
    (s := K ∩ {x | -η₀ ≤ N.cut x}) hu.contMDiff.continuous.continuousOn (a := 0)
    fun x hx => hη₀ x hx.1 hx.2
  set C := (|L| + 1) / m
  have hC : 0 < C := by positivity
  have hsmul : ∀ y, C * u y < 0 ↔ u y < 0 := fun y => smul_neg_iff_of_pos_left hC
  refine ⟨fun y => C * u y, ⟨contMDiff_const.mul hu.contMDiff, fun x hx => ?_⟩, fun p i hp => ?_,
    fun y hy => mul_pos hC ?_, η₀, hη, fun x hx hx' => ?_⟩
  · have hx' : u x = 0 := (mul_eq_zero.1 hx).resolve_left hC.ne'
    rw [show differential (𝓡 4) 𝓘(ℝ, ℝ) (fun y => C * u y) x = C • differential (𝓡 4) 𝓘(ℝ, ℝ) u x
      from (((hu.contMDiff x).mdifferentiableAt (by simp)).hasMFDerivAt.const_smul C).mfderiv]
    exact mul_pos hC (hu.pos x hx')
  · rw [hsmul, show u p = v p by
      simp only [u]
      rw [hflow.isFlow.eq_self_of_field_eq_zero hflow.contMDiff_field hp.field_eq_zero]]
    exact hvneg p i hp
  · rcases (le_max_right S 0).eq_or_lt with e | e
    · show 0 < v (φ (max S 0) y)
      rwa [← e, hflow.isFlow.map_zero]
    · exact hv.pos_of_lt hflow.isFlow (s := 0) (by rw [hflow.isFlow.map_zero]; exact hy.le) e
  · calc L ≤ C * m := by
          rw [show C * m = |L| + 1 from div_mul_cancel₀ _ hm.ne']
          linarith [le_abs_self L]
      _ ≤ C * u x := mul_le_mul_of_nonneg_left (hmin x ⟨hx, hx'⟩) hC.le

end HandleCalculus.Trisect

end
