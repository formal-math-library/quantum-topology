/-
Several tangles which agree near the boundary are pushed away from it by one rule.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.EndClock
import Canon.Lemmas.Links2.Proofs.StatedTangle.TimedPush
import Canon.Lemmas.Skein.Wall.GermOfTangle

/-!
# One push for several tangles

Let several tangles of bands run along each other outside a compact set in the interior.  Near the
ends of their arcs they are pushed away from the boundary by one rule: a transversal moves by a map
of the surface which depends on its middle point alone.  So the pushed tangles still agree outside
the compact set.

## Main results

* `Published2.Links.StatedTangle.exists_commonPush`.
-/

noncomputable section

open Set Filter Function Manifold Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

omit [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] in
/-- The clamped arcs have the velocities of the arcs on the core line. -/
theorem bandVel_clampArc {m : ℕ} (a : Fin m → ℝ × ℝ → F × ℝ) (j : Fin m) (t : ℝ) :
    bandVel (clampArc a j) (t, 0) = bandVel (a j) (t, 0) := by
  have hc : Continuous fun q : ℝ × ℝ => |q.2| := by fun_prop
  have he : clampArc a j =ᶠ[𝓝 (t, 0)] a j := by
    filter_upwards [hc.continuousAt.eventually
      (gt_mem_nhds (by simp : |((t, 0) : ℝ × ℝ).2| < 1 / 2))] with q hq
    exact clampArc_of_abs_le a j q.1 hq.le
  exact congrArg (fun L : ℝ × ℝ →L[ℝ] Vec3 => L (1, 0))
    (he.filter_mono nhdsWithin_le_nhds |>.mfderivWithin_eq he.self_of_nhds)

/-- **One push for several tangles.**  The arcs of tangles which run along one of them outside a
compact set `K` in the interior are moved to arcs which enter the surface transversally.  The rule
`P` moves a transversal with the middle point `z` by the map `P z`; it rests on `K`, on a closed set
`C` and at the ends, and moves no point into these sets.  At the ends in `C` the arcs have to enter
transversally from the beginning. -/
theorem exists_commonPush {ι : Type*} [Finite ι] (k₀ : ι) {n m : ι → ℕ}
    {c : ∀ k, Fin (n k) → ℝ × ℝ → F × ℝ} {a : ∀ k, Fin (m k) → ℝ × ℝ → F × ℝ}
    (h : ∀ k, IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) (c k) (a k)) {K C : Set (F × ℝ)}
    (hK : IsCompact K) (hKb : ∀ p ∈ K, p.1 ∉ (𝓡∂ 2).boundary F) (hC : IsClosed C)
    (hCa : ∀ k j b, a k j (endTime b, 0) ∈ C → (bandVel (a k j) (endTime b, 0)).1 0 ≠ 0)
    (hrun : ∀ k x, ∀ s ∈ coreDom (n := n k) (m := m k) x, core (c k) (a k) x s ∉ K →
      (core (c k) (a k) x s).1 ∉ (𝓡∂ 2).boundary F →
        RunsAlongAt (c k) (a k) (c k₀) (a k₀) x s) :
    ∃ (P : F × ℝ → F × ℝ → F × ℝ) (A : ∀ k, ℝ → Fin (m k) → ℝ × ℝ → F × ℝ),
      (∀ z ∈ K ∪ C, P z = id) ∧ (∀ z ∉ K ∪ C, P z z ∉ K ∪ C) ∧
      (∀ k j b, P (a k j (endTime b, 0)) = id) ∧
      ∀ k, A k 0 = clampArc (a k) ∧
        IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun _ => c k) (A k) ∧
        EntersAcross (A k 1) ∧
        ∀ x, ∀ s ∈ coreDom (n := n k) (m := m k) x, ∀ t, |t| ≤ 1 / 2 →
          Sum.elim (c k) (A k 1) x (s, t) =
            P (core (c k) (a k) x s) (Sum.elim (c k) (a k) x (s, t)) := by
  obtain ⟨V, Ψ, -, hKV, hΨ⟩ := exists_isInwardPush_of_isCompact (n := 2)
    (C := ⋃ k, ⋃ j, ⋃ b, {(a k j (endTime b, 0)).1}) (isCompact_iUnion fun k =>
      isCompact_iUnion fun j => isCompact_iUnion fun b => isCompact_singleton)
  choose v₀ hv₀ hclock using fun k => eventually_endClock_eq (h k₀).1 (h k).1 hK hKb hC (hrun k)
  have hnot := eventually_push_notMem (C := C) (h k₀).1 hΨ.contMDiff.continuous hΨ.zero
    (hK.isClosed.union hC) fun j b hj => hKb _ (hj.1.resolve_right hj.2)
      (TangleStack.mem_boundary_prod_real_iff.1 (((h k₀).1.2.2.2.2.1 j (endTime b, 0)
        ⟨endTime_mem_Icc b, by norm_num, zero_le_one⟩).2 (by cases b <;> simp [endTime])))
  have hsmall : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ 1 / 2 ∧ ∀ k j b, δ < v₀ k j b :=
    nhdsWithin_le_nhds ((eventually_le_nhds (by norm_num)).and (eventually_all.2 fun k =>
      eventually_all.2 fun j => eventually_all.2 fun b => eventually_lt_nhds (hv₀ k j b)))
  obtain ⟨δ, hδc, hδn, ⟨hδ2, hδv⟩, hδ⟩ := ((eventually_all.2 hclock).and
    (hnot.and (hsmall.and self_mem_nhdsWithin))).exists
  replace hδ : 0 < δ := hδ
  -- the speeds of the clock, which stands still near the ends in `C`
  let v : ∀ k, Fin (m k) → Bool → ℝ := fun k j b => endSpeed C (a k j (endTime b, 0)) * v₀ k j b
  have hv : ∀ k j b, v k j b = 0 ∧ a k j (endTime b, 0) ∈ C ∨ δ < v k j b := fun k j b => by
    by_cases hjC : a k j (endTime b, 0) ∈ C
    · exact .inl ⟨by simp only [v, endSpeed_of_mem hjC, zero_mul], hjC⟩
    · exact .inr (by simpa only [v, endSpeed_of_notMem hjC, one_mul] using hδv k j b)
  have hv0 : ∀ k j b, 0 ≤ v k j b := fun k j b =>
    (hv k j b).elim (fun h => h.1.ge) fun h => hδ.le.trans h.le
  have hend := fun k j => arcClock_end hδ fun b => (hv k j b).imp_left And.left
  have hf : ∀ k, IsTangleGermFamily (𝓡∂ 2) ((𝓡∂ 2).boundary F) (fun _ : ℝ => c k)
      fun _ => clampArc (a k) := fun k =>
    have hg := (h k).isTangleGerm_clampArc
    ⟨fun i => (hg.closed.1 i).comp contDiff_snd.contMDiff, fun j => (hg.contMDiffOn j).comp
      contDiff_snd.contMDiff.contMDiffOn fun _ hx => hx.2, fun _ _ => hg⟩
  have hf0 : ∀ k j, ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ arcClock δ (v k j) t := fun k j t ht =>
    arcClock_nonneg (hv0 k j) ht
  have hfe : ∀ k j, ∀ t ∈ ({0, 1} : Set ℝ), arcClock δ (v k j) t = 0 := by
    rintro k j _ (rfl | rfl)
    exacts [(hend k j false).1, (hend k j true).1]
  choose κ hκ hgerm using fun k => exists_pos_forall_isTangleGerm_timedPush hΨ.contMDiff hΨ.zero
    hΨ.isInteriorPoint (hf k).contMDiff (hf k).contMDiffOn (fun _ => (hf k).isTangleGerm)
    (fun j => contDiff_arcClock δ (v k j)) (hf0 k) (hfe k)
  have hsmall' : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ≤ 1 ∧ ∀ k, w ≤ κ k :=
    nhdsWithin_le_nhds ((eventually_le_nhds one_pos).and (eventually_all.2 fun k =>
      eventually_le_nhds (hκ k)))
  obtain ⟨w, ⟨hw1, hwκ⟩, hw⟩ := (hsmall'.and self_mem_nhdsWithin).exists
  replace hw : 0 < w := hw
  have hid : ∀ {z}, endClock C (a k₀) δ z = 0 →
      (fun y : F × ℝ => (Ψ (halfLineMk (w ^ 2 * endClock C (a k₀) δ z), y.1), y.2)) = id :=
    fun {z} hz => funext fun y => by rw [hz, mul_zero, hΨ.zero]; rfl
  refine ⟨fun z y => (Ψ (halfLineMk (w ^ 2 * endClock C (a k₀) δ z), y.1), y.2),
    fun k u j => timedPush Ψ (fun p => (w * u) ^ 2 * arcClock δ (v k j) p.1) (clampArc (a k) j),
    fun z hz => hid ((hδc k₀).1 z hz), fun z hz => ?_, fun k j b => hid ?_,
    fun k => ⟨?_, ⟨fun i => ((h k).1.1.1 i).comp contDiff_snd.contMDiff, fun j => ?_,
      fun u hu => hgerm k _ ?_ u hu⟩, fun j b => ?_, fun x s hs t ht => ?_⟩⟩
  · by_cases h0 : endClock C (a k₀) δ z = 0
    · show (fun y : F × ℝ => (Ψ (halfLineMk (w ^ 2 * endClock C (a k₀) δ z), y.1), y.2)) z ∉ K ∪ C
      rwa [hid h0]
    · have hm := endClock_mem_Icc C (a k₀) hδ hδ2 z
      exact hδn z h0 _ ⟨mul_nonneg (sq_nonneg w) hm.1,
        (mul_le_of_le_one_left hm.1 (pow_le_one₀ hw.le hw1)).trans hm.2⟩
  · rw [(hδc k).2.2 j _ (endTime_mem_Icc b)]
    exact (hend k j b).1
  · funext j p
    exact timedPush_of_eq_zero hΨ.zero _ (by simp)
  · have hA : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ)) ∞
        (fun x : ℝ × ℝ × ℝ => clampArc (a k) j x.2) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) :=
      (hf k).contMDiffOn j
    have hT : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (w * x.1) ^ 2 * arcClock δ (v k j) x.2.1 :=
      ((contDiff_const.mul contDiff_fst).pow 2).mul
        ((contDiff_arcClock δ (v k j)).comp contDiff_snd.fst)
    exact contMDiffOn_timedPush hΨ.contMDiff
      (T := fun x p => (w * x.1) ^ 2 * arcClock δ (v k j) p.1) hT.contDiffOn
      (fun x hx => mul_nonneg (sq_nonneg _) (hf0 k j _ hx.2.1)) hA
  · rw [abs_mul, abs_of_pos hw, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_right hw.le hu.2).trans (hwκ k)
  · have hg := (h k).isTangleGerm_clampArc
    have hw2 : 0 < (w * 1) ^ 2 := by positivity
    have hd : (1 - 2 * endTime b) *
        deriv (fun t => (w * 1) ^ 2 * arcClock δ (v k j) t) (endTime b) =
          (w * 1) ^ 2 * v k j b := by
      rw [deriv_const_mul _ ((contDiff_arcClock δ (v k j)).differentiable (by simp) _),
        mul_left_comm, (hend k j b).2]
    refine bandVel_timedPush_ne_zero (g := fun t => (w * 1) ^ 2 * arcClock δ (v k j) t)
      hΨ.contMDiff hΨ.zero (contMDiffOn_bandRect hg j)
      (hg.end_vertical j _ (endTime_mem_pair b) 0).2 (hΨ.normalSpeed_pos _
        (hg.end_vertical j _ (endTime_mem_pair b) 0).2 (hKV ?_))
      (contDiff_const.mul (contDiff_arcClock δ (v k j)))
      (fun t ht => mul_nonneg hw2.le (hf0 k j t ht))
      (mul_eq_zero_of_right _ (hend k j b).1) (hd ▸ mul_nonneg hw2.le (hv0 k j b)) fun hz => ?_
    · rw [clampArc_zero]
      exact mem_iUnion.2 ⟨k, mem_iUnion₂.2 ⟨j, b, rfl⟩⟩
    · rw [hd] at hz
      rw [bandVel_clampArc]
      refine hCa k j b ((hv k j b).resolve_right fun hlt => ?_).2
      exact (mul_pos hw2 (hδ.trans hlt)).ne' hz
  · rcases x with i | j
    · exact (congrFun (hid ((hδc k).2.1 i s)) _).symm
    · show timedPush Ψ (fun p => (w * 1) ^ 2 * arcClock δ (v k j) p.1) (clampArc (a k) j) (s, t) = _
      rw [timedPush, clampArc_of_abs_le _ _ _ ht, mul_one]
      show _ = (Ψ (halfLineMk (w ^ 2 * endClock C (a k₀) δ (a k j (s, 0))), (a k j (s, t)).1),
        (a k j (s, t)).2)
      rw [(hδc k).2.2 j s hs]

end Published2.Links.StatedTangle
