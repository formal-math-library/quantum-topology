/-
The class of a Whitney disc is locally constant where the subsets have flat charts.
-/
import Canon.HeegaardFloer.Holomorphic.WhitneyDisk
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.SmoothHomotopy

/-!
# The classes of nearby Whitney discs

In a chart a map is moved towards a nearby one along segments, by an amount that depends on the
point.  This keeps subsets that are convex in the chart, and after finitely many such steps the map
is the other one.  So the class of a Whitney disc is locally constant.

## Main results

* `SeidelSmith.eventually_exists_moved`: one step.
* `SeidelSmith.eventually_whitneyClass_eq`: the class is locally constant.
-/

open Set Filter Metric HeegaardFloer FloerAnalysis.Orientation
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace SeidelSmith

variable {X : Type*} [TopologicalSpace X]

/-- **One step.**  Let `u` send the closed set `A` to a chart, and let `t` be a function that
vanishes off the interior of `A`.  Near `u` a map is moved towards another one along segments of
the chart: it ends near `u`, agrees with the other one where `t` is one and where it already did,
and stays in the subsets that are convex in the chart and contain both. -/
theorem eventually_exists_moved {D : Type*} [TopologicalSpace D] [CompactSpace D] [T2Space D]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {χ : OpenPartialHomeomorph X V}
    {u : C(D, X)} {A : Set D} (hA : IsClosed A) (huA : MapsTo u A χ.source) {t : C(D, ℝ)}
    (ht : ∀ z, t z ∈ Icc (0 : ℝ) 1) (htA : ∀ z, z ∉ interior A → t z = 0) {N : Set C(D, X)}
    (hN : N ∈ 𝓝 u) :
    ∀ᶠ q : C(D, X) × C(D, X) in 𝓝 (u, u), ∃ H : C(I × D, X), H.curry 1 ∈ N ∧
      (∀ z, H (0, z) = q.1 z) ∧ (∀ z, t z = 1 → H (1, z) = q.2 z) ∧
      (∀ τ z, q.1 z = q.2 z → H (τ, z) = q.2 z) ∧
      ∀ (T : Set X) (L : Set V), Convex ℝ L → (∀ w ∈ χ.source, w ∈ T ↔ χ w ∈ L) →
        ∀ τ z, q.1 z ∈ T → q.2 z ∈ T → H (τ, z) ∈ T := by
  classical
  let seg : C(D, X) × C(D, X) → ℝ → D → V := fun q s z => χ (q.1 z) + s • (χ (q.2 z) - χ (q.1 z))
  let G : (C(D, X) × C(D, X)) × I × D → X := fun a =>
    if a.2.2 ∈ A then χ.symm (seg a.1 (a.2.1 * t a.2.2) a.2.2) else a.1.1 a.2.2
  let Ω : Set (C(D, X) × C(D, X)) := {q | ∀ b ∈ A ×ˢ Icc (0 : ℝ) 1,
    (q.1 b.1 ∈ χ.source ∧ q.2 b.1 ∈ χ.source) ∧ seg q b.2 b.1 ∈ χ.target}
  have hst : ∀ (s : I) z, (s : ℝ) * t z ∈ Icc (0 : ℝ) 1 := fun s z =>
    ⟨mul_nonneg s.2.1 (ht z).1, mul_le_one₀ s.2.2 (ht z).1 (ht z).2⟩
  have hev₁ : Continuous fun a : (C(D, X) × C(D, X)) × ℝ × D => a.1.1 a.2.2 :=
    continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))
  have hev₂ : Continuous fun a : (C(D, X) × C(D, X)) × ℝ × D => a.1.2 a.2.2 :=
    continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))
  set S : Set ((C(D, X) × C(D, X)) × ℝ × D) :=
    {a | a.1.1 a.2.2 ∈ χ.source ∧ a.1.2 a.2.2 ∈ χ.source} with hS
  have hSo : IsOpen S := (χ.open_source.preimage hev₁).inter (χ.open_source.preimage hev₂)
  have hseg : ContinuousOn (fun a : (C(D, X) × C(D, X)) × ℝ × D => seg a.1 a.2.1 a.2.2) S := by
    have h₁ := χ.continuousOn.comp hev₁.continuousOn (s := S) fun a ha => ha.1
    have h₂ := χ.continuousOn.comp hev₂.continuousOn (s := S) fun a ha => ha.2
    exact h₁.add ((continuous_fst.comp continuous_snd).continuousOn.smul (h₂.sub h₁))
  -- the pairs for which the segments stay in the chart
  have hΩ : Ω ∈ 𝓝 (u, u) := by
    refine (hA.isCompact.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun q (b : D × ℝ) => (q.1 b.1 ∈ χ.source ∧ q.2 b.1 ∈ χ.source) ∧
        seg q b.2 b.1 ∈ χ.target) fun b hb => ?_
    have hmem : ((u, u), b.2, b.1) ∈ S := ⟨huA hb.1, huA hb.1⟩
    have hsw : Continuous fun a : (C(D, X) × C(D, X)) × D × ℝ => (a.1, a.2.2, a.2.1) := by fun_prop
    refine (hsw.tendsto ((u, u), b)).eventually ((hSo.eventually_mem hmem).and
      ((hseg.continuousAt (hSo.mem_nhds hmem)).eventually (χ.open_target.eventually_mem ?_)))
    simpa [seg] using χ.map_source (huA hb.1)
  have hG : ContinuousOn G {a | a.1 ∈ Ω} := by
    have hcl : IsClosed {a : (C(D, X) × C(D, X)) × I × D | a.2.2 ∈ A} :=
      hA.preimage (continuous_snd.comp continuous_snd)
    refine ContinuousOn.if (fun a ha => ?_) (χ.continuousOn_symm.comp (hseg.comp
      (f := fun a : (C(D, X) × C(D, X)) × I × D => (a.1, (a.2.1 : ℝ) * t a.2.2, a.2.2))
      (by fun_prop) fun a ha => ?_) fun a ha => ?_) (Continuous.continuousOn ?_)
    · have hfr : a.2.2 ∈ frontier A :=
        (continuous_snd.comp continuous_snd).frontier_preimage_subset A ha.2
      rw [hA.frontier_eq] at hfr
      simp only [seg, htA _ hfr.2, mul_zero, zero_smul, add_zero]
      exact χ.left_inv (ha.1 (a.2.2, 0) ⟨hfr.1, by simp⟩).1.1
    · rw [hcl.closure_eq] at ha
      exact (ha.1 (a.2.2, 0) ⟨ha.2, by simp⟩).1
    · rw [hcl.closure_eq] at ha
      exact (ha.1 (a.2.2, a.2.1 * t a.2.2) ⟨ha.2, hst _ _⟩).2
    · exact hev₁.comp (f := fun a : (C(D, X) × C(D, X)) × I × D => (a.1, (a.2.1 : ℝ), a.2.2))
        (by fun_prop)
  -- the moved maps are near `u`
  let F : C((Ω × I) × D, X) := ⟨fun a => G (a.1.1, a.1.2, a.2),
    hG.comp_continuous (by fun_prop) fun a => a.1.1.2⟩
  have hu : F.curry (⟨(u, u), mem_of_mem_nhds hΩ⟩, 1) = u := ContinuousMap.ext fun z => by
    show G ((u, u), 1, z) = u z
    simp only [G, seg, sub_self, smul_zero, add_zero]
    split_ifs with hz
    exacts [χ.left_inv (huA hz), rfl]
  have hNev : ∀ᶠ q : Ω in 𝓝 ⟨(u, u), mem_of_mem_nhds hΩ⟩, F.curry (q, 1) ∈ N :=
    ((F.curry.continuous.comp (Continuous.prodMk_left (1 : I))).tendsto
      (⟨(u, u), mem_of_mem_nhds hΩ⟩ : Ω)).eventually (by rw [Function.comp_apply, hu]; exact hN)
  rw [nhds_subtype_eq_comap, eventually_comap] at hNev
  filter_upwards [hΩ, hNev] with q hq hqN
  have hval : ∀ (τ : I) z, z ∈ A → G (q, τ, z) = χ.symm (seg q (τ * t z) z) := fun τ z hz =>
    if_pos hz
  have hq1 : ∀ z ∈ A, χ.symm (χ (q.1 z)) = q.1 z := fun z hz =>
    χ.left_inv (hq (z, 0) ⟨hz, by simp⟩).1.1
  refine ⟨⟨fun b => G (q, b.1, b.2), hG.comp_continuous (by fun_prop) fun _ => hq⟩,
    hqN ⟨q, hq⟩ rfl, fun z => ?_, fun z hz => ?_, fun τ z hz => ?_, fun T L hL hTL τ z h₁ h₂ => ?_⟩
  · by_cases hzA : z ∈ A
    · exact (hval 0 z hzA).trans (by simp [seg, hq1 z hzA])
    · exact if_neg hzA
  · have hzA : z ∈ A := by
      by_contra h
      simp [htA z fun h' => h (interior_subset h')] at hz
    refine (hval 1 z hzA).trans ?_
    simp only [seg, hz, Icc.coe_one, mul_one, one_smul, add_sub_cancel]
    exact χ.left_inv (hq (z, 0) ⟨hzA, by simp⟩).1.2
  · by_cases hzA : z ∈ A
    · exact (hval τ z hzA).trans (by simp [seg, ← hz, hq1 z hzA])
    · exact (if_neg hzA).trans hz
  · by_cases hzA : z ∈ A
    · obtain ⟨⟨hs₁, hs₂⟩, htgt⟩ := hq (z, τ * t z) ⟨hzA, hst τ z⟩
      show G (q, τ, z) ∈ T
      rw [hval τ z hzA, hTL _ (χ.map_target htgt), χ.right_inv htgt]
      exact hL.add_smul_sub_mem ((hTL _ hs₁).1 h₁) ((hTL _ hs₂).1 h₂) (hst τ z)
    · exact mem_of_eq_of_mem (if_neg hzA : G (q, τ, z) = q.1 z) h₁

variable {d : ℕ} [ChartedSpace (Fin d → ℂ) X] {Tα Tβ : Set X} {x y : X}
  {u : C(closedBall (0 : ℂ) 1, X)}

/-- **The class of a Whitney disc is locally constant** where the subsets have flat charts. -/
theorem eventually_whitneyClass_eq (hfl : HasFlatCharts (d := d) Tα Tβ)
    (hu : IsWhitneyDisk Tα Tβ x y u) :
    ∀ᶠ v in 𝓝 u, ∀ hv : IsWhitneyDisk Tα Tβ x y v,
      (Quot.mk _ ⟨v, hv⟩ : WhitneyClass Tα Tβ x y) = Quot.mk _ ⟨u, hu⟩ := by
  choose χ hχ hχu L hL hLT using fun z => hfl.exists_convex (u z)
  -- a function at every point, one near it and zero where the chart ends
  have hbump : ∀ z, ∃ r > 0, MapsTo u (closedBall z r) (χ z).source ∧
      ∃ t : C(closedBall (0 : ℂ) 1, ℝ), (∀ w, t w ∈ Icc (0 : ℝ) 1) ∧
        (∀ w, w ∉ interior (closedBall z r) → t w = 0) ∧ ∀ w ∈ closedBall z (r / 2), t w = 1 := by
    intro z
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1
      (u.continuous.continuousAt.preimage_mem_nhds ((χ z).open_source.mem_nhds (hχu z)))
    obtain ⟨t, h0, h1, hI⟩ := exists_continuous_zero_one_of_isClosed
      (s := (interior (closedBall z r))ᶜ) (t := closedBall z (r / 2))
      isOpen_interior.isClosed_compl isClosed_closedBall (disjoint_left.2 fun w hw hw' => hw
        (ball_subset_interior_closedBall (mem_ball.2
          ((mem_closedBall.1 hw').trans_lt (half_lt_self hr)))))
    exact ⟨r, hr, hsub, t, hI, fun w hw => h0 hw, fun w hw => h1 hw⟩
  choose r hr hur t htI ht0 ht1 using hbump
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun z => closedBall z (r z / 2)) fun z =>
    closedBall_mem_nhds z (half_pos (hr z))
  have key : ∀ s : Finset (closedBall (0 : ℂ) 1), ∀ N ∈ 𝓝 u, ∀ᶠ v in 𝓝 u,
      IsWhitneyDisk Tα Tβ x y v → ∃ w ∈ N, ∃ hw : IsWhitneyDisk Tα Tβ x y w,
        (Quot.mk _ ⟨w, hw⟩ : WhitneyClass Tα Tβ x y) = Quot.mk _ ⟨u, hu⟩ ∧
          ∀ z ∈ s, ∀ z' ∈ closedBall z (r z / 2), w z' = v z' := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun N hN => Eventually.of_forall fun v _ => ⟨u, mem_of_mem_nhds hN, hu, rfl,
        by simp⟩
    | insert a s _ ih =>
      intro N hN
      have hstep := eventually_exists_moved isClosed_closedBall (hur a) (htI a) (ht0 a) hN
      rw [nhds_prod_eq] at hstep
      obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 hstep
      filter_upwards [ih _ hP, hQ] with v hv hvQ hvw
      obtain ⟨w, hwP, hw, hwu, hwv⟩ := hv hvw
      obtain ⟨H, hHN, hH0, hH1, hHeq, hHT⟩ := hPQ hwP hvQ
      have hW : ∀ τ : I, IsWhitneyDisk Tα Tβ x y (H.curry τ) := fun τ =>
        ⟨fun z hz => (hHeq τ z ((hw.1 z hz).trans (hvw.1 z hz).symm)).trans (hvw.1 z hz),
          fun z hz => (hHeq τ z ((hw.2.1 z hz).trans (hvw.2.1 z hz).symm)).trans (hvw.2.1 z hz),
          fun z hz hz' => hHT Tα _ (hL a true) (hLT a true) τ z (hw.2.2.1 z hz hz')
            (hvw.2.2.1 z hz hz'),
          fun z hz hz' => hHT Tβ _ (hL a false) (hLT a false) τ z (hw.2.2.2 z hz hz')
            (hvw.2.2.2 z hz hz')⟩
      have hH : w.HomotopicWith (H.curry 1) (IsWhitneyDisk Tα Tβ x y) :=
        ⟨{ toHomotopy := ⟨H, hH0, fun z => rfl⟩, prop' := hW }⟩
      refine ⟨H.curry 1, hHN, hW 1, (Quot.sound hH).symm.trans hwu, fun z hz z' hz' => ?_⟩
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact hH1 z' (ht1 z z' hz')
      · exact hHeq 1 z' (hwv z hz z' hz')
  filter_upwards [key s univ univ_mem] with v hv hvw
  obtain ⟨w, -, hw, hwu, hwv⟩ := hv hvw
  obtain rfl : w = v := ContinuousMap.ext fun z' => by
    obtain ⟨z, hz, hz'⟩ := mem_iUnion₂.1 (hs.ge (mem_univ z'))
    exact hwv z hz z' hz'
  exact hwu

end SeidelSmith
