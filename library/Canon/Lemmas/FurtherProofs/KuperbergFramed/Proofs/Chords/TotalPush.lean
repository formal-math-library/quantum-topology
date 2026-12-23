/-
Pushes near several points.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Chords.Push
import Mathlib.Topology.UrysohnsLemma

/-!
# Pushes near several points

In charts at several points of a compact manifold the points are pushed away from the planes
`x 0 = 0`, with any given strengths.

## Main results

* `exists_isPush`: a push near one point.
* `exists_totalPush`: a common push near several points.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M]

/-- No push is a push. -/
theorem isPush_zero (φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) :
    IsPush φ (fun _ => 0) 0 where
  continuous := continuous_const
  mem_Icc _ := ⟨le_rfl, zero_le_one⟩
  tsupport_subset := by simp [tsupport]
  nonneg := le_rfl
  mul_norm_le _ _ h := (h rfl).elim
  mul_abs_le _ h := (h rfl).elim
  mem_target _ h := (h rfl).elim

/-- **Pushes near a point** of any strength. -/
theorem exists_isPush [T2Space M] [CompactSpace M]
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} {p : M} (hp : p ∈ φ.source)
    (h0 : φ p 0 = 0) {C : ℝ} (hC : 0 ≤ C) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ κ : M → ℝ, IsPush φ κ C ∧ κ =ᶠ[𝓝 p] 1 ∧ tsupport κ ⊆ N := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) (φ.map_source hp)
  obtain ⟨r, hr, hrε, hrC⟩ : ∃ r > 0, 2 * r ≤ ε ∧ C * (4 * r) ≤ 1 := by
    refine ⟨min (ε / 2) (1 / (4 * (C + 1))), by positivity, ?_, ?_⟩
    · linarith [min_le_left (ε / 2) (1 / (4 * (C + 1)))]
    · have h1 := min_le_right (ε / 2) (1 / (4 * (C + 1)))
      have h2 : C * (4 * (1 / (4 * (C + 1)))) ≤ 1 := by
        rw [show 4 * (1 / (4 * (C + 1))) = 1 / (C + 1) by field_simp, mul_one_div,
          div_le_one (by positivity)]
        linarith
      exact (mul_le_mul_of_nonneg_left (by linarith) hC).trans h2
  have hG : interior N ∩ (φ.source ∩ φ ⁻¹' ball (φ p) r) ∈ 𝓝 p :=
    inter_mem (interior_mem_nhds.2 hN) ((φ.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hp, mem_ball_self hr⟩)
  have hGo : IsOpen (interior N ∩ (φ.source ∩ φ ⁻¹' ball (φ p) r)) :=
    isOpen_interior.inter (φ.isOpen_inter_preimage isOpen_ball)
  obtain ⟨O, hO, hpO, hOG⟩ := normal_exists_closure_subset isClosed_singleton hGo
    (singleton_subset_iff.2 (mem_of_mem_nhds hG))
  obtain ⟨κ, hκ, hκ1, hκI⟩ := exists_tsupport_one_of_isOpen_isClosed hGo
    isClosed_closure.isCompact isClosed_closure hOG
  have hs : ∀ z, κ z ≠ 0 → ‖φ z - φ p‖ < r := fun z hz =>
    mem_ball_iff_norm.1 (hκ (subset_tsupport _ hz)).2.2
  have hs0 : ∀ z, κ z ≠ 0 → |φ z 0| < r := fun z hz => by
    have h1 := (PiLp.norm_apply_le (φ z - φ p) 0).trans_lt (hs z hz)
    simpa [h0] using h1
  refine ⟨κ, ⟨κ.continuous, hκI, fun x hx => (hκ hx).2.1, hC, fun q z hq hz => ?_, fun z hz => ?_,
    fun z hz t ht => hball ?_⟩, ?_, fun x hx => interior_subset (hκ hx).1⟩
  · have h1 : ‖φ z - φ q‖ ≤ 2 * r := by
      have h2 := norm_sub_le_norm_sub_add_norm_sub (φ z) (φ p) (φ q)
      have h3 := hs q hq
      rw [norm_sub_rev] at h3
      linarith [hs z hz]
    linarith [mul_le_mul_of_nonneg_left h1 hC]
  · linarith [mul_le_mul_of_nonneg_left (hs0 z hz).le hC]
  · rw [mem_ball_iff_norm, add_sub_right_comm]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, PiLp.norm_single, norm_one, mul_one, norm_mul, Real.norm_of_nonneg ht.1,
      Real.norm_eq_abs]
    nlinarith [hs z hz, hs0 z hz, ht.2, ht.1, abs_nonneg (φ z 0)]
  · filter_upwards [hO.mem_nhds (hpO rfl)] with x hx using hκ1 (subset_closure hx)

/-- **Pushes near several points** at the same time. -/
theorem exists_totalPush [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {ι : Type*} [Finite ι]
    {b : ι → M} (hb : Injective b) {φ : ι → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hφ : ∀ j, φ j ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) (hbφ : ∀ j, b j ∈ (φ j).source)
    (h0 : ∀ j, φ j (b j) 0 = 0) {C : ι → ℝ} (hC : ∀ j, 0 ≤ C j) :
    ∃ Y : M → M → M,
      (∀ q₀, ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ∃ κ D, IsPush ψ κ D ∧
        ∀ᶠ q in 𝓝 q₀, ∀ z, Y q z = pushPoint ψ κ D q z) ∧
      (∀ p, (∀ᶠ z in 𝓝 p, ∀ q, Y q z = z) ∨ ∃ j, p ∈ (φ j).source ∧ ∀ᶠ z in 𝓝 p, ∀ q,
        Y q z ∈ (φ j).source ∧ ∃ a ≥ 0,
          φ j (Y q z) = φ j z + (a * φ j z 0) • EuclideanSpace.single 0 1) ∧
      ∀ j, ∀ᶠ x in 𝓝 (b j) ×ˢ 𝓝 (b j), Y x.1 x.2 ∈ (φ j).source ∧ φ j (Y x.1 x.2) =
        φ j x.2 + (C j * ‖φ j x.2 - φ j x.1‖ * φ j x.2 0) • EuclideanSpace.single 0 1 := by
  classical
  obtain ⟨U, hU, hdisj⟩ := (finite_range b).t2_separation
  choose κ hκ hκ1 hκU using fun j => exists_isPush (hbφ j) (h0 j) (hC j)
    ((hU (b j)).2.mem_nhds (hU (b j)).1)
  have hκU' : ∀ j q, κ j q ≠ 0 → q ∈ U (b j) := fun j q hq => hκU j (subset_tsupport _ hq)
  have heq : ∀ i j q, q ∈ U (b i) → q ∈ U (b j) → i = j := fun i j q hi hj => by
    by_contra hij
    exact disjoint_left.1 (hdisj (mem_range_self i) (mem_range_self j) (hb.ne hij)) hi hj
  let Y : M → M → M := fun q z => if h : ∃ j, κ j q ≠ 0 then
    pushPoint (φ h.choose) (κ h.choose) (C h.choose) q z else z
  have hY : ∀ j q, q ∈ U (b j) → ∀ z, Y q z = pushPoint (φ j) (κ j) (C j) q z := fun j q hq z => by
    by_cases h : ∃ j, κ j q ≠ 0
    · have h1 : h.choose = j := heq _ _ q (hκU' _ _ h.choose_spec) hq
      simp only [Y, dif_pos h, h1]
    · simp only [Y, dif_neg h]
      exact (pushPoint_eq_self (Or.inl (not_not.1 (not_exists.1 h j)))).symm
  have hY0 : ∀ {q z}, (∀ i, κ i q = 0 ∨ κ i z = 0) → Y q z = z := fun {q z} h => by
    by_cases h1 : ∃ j, κ j q ≠ 0
    · obtain ⟨j, hj⟩ := h1
      rw [hY j q (hκU' j q hj) z]
      exact pushPoint_eq_self (h j)
    · exact dif_neg h1
  refine ⟨Y, fun q₀ => ?_, fun p => ?_, fun j => ?_⟩
  · by_cases h : ∃ j, q₀ ∈ U (b j)
    · obtain ⟨j, hj⟩ := h
      refine ⟨φ j, hφ j, κ j, C j, hκ j, ?_⟩
      filter_upwards [(hU (b j)).2.mem_nhds hj] with q hq using hY j q hq
    · refine ⟨chartAt (EuclideanSpace ℝ (Fin 3)) q₀, IsManifold.chart_mem_maximalAtlas q₀,
        fun _ => 0, 0, isPush_zero _, ?_⟩
      have h1 : ∀ᶠ q in 𝓝 q₀, ∀ j, κ j q = 0 := eventually_all.2 fun j => by
        filter_upwards [(isClosed_tsupport (κ j)).isOpen_compl.mem_nhds fun h1 =>
          h ⟨j, hκU j h1⟩] with q hq using image_eq_zero_of_notMem_tsupport hq
      filter_upwards [h1] with q hq z
      exact (hY0 fun i => Or.inl (hq i)).trans (pushPoint_eq_self (κ := fun _ => 0)
        (Or.inl rfl)).symm
  · by_cases hp : ∃ j, p ∈ tsupport (κ j)
    · obtain ⟨j, hj⟩ := hp
      refine Or.inr ⟨j, (hκ j).tsupport_subset hj, ?_⟩
      filter_upwards [(φ j).open_source.mem_nhds ((hκ j).tsupport_subset hj),
        (hU (b j)).2.mem_nhds (hκU j hj)] with z hz hzU q
      by_cases hq : κ j q = 0
      · rw [hY0 fun i => ?_]
        · exact ⟨hz, 0, le_rfl, by simp⟩
        · by_cases hij : i = j
          · exact Or.inl (hij ▸ hq)
          · exact Or.inr (not_not.1 fun hz' => hij (heq i j z (hκU' i z hz') hzU))
      · obtain ⟨h1, h2⟩ := (hκ j).apply_pushPoint (q := q) hz
        rw [hY j q (hκU' j q hq) z]
        exact ⟨h1, _, ((hκ j).amount_mem q z).1, h2⟩
    · have h1 : ∀ᶠ z in 𝓝 p, ∀ j, κ j z = 0 := eventually_all.2 fun j => by
        filter_upwards [(isClosed_tsupport (κ j)).isOpen_compl.mem_nhds fun h1 => hp ⟨j, h1⟩]
          with q hq using image_eq_zero_of_notMem_tsupport hq
      exact Or.inl (h1.mono fun z hz q => hY0 fun i => Or.inr (hz i))
  · filter_upwards [((hκ1 j).and ((hU (b j)).2.mem_nhds (hU (b j)).1)).prod_mk ((hκ1 j).and
      ((φ j).open_source.mem_nhds (hbφ j)))] with x hx
    obtain ⟨h1, h2⟩ := (hκ j).apply_pushPoint (q := x.1) hx.2.2
    rw [hY j x.1 hx.1.2 x.2]
    refine ⟨h1, h2.trans ?_⟩
    rw [hx.1.1, hx.2.1, Pi.one_apply, Pi.one_apply, mul_one, mul_one]

end FurtherProofs.KuperbergFramed
