/-
Connections with little energy near a compact set are close to flat ones.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FlatCocycle
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FlatPatch
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.FlatTransition
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms

/-!
# Nearly flat connections

A connection with bounded self-dual curvature and little energy near a compact set is close to a
connection which is flat near this set.

## Main results

* `FurtherProofs.PropertyP.exists_flat_of_isPatch`: flat connections from patches.
* `FurtherProofs.PropertyP.exists_flat_near`: the flat connection.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- A compact invariant neighbourhood of a compact set in an invariant open one. -/
theorem exists_invariant_compact_between {X G : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    [Group G] [Finite G] [MulAction G X] (hG : ∀ g : G, Continuous fun x : X => g • x) {K O : Set X}
    (hK : IsCompact K) (hO : IsOpen O) (hOG : ∀ (g : G), ∀ x ∈ O, g • x ∈ O) (hKO : K ⊆ O) :
    ∃ L, IsCompact L ∧ (∀ (g : G), ∀ x ∈ L, g • x ∈ L) ∧ K ⊆ interior L ∧ L ⊆ O := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  refine ⟨⋃ g : G, (fun x => g • x) '' L, isCompact_iUnion fun g => hL.image (hG g),
    fun g x hx => ?_,
    hKL.trans (interior_mono fun x hx => mem_iUnion.2 ⟨1, x, hx, one_smul G x⟩),
    iUnion_subset fun g => image_subset_iff.2 fun x hx => hOG g x (hLO hx)⟩
  obtain ⟨g', y, hy, rfl⟩ := mem_iUnion.1 hx
  exact mem_iUnion.2 ⟨g * g', y, hy, mul_smul g g' y⟩

/-- The interior of an invariant set is invariant. -/
theorem smul_mem_interior {X G : Type*} [TopologicalSpace X] [Group G] [MulAction G X]
    (hG : ∀ g : G, Continuous fun x : X => g • x) {L : Set X} (hLG : ∀ (g : G), ∀ x ∈ L, g • x ∈ L)
    (g : G) {x : X} (hx : x ∈ interior L) : g • x ∈ interior L := by
  refine mem_interior.2 ⟨(fun y => g⁻¹ • y) ⁻¹' interior L, fun y hy => ?_,
    isOpen_interior.preimage (hG g⁻¹), by rwa [mem_preimage, inv_smul_smul]⟩
  rw [← smul_inv_smul g y]
  exact hLG g _ (interior_subset hy)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {ν : Type*} [Fintype ν]

/-- The norm of a form which is bounded by forms on the members of a covering. -/
theorem eLpNorm_toForm_le_of_partition (he : IsLocalFrameOn I E ∞ e univ) {w : ν → M → ℝ}
    (hw : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (w k) ∧ ∀ x, 0 ≤ w k x) {K : Set M} (hK : MeasurableSet K)
    (hw1 : ∀ x ∈ K, ∑ k, w k x = 1) {D : Fin 4 → M → ℍ[ℝ]} {a : ν → Fin 4 → M → ℍ[ℝ]}
    (ha : ∀ k, AEStronglyMeasurable (toForm (a k)) ((frameVolume e).restrict (tsupport (w k))))
    {δ : ℝ≥0} (hD : ∀ x ∈ K, ∀ i, ‖D i x‖ ≤
      2 * (∑ k, w k x * ‖a k i x‖ + (∑ k, ‖frameDeriv e i (w k) x‖) * δ)) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (toForm D) p ((frameVolume e).restrict K) ≤
      8 * ∑ k, eLpNorm (toForm (a k)) p ((frameVolume e).restrict (tsupport (w k))) +
        2 * δ * eLpNorm (fun x => ∑ i, ∑ k, ‖frameDeriv e i (w k) x‖) p
          ((frameVolume e).restrict K) := by
  set W : M → ℝ := fun x => ∑ i, ∑ k, ‖frameDeriv e i (w k) x‖ with hW
  have hWc : Continuous W := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
    (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) (hw k).1).continuous.norm
  set S : ν → Set M := fun k => tsupport (w k)
  have hS : ∀ k, MeasurableSet (S k) := fun k => (isClosed_tsupport _).measurableSet
  set b : ν → M → ℝ := fun k x => ‖(S k).indicator (toForm (a k)) x‖ with hb
  have hbm : ∀ k, AEStronglyMeasurable (b k) ((frameVolume e).restrict K) := fun k =>
    ((aestronglyMeasurable_indicator_iff (hS k)).2 (ha k)).norm.restrict
  have hle : ∀ x ∈ K, ‖toForm D x‖ ≤ ‖(8 : ℝ) * ∑ k, b k x + 2 * δ * W x‖ := fun x hx => by
    refine le_trans ?_ (le_abs_self _)
    have h1 : ∀ k i, w k x * ‖a k i x‖ ≤ b k x := fun k i => by
      by_cases hxk : x ∈ S k
      · have h2 : w k x ≤ 1 := (hw1 x hx) ▸ Finset.single_le_sum (f := fun k => w k x)
          (fun k _ => (hw k).2 x) (Finset.mem_univ k)
        simp only [hb, indicator_of_mem hxk]
        exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans
          (PiLp.norm_apply_le (toForm (a k) x) i)
      · rw [image_eq_zero_of_notMem_tsupport hxk, zero_mul]
        exact norm_nonneg _
    calc ‖toForm D x‖ ≤ ∑ i, ‖D i x‖ := norm_le_sum_norm (toForm D x)
      _ ≤ ∑ i, 2 * (∑ k, b k x + (∑ k, ‖frameDeriv e i (w k) x‖) * δ) :=
          Finset.sum_le_sum fun i _ => (hD x hx i).trans (by gcongr with k; exact h1 k i)
      _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
          simp only [hW, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  calc eLpNorm (toForm D) p ((frameVolume e).restrict K)
      ≤ eLpNorm (fun x => (8 : ℝ) * ∑ k, b k x + 2 * δ * W x) p ((frameVolume e).restrict K) :=
        eLpNorm_mono_ae (by filter_upwards [ae_restrict_mem hK] with x hx using hle x hx)
    _ ≤ eLpNorm (fun x => (8 : ℝ) * ∑ k, b k x) p ((frameVolume e).restrict K) +
          eLpNorm (fun x => 2 * δ * W x) p ((frameVolume e).restrict K) :=
        eLpNorm_add_le ((Finset.aestronglyMeasurable_fun_sum _ fun k _ => hbm k).const_mul _)
          (hWc.aestronglyMeasurable.const_mul _) hp
    _ ≤ _ := by
        refine add_le_add ?_ ((eLpNorm_const_smul (2 * δ : ℝ) W p _).trans_le ?_)
        · refine (eLpNorm_const_smul (8 : ℝ) (fun x => ∑ k, b k x) p _).trans_le ?_
          refine mul_le_mul' (by simp [enorm]) ?_
          have h1 := eLpNorm_sum_le (s := Finset.univ) (f := b) (fun k _ => hbm k) hp
          rw [show ∑ k, b k = fun x => ∑ k, b k x from funext fun x => Finset.sum_apply x _ b] at h1
          refine h1.trans (Finset.sum_le_sum fun k _ => ?_)
          rw [← eLpNorm_indicator_eq_eLpNorm_restrict (hS k)]
          exact (eLpNorm_norm _).trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self)
        · refine mul_le_mul' (le_of_eq ?_) le_rfl
          simp [enorm]

variable [T2Space M] [SigmaCompactSpace M] [I.Boundaryless] {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {κ : Type*} {A : κ → Fin 4 → M → ℍ[ℝ]}

omit [Fintype ν] in
/-- The transition functions of nearly flat connections converge to a locally constant cocycle. -/
theorem exists_isFlatCocycle {l : Ultrafilter κ} (ht : IsTwist e q)
    (hA : ∀ n, IsConnection I q (A n)) {u : ν → κ → M → ℍ[ℝ]} {U : ν → Set M} {ε : ℝ≥0∞}
    (h : ∀ k, IsPatch he q l A (u k) (U k) ∅ ε) (h0 : ∀ k, Tendsto (fun n =>
      eLpNorm (toForm (gaugeTransform e (u k n) (A n))) 2 ((frameVolume e).restrict (U k))) l
        (𝓝 0)) :
    ∃ c : ν → ν → M → ℍ[ℝ], IsFlatCocycle q U c ∧ ∀ k m,
      TendstoLocallyUniformlyOn (fun n x => (u k n x)⁻¹ * u m n x) (c k m) l (U k ∩ U m) := by
  choose c hct hlim hc using fun k m => exists_transition_limit ht hA (h k) (h m) (h0 k) (h0 m)
  refine ⟨c, ⟨hct, fun hk hm => (hc _ _ _ ⟨hk, hm⟩).1, fun hk hm => (hc _ _ _ ⟨hk, hm⟩).2,
    fun {a k m x} ha hk hm => ?_⟩, hlim⟩
  refine tendsto_nhds_unique (((hlim a k).tendsto_at ⟨ha, hk⟩).mul
    ((hlim k m).tendsto_at ⟨hk, hm⟩)) (((hlim a m).tendsto_at ⟨ha, hm⟩).congr' ?_)
  filter_upwards [(h k).eventually_contMDiffAt] with n hn
  rw [mul_assoc, mul_inv_cancel_left₀ (norm_ne_zero_iff.1 (by simp [(hn x hk).2]))]

/-- **Flat connections from patches.**  If patches in which the forms of a family of connections
tend to zero cover a compact set, then almost all of the connections are close to connections which
are flat near the set. -/
theorem exists_flat_of_isPatch [Finite G] {l : Ultrafilter κ} (ht : IsTwist e q)
    (hA : ∀ n, IsConnection I q (A n)) {u : ν → κ → M → ℍ[ℝ]} {U : ν → Set M} {ε : ℝ≥0∞}
    (h : ∀ k, IsPatch he q l A (u k) (U k) ∅ ε) (h0 : ∀ k, ∀ p ∈ ({2, 4} : Set ℝ≥0∞),
      Tendsto (fun n => eLpNorm (toForm (gaugeTransform e (u k n) (A n))) p
        ((frameVolume e).restrict (U k))) l (𝓝 0)) {K : Set M} (hK : IsCompact K)
    (hKU : K ⊆ ⋃ k, U k) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ n in (l : Filter κ), ∃ B, IsConnection I q B ∧
      (∀ᶠ x in 𝓝ˢ K, ∀ i j, curvature he B i j x = 0) ∧ ∀ p ∈ ({2, 4} : Set ℝ≥0∞),
        eLpNorm (toForm (A n - B)) p ((frameVolume e).restrict K) ≤ η := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  have hG : ∀ g : G, Continuous fun x : M => g • x := fun g => (ht.contMDiff_smul g).continuous
  obtain ⟨c, hc, hlim⟩ := exists_isFlatCocycle ht hA h fun k => h0 k 2 (by simp)
  -- the partition of unity and the cut-off
  obtain ⟨L, hL, hLG, hKL, hLU⟩ := exists_invariant_compact_between hG hK
    (isOpen_iUnion fun k => (h k).isOpen) (fun g x hx => by
      obtain ⟨k, hk⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨k, (h k).smul_mem g x hk⟩) hKU
  have hLoG : ∀ (g : G), ∀ x ∈ interior L, g • x ∈ interior L := fun g x hx =>
    smul_mem_interior hG hLG g hx
  obtain ⟨L', hL', hL'G, hKL', hL'L⟩ := exists_invariant_compact_between hG hK isOpen_interior hLoG
    hKL
  obtain ⟨w, hw, hw1⟩ := exists_invariant_partition (I := I) (fun g => ht.contMDiff_smul g)
    hL.isClosed hLG (fun k => (h k).isOpen) (fun k g x hx => (h k).smul_mem g x hx) hLU
  obtain ⟨χ, hχ, hχ1⟩ := exists_invariant_partition (I := I) (fun g => ht.contMDiff_smul g)
    hL'.isClosed hL'G (ν := Unit) (fun _ => isOpen_interior) (fun _ => hLoG)
      (hL'L.trans (subset_iUnion_of_subset () Subset.rfl))
  have hnear : ∀ x ∈ interior L', ∀ᶠ y in 𝓝 x, χ () y = 1 := fun x hx =>
    (isOpen_interior.eventually_mem hx).mono fun y hy => by simpa using hχ1 y (interior_subset hy)
  -- the constant
  set μ := (frameVolume e).restrict K with hμ
  set W : M → ℝ := fun x => ∑ i, ∑ k, ‖frameDeriv e i (w k) x‖ with hW
  have hWp : ∀ p, eLpNorm W p μ ≠ ⊤ := fun p => by
    have hWc : Continuous W := continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun k _ =>
      (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) (hw k).1).continuous.norm
    have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hK.measure_lt_top.ne
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hWc.continuousOn
    exact (MemLp.of_bound hWc.aestronglyMeasurable C
      (ae_restrict_of_forall_mem hK.measurableSet hC)).eLpNorm_ne_top
  obtain ⟨δ, hδ0, hδ⟩ := ENNReal.exists_nnreal_pos_mul_lt (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    (ENNReal.add_ne_top.2 ⟨hWp 2, hWp 4⟩) : 2 * (eLpNorm W 2 μ + eLpNorm W 4 μ) ≠ ⊤)
      (ENNReal.half_pos hη.ne').ne'
  set δ' := min δ (1 / 2)
  have hδ'0 : 0 < δ' := lt_min hδ0 (by positivity)
  -- almost all of the connections
  have h1 : ∀ᶠ n in (l : Filter κ), ∀ k m, ∀ x ∈ L ∩ (tsupport (w k) ∩ tsupport (w m)),
      dist (c k m x) ((u k n x)⁻¹ * u m n x) < δ' := eventually_all.2 fun k => eventually_all.2
    fun m => Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hL.inter_right
        ((isClosed_tsupport _).inter (isClosed_tsupport _)))).1 ((hlim k m).mono fun x hx =>
          ⟨(hw k).2.2.2 hx.2.1, (hw m).2.2.2 hx.2.2⟩)) δ' hδ'0
  have h2 : ∀ p ∈ ({2, 4} : Set ℝ≥0∞), ∀ᶠ n in (l : Filter κ),
      8 * ∑ k, eLpNorm (toForm (gaugeTransform e (u k n) (A n))) p
        ((frameVolume e).restrict (U k)) < η / 2 := fun p hp => by
    have h3 := ENNReal.Tendsto.const_mul (a := 8)
      (tendsto_finsetSum Finset.univ fun k _ => h0 k p hp) (.inr ENNReal.ofNat_ne_top)
    refine h3.eventually_lt_const ?_
    simpa using hη.ne'
  filter_upwards [h1, h2 2 (by simp), h2 4 (by simp),
    eventually_all.2 fun k => (h k).eventually_contMDiffAt] with n hn hn2 hn4 hnu
  obtain ⟨B, hB, hBx⟩ := hc.exists_flat he ht (A := A n) (fun i => (hA n i).2.1)
    (fun k => (h k).isOpen) hw isOpen_interior (fun x hx => hw1 x (interior_subset hx)) (hχ ()).1
    (hχ ()).2.2.1 (hχ ()).2.2.2 (u := fun k => u k n) (fun k => (h k).isTwisted n) hnu (δ := δ')
    (by
      rw [← NNReal.coe_ofNat, ← NNReal.coe_one, ← NNReal.coe_div]
      exact NNReal.coe_le_coe.2 (min_le_right _ _)) fun k m x hx hk hm => by
      rw [← dist_eq_norm, dist_comm]
      exact (hn k m x ⟨interior_subset hx, hk, hm⟩).le
  refine ⟨B, hB, ?_, fun p hp => ?_⟩
  · filter_upwards [isOpen_interior.mem_nhdsSet.2 hKL'] with x hx using (hBx x (hnear x hx)).1
  have hp1 : 1 ≤ p := by
    rcases hp with rfl | rfl <;> norm_num
  have hsm : 8 * ∑ k, eLpNorm (toForm (gaugeTransform e (u k n) (A n))) p
      ((frameVolume e).restrict (U k)) ≤ η / 2 := by
    rcases hp with rfl | rfl
    exacts [hn2.le, hn4.le]
  have hWp' : eLpNorm W p μ ≤ eLpNorm W 2 μ + eLpNorm W 4 μ := by
    rcases hp with rfl | rfl
    exacts [le_self_add, le_add_self]
  have hwU : ∀ k, tsupport (w k) ⊆ U k := fun k => (hw k).2.2.2
  refine (eLpNorm_toForm_le_of_partition he (fun k => ⟨(hw k).1, (hw k).2.1⟩) hK.measurableSet
    (fun x hx => hw1 x (interior_subset (hKL hx))) (D := A n - B)
    (a := fun k => gaugeTransform e (u k n) (A n)) (fun k =>
      ((continuousOn_toForm_gaugeTransform he (h k).isOpen (hnu k) (hA n)).mono
        (hwU k)).aestronglyMeasurable (isClosed_tsupport _).measurableSet) (δ := δ')
    (fun x hx => (hBx x (hnear x (hKL' hx))).2) hp1).trans ?_
  rw [← ENNReal.add_halves η]
  refine add_le_add (le_trans ?_ hsm) ?_
  · gcongr with k
    exact hwU k
  · calc 2 * (δ' : ℝ≥0∞) * eLpNorm W p μ ≤ 2 * δ * (eLpNorm W 2 μ + eLpNorm W 4 μ) := by
          gcongr
          exact min_le_left _ _
      _ = δ * (2 * (eLpNorm W 2 μ + eLpNorm W 4 μ)) := by ring
      _ ≤ η / 2 := hδ.le

/-- **Connections with little energy are close to flat ones.**  If the self-dual curvature of a
connection is bounded near a compact set and the energy there is small, then the connection is close
on the set, in `L²` and in `L⁴`, to one which is flat near the set. -/
theorem exists_flat_near [Fintype G] (ht : IsTwist e q) {K O : Set M} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (Λ : ℝ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ A, IsConnection I q A →
      (∀ x ∈ O, ∀ i, ‖selfDualCurvature he A i x‖ ≤ Λ) →
      ∫⁻ x in O, ENNReal.ofReal (energyDensity he A x) ∂frameVolume e ≤ δ →
      ∃ B, IsConnection I q B ∧ (∀ᶠ x in 𝓝ˢ K, ∀ i j, curvature he B i j x = 0) ∧
        ∀ p ∈ ({2, 4} : Set ℝ≥0∞), eLpNorm (toForm (A - B)) p ((frameVolume e).restrict K) ≤ η := by
  by_contra! hn
  choose A hA hF hE hAB using fun n : ℕ => hn (1 / (n + 1)) (by positivity)
  have hE0 : Tendsto (fun n => ∫⁻ x in O, ENNReal.ofReal (energyDensity he (A n) x) ∂frameVolume e)
      (hyperfilter ℕ) (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => ((1 / (n + 1) : ℝ≥0) : ℝ≥0∞)) atTop (𝓝 0) :=
      ENNReal.tendsto_coe.2 tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h1.mono_left Nat.hyperfilter_le_atTop) (fun _ => zero_le) hE
  have h1 : ∀ x : K, ∃ (u : ℕ → M → ℍ[ℝ]) (U : Set M), ↑x ∈ U ∧
      IsPatch he q (hyperfilter ℕ) A u U ∅ ⊤ ∧ ∀ k ∈ ({2, 4} : Set ℝ≥0∞), Tendsto (fun n =>
        eLpNorm (toForm (gaugeTransform e (u n) (A n))) k ((frameVolume e).restrict U))
          (hyperfilter ℕ) (𝓝 0) := fun x =>
    exists_isPatch_of_tendsto_energy ht hA (hO.mem_nhds (hKO x.2)) hE0 (Eventually.of_forall hF)
  choose u U hxU hU hU0 using h1
  obtain ⟨t, ht'⟩ := hK.elim_finite_subcover U (fun x => (hU x).isOpen) fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  have h2 := exists_flat_of_isPatch (ν := t) ht hA (fun k => hU k) (fun k => hU0 k) hK
    (fun x hx => by
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht' hx)
      exact mem_iUnion.2 ⟨⟨y, hy⟩, hxy⟩) hη
  obtain ⟨n, B, hB, hB0, hBle⟩ := h2.exists
  obtain ⟨p, hp, hlt⟩ := hAB n B hB hB0
  exact hlt.not_ge (hBle p hp)

end FurtherProofs.PropertyP
