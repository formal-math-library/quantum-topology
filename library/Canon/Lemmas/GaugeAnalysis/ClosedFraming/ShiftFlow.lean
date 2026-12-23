/-
The spectral flow of a family of regular operators less a small positive number.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ShiftedModel
import Canon.Lemmas.SpectralFlow.RegularHomotopy

/-!
# The flow after a small shift

A family of regular operators keeps the levels of a partition when a small positive number is
subtracted, and at the points of the partition the counts above zero lose exactly the kernels.
So the flow drops by the kernel at the end less that at the start.

## Main results

* `FarTopology.InstantonClosed.eventually_isSpectralFlow_sub_smul`: the flow after the shift.
-/

open Module Filter Topology SpectralFlow

noncomputable section

namespace FarTopology.InstantonClosed

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S]

/-- The eigenspaces after subtracting a number. -/
theorem eigenspace_sub_smul_id (T : End ℝ S) (c μ : ℝ) :
    eigenspace ((T - c • LinearMap.id : End ℝ S).toPMap ⊤) μ =
      eigenspace (T.toPMap ⊤) (μ + c) := by
  ext v
  simp [mem_eigenspace_toPMap_iff, add_smul, sub_eq_iff_eq_add]

/-- Above zero a small shift removes exactly the kernel. -/
theorem eigenCount_sub_smul_id_Icc {T : End ℝ S} (hT : RegularOperator T) {a c : ℝ} (ha : 0 < a)
    (hc : 0 < c) (hzero : ∀ μ ∈ Set.Icc (-c) c, μ ≠ 0 → eigenspace (T.toPMap ⊤) μ = ⊥)
    (hlevel : ∀ μ ∈ Set.Icc (-c) c, eigenspace (T.toPMap ⊤) (μ + a) = ⊥) :
    eigenCount (T.toPMap ⊤) (Set.Icc 0 a) =
      eigenCount (T.toPMap ⊤) {0} +
        eigenCount ((T - c • LinearMap.id : End ℝ S).toPMap ⊤) (Set.Icc 0 a) := by
  have h1 : spectralSubspace ((T - c • LinearMap.id : End ℝ S).toPMap ⊤) (Set.Icc 0 a) =
      spectralSubspace (T.toPMap ⊤) (Set.Icc c (a + c)) := by
    unfold spectralSubspace
    refine le_antisymm (iSup₂_le fun μ hμ => ?_) (iSup₂_le fun μ hμ => ?_)
    · rw [eigenspace_sub_smul_id]
      exact le_iSup₂_of_le (μ + c) ⟨by linarith [hμ.1], by linarith [hμ.2]⟩ le_rfl
    · refine le_iSup₂_of_le (μ - c) ⟨by linarith [hμ.1], by linarith [hμ.2]⟩ ?_
      rw [eigenspace_sub_smul_id, sub_add_cancel]
  have h2 : spectralSubspace (T.toPMap ⊤) (Set.Icc 0 (a + c)) =
      spectralSubspace (T.toPMap ⊤) (Set.Icc 0 a) :=
    spectralSubspace_eq_of_subset _ (Set.Icc_subset_Icc le_rfl (by linarith)) fun μ hμ hne => by
      have hgt : a < μ := not_le.1 fun hle => hne ⟨hμ.1, hle⟩
      simpa using hlevel (μ - a) ⟨by linarith, by linarith [hμ.2]⟩
  have h3 : spectralSubspace (T.toPMap ⊤) (Set.Icc 0 (a + c)) =
      spectralSubspace (T.toPMap ⊤) ({0} ∪ Set.Icc c (a + c)) := by
    refine spectralSubspace_eq_of_subset _ (Set.union_subset ?_ ?_) fun μ hμ hne => ?_
    · exact Set.singleton_subset_iff.2 ⟨le_rfl, by linarith⟩
    · exact Set.Icc_subset_Icc hc.le le_rfl
    · refine hzero μ ⟨by linarith [hμ.1], ?_⟩ fun h => hne (Or.inl h)
      exact not_lt.1 fun h => hne (Or.inr ⟨h.le, hμ.2⟩)
  have := hT.finiteDimensional_spectralSubspace c (a + c)
  have := hT.finiteDimensional_spectralSubspace 0 0
  have : FiniteDimensional ℝ (spectralSubspace (T.toPMap ⊤) ({0} : Set ℝ)) := by
    rwa [← Set.Icc_self]
  have hu := eigenCount_union (T.toPMap ⊤) (s := {0}) (s' := Set.Icc c (a + c))
    (Set.disjoint_singleton_left.2 fun h => absurd h.1 (not_le.2 hc))
  unfold eigenCount at hu ⊢
  rw [h1, ← h2, h3, hu]

/-- **The flow after a small shift.** -/
theorem eventually_isSpectralFlow_sub_smul {T : ℝ → End ℝ S} {α β : ℝ} (hαβ : α ≤ β)
    (hreg : ∀ t ∈ Set.Icc α β, RegularOperator (T t))
    (hcont : ∀ t ∈ Set.Icc α β, ∀ ε > (0 : ℝ), ∀ᶠ s in 𝓝[Set.Icc α β] t,
      ∀ v, ‖T s v - T t v‖ ≤ ε * (‖v‖ + ‖T t v‖))
    {n : ℤ} (h : IsSpectralFlow (fun t => (T t).toPMap ⊤) α β n) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ),
      IsSpectralFlow (fun t => (T t - c • LinearMap.id : End ℝ S).toPMap ⊤) α β
        (n - ((eigenCount ((T β).toPMap ⊤) {0} : ℤ) - eigenCount ((T α).toPMap ⊤) {0})) := by
  set F : ℝ → ℝ → End ℝ S := fun u t => T t - u • LinearMap.id with hF
  have hregF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc α β, RegularOperator (F u t) :=
    fun u _ t ht => regularOperator_sub_smul_id (hreg t ht) u
  have hcontF : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc α β, ∀ ε > (0 : ℝ),
      ∀ᶠ q : ℝ × ℝ in 𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc α β] (u, t),
        ∀ v, ‖F q.1 q.2 v - F u t v‖ ≤ ε * (‖v‖ + ‖F u t v‖) := by
    intro u hu t ht ε hε
    have h1 : ∀ᶠ q : ℝ × ℝ in 𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc α β] (u, t),
        ∀ v, ‖T q.2 v - T t v‖ ≤ ε / 4 * (‖v‖ + ‖T t v‖) := by
      rw [nhdsWithin_prod_eq]
      exact tendsto_snd.eventually (hcont t ht (ε / 4) (by linarith))
    have h2 : ∀ᶠ q : ℝ × ℝ in 𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc α β] (u, t),
        |q.1 - u| < ε / 4 := by
      refine Eventually.filter_mono nhdsWithin_le_nhds ?_
      have hc : Continuous fun q : ℝ × ℝ => |q.1 - u| := by fun_prop
      exact hc.continuousAt.eventually (Iio_mem_nhds (by simp only [sub_self, abs_zero]; linarith))
    filter_upwards [h1, h2] with q hq hq' v
    have e1 : F q.1 q.2 v - F u t v = (T q.2 v - T t v) - (q.1 - u) • v := by
      simp only [hF, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_smul]
      abel
    have e2 : ‖T t v‖ ≤ ‖F u t v‖ + ‖v‖ := by
      have : T t v = F u t v + u • v := by simp [hF]
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_of_nonneg hu.1]
      exact mul_le_of_le_one_left (norm_nonneg v) hu.2
    rw [e1]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h3 := mul_le_mul_of_nonneg_right hq'.le (norm_nonneg v)
    have h4 := mul_le_mul_of_nonneg_left e2 (show (0 : ℝ) ≤ ε / 4 by linarith)
    nlinarith [hq v, norm_nonneg v, norm_nonneg (F u t v)]
  have key := exists_nhds_eigenspace_eq_bot hregF hcontF (Set.left_mem_Icc.2 zero_le_one)
  choose P U a hU hmem hP ha hgap using key
  obtain ⟨t, ht0, hmono, ⟨k, hk⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hαβ
    (c := fun i => Subtype.val ⁻¹' U i) (fun i => (hU i).preimage continuous_subtype_val)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hmem x⟩)
  choose i hi using hsub
  have htk : (t k : ℝ) = β := by rw [hk k le_rfl]
  have hIcc : ∀ j, Set.Icc (t j : ℝ) (t (j + 1) : ℝ) ⊆ Set.Icc α β := fun j =>
    Set.Icc_subset_Icc (t j).2.1 (t (j + 1)).2.2
  have hgood : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ j, u ∈ P (i j) →
      IsGapLevel (fun s => (F u s).toPMap ⊤) (t j) (t (j + 1)) (a (i j)) := fun u hu j hPu =>
    isGapLevel_of_regularOperator (ha _) (fun s hs => hregF u hu s (hIcc j hs))
      (fun s hs ε hε => by
        have hin : Tendsto (fun r : ℝ => (u, r)) (𝓝[Set.Icc (t j : ℝ) (t (j + 1) : ℝ)] s)
            (𝓝[Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc α β] (u, s)) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            ((by fun_prop : Continuous fun r : ℝ => (u, r)).continuousWithinAt)
            (eventually_mem_nhdsWithin.mono fun r hr => ⟨hu, hIcc j hr⟩)
        exact hin.eventually (hcontF u hu s (hIcc j hs) ε hε))
      fun s hs => hgap _ u ⟨hPu, hu⟩ s
        ⟨hi j (show (⟨s, hIcc j hs⟩ : Set.Icc α β) ∈ Set.Icc (t j) (t (j + 1)) from hs), hIcc j hs⟩
  have h0 : ∀ j, (0 : ℝ) ∈ P (i j) := fun j =>
    mem_of_mem_nhdsWithin (Set.left_mem_Icc.2 zero_le_one) (hP _)
  have hF0 : (fun s => (F 0 s).toPMap ⊤) = fun s => (T s).toPMap ⊤ := by simp [hF]
  have hn : n = ∑ j ∈ Finset.range k,
      ((eigenCount ((T (t (j + 1))).toPMap ⊤) (Set.Icc 0 (a (i j))) : ℤ) -
        eigenCount ((T (t j)).toPMap ⊤) (Set.Icc 0 (a (i j)))) := by
    refine h.unique ⟨k, fun j => (t j : ℝ), fun j => a (i j), by simp [ht0], htk, fun j _ =>
      ⟨hmono j.le_succ, ?_⟩, rfl⟩
    simpa only [← hF0] using hgood 0 (Set.left_mem_Icc.2 zero_le_one) j (h0 j)
  have hbot : ∀ j, eigenspace ((T (t j)).toPMap ⊤) (a (i j)) = ⊥ ∧
      eigenspace ((T (t (j + 1))).toPMap ⊤) (a (i j)) = ⊥ := fun j => by
    have hg := (hgood 0 (Set.left_mem_Icc.2 zero_le_one) j (h0 j)).2
    rw [← congrFun hF0 (t j), ← congrFun hF0 (t (j + 1))]
    exact ⟨(hg _ ⟨le_rfl, hmono j.le_succ⟩).1, (hg _ ⟨hmono j.le_succ, le_rfl⟩).1⟩
  have hzero := (eventually_all_finset (Finset.range (k + 1))).2 fun j _ =>
    (hreg (t j) (t j).2).eventually_forall_eigenspace_eq_bot
  have hlev : ∀ j l, eigenspace ((T (t l)).toPMap ⊤) (a (i j)) = ⊥ →
      ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ μ ∈ Set.Icc (-c) c,
        eigenspace ((T (t l)).toPMap ⊤) (μ + a (i j)) = ⊥ := fun j l hl => by
    refine ((regularOperator_sub_smul_id (hreg (t l) (t l).2)
      (a (i j))).eventually_forall_eigenspace_eq_bot).mono fun c hc μ hμ => ?_
    rcases eq_or_ne μ 0 with rfl | hne
    · rwa [zero_add]
    · rw [← eigenspace_sub_smul_id]
      exact hc μ hμ hne
  have hlevels := (eventually_all_finset (Finset.range k)).2 fun j _ =>
    (hlev j j (hbot j).1).and (hlev j (j + 1) (hbot j).2)
  have hPc : ∀ᶠ c in 𝓝[>] (0 : ℝ), c ∈ Set.Icc (0 : ℝ) 1 ∧ ∀ j ∈ Finset.range k, c ∈ P (i j) := by
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc (0 : ℝ) 1] 0 :=
      nhdsWithin_le_of_mem (Icc_mem_nhdsGT zero_lt_one)
    exact (eventually_mem_nhdsWithin.filter_mono hle).and
      (((eventually_all_finset _).2 fun j _ => hP (i j)).filter_mono hle)
  filter_upwards [hzero, hlevels, hPc, self_mem_nhdsWithin] with c hz hl hPu hc
  have hc0 : (0 : ℝ) < c := hc
  refine ⟨k, fun j => (t j : ℝ), fun j => a (i j), by simp [ht0], htk, fun j hj =>
    ⟨hmono j.le_succ, hgood c hPu.1 j (hPu.2 j (Finset.mem_range.2 hj))⟩, ?_⟩
  rw [hn, ← congrArg (fun s => eigenCount ((T s).toPMap ⊤) {0}) ht0,
    ← congrArg (fun s => eigenCount ((T s).toPMap ⊤) {0}) htk]
  have hstep : ∀ j ∈ Finset.range k,
      ((eigenCount ((T (t (j + 1))).toPMap ⊤) (Set.Icc 0 (a (i j))) : ℤ) -
        eigenCount ((T (t j)).toPMap ⊤) (Set.Icc 0 (a (i j)))) =
      ((eigenCount ((F c (t (j + 1))).toPMap ⊤) (Set.Icc 0 (a (i j))) : ℤ) -
        eigenCount ((F c (t j)).toPMap ⊤) (Set.Icc 0 (a (i j)))) +
      ((eigenCount ((T (t (j + 1))).toPMap ⊤) {0} : ℤ) -
        eigenCount ((T (t j)).toPMap ⊤) {0}) := fun j hj => by
    have hj' := Finset.mem_range.1 hj
    rw [eigenCount_sub_smul_id_Icc (hreg _ (t (j + 1)).2) (ha _) hc0
        (hz (j + 1) (Finset.mem_range.2 (by omega))) (hl j hj).2,
      eigenCount_sub_smul_id_Icc (hreg _ (t j).2) (ha _) hc0
        (hz j (Finset.mem_range.2 (by omega))) (hl j hj).1]
    push_cast
    ring
  rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
    Finset.sum_range_sub (fun j => (eigenCount ((T (t j)).toPMap ⊤) {0} : ℤ)) k]
  ring_nf
  rfl

end FarTopology.InstantonClosed

end
