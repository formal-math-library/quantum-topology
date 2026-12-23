/-
Sequences of smooth sections with summable differences.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.SmoothLimits

/-!
# Cauchy sequences of smooth sections

Smooth sections of a metric bundle whose successive differences have, near every point, summable
bounds on their derivatives of all orders converge with all derivatives to a smooth section.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_tendstoSmoothlyAt`.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F : MetricBundle T V} {u : ℕ → M → V}

omit [I.Boundaryless] in
private theorem orderSize_sub_comm_le {f g : M → V} (hf : F.IsSmooth f) (hg : F.IsSmooth g) (m : ℕ)
    (x : M) : F.orderSize m (fun y => f y - g y) x ≤ F.orderSize m (fun y => g y - f y) x := by
  have h : IsParallel F F (-LinearMap.id) :=
    ⟨fun _ v => map_neg (F.turn _ _) v, fun _ i v => map_neg (F.form _ i _) v⟩
  simpa using h.orderSize_le (fun v => (norm_neg v).le) m (hg.sub hf) x

/-- **Sequences with summable differences** converge with all derivatives. -/
theorem exists_tendstoSmoothlyAt (hu : ∀ i, F.IsSmooth (u i)) {C : ℕ → ℕ → ℝ≥0}
    (hC : ∀ m, ∑' i, (C m i : ℝ≥0∞) ≠ ⊤)
    (h : ∀ m, ∀ x, ∃ O ∈ 𝓝 x, ∀ᶠ i in atTop, ∀ y ∈ O,
      F.orderSize m (fun z => u (i + 1) z - u i z) y ≤ C m i) :
    ∃ v, F.IsSmooth v ∧ ∀ x, F.TendstoSmoothlyAt atTop u v x := by
  have h1 (m : ℕ) (K : Set M) (hK : IsCompact K) (ε : ℝ≥0∞) (hε : 0 < ε) :
      ∃ N, ∀ i ≥ N, ∀ j ≥ i, ∀ x ∈ K, F.orderSize m (fun y => u j y - u i y) x ≤ ε := by
    have h2 : ∀ᶠ i in atTop, ∀ x ∈ K, F.orderSize m (fun z => u (i + 1) z - u i z) x ≤ C m i := by
      refine hK.induction_on (p := fun K => ∀ᶠ i in atTop, ∀ x ∈ K,
        F.orderSize m (fun z => u (i + 1) z - u i z) x ≤ C m i)
        (Eventually.of_forall fun _ _ h => h.elim)
        (fun s t hst ht => ht.mono fun i hi y hy => hi y (hst hy))
        (fun s t hs ht => by
          filter_upwards [hs, ht] with i hi hi' y hy
          exact hy.elim (hi y) (hi' y)) fun x _ => ?_
      obtain ⟨O, hO, h2⟩ := h m x
      exact ⟨O, mem_nhdsWithin_of_mem_nhds hO, h2⟩
    obtain ⟨N, hN⟩ := (h2.and (ENNReal.tendsto_nhds_zero.1
      (ENNReal.tendsto_sum_nat_add _ (hC m)) ε hε)).exists_forall_of_atTop
    refine ⟨N, fun i hi j hj x hx => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
    have h3 := orderSize_sum_le m (Finset.range j) (u := fun l z => u (i + l + 1) z - u (i + l) z)
      (fun l => (hu _).sub (hu _)) x
    have h4 (z : M) : ∑ l ∈ Finset.range j, (u (i + l + 1) z - u (i + l) z) = u (i + j) z - u i z :=
      Finset.sum_range_sub (fun l => u (i + l) z) j
    simp only [h4] at h3
    refine h3.trans (le_trans ?_ (hN i hi).2)
    refine le_trans (Finset.sum_le_sum fun l _ => ?_) (ENNReal.sum_le_tsum (Finset.range j))
    rw [Nat.add_comm l]
    exact (hN _ (hi.trans (Nat.le_add_right i l))).1 x hx
  obtain ⟨v, hv, h2⟩ := exists_tendsto_orderSize hu h1
  refine ⟨v, hv, fun x => (convergesSmoothly_iff isOpen_univ (fun i y _ => (hu i).isSmoothAt y)
    fun y _ => hv.isSmoothAt y).1 (fun m K _ hK ε hε => ?_) x (mem_univ x)⟩
  obtain ⟨N, hN⟩ := h1 m K hK (ε / 2) (ENNReal.half_pos hε.ne')
  filter_upwards [eventually_ge_atTop N] with i hi x hx
  obtain ⟨j, hj, hij⟩ := ((ENNReal.tendsto_nhds_zero.1 (h2 m x) _
    (ENNReal.half_pos hε.ne')).and (eventually_ge_atTop i)).exists
  refine (orderSize_sub_comm_le (hu i) hv m x).trans ?_
  have h3 := orderSize_add_le m (hv.sub (hu j)) ((hu j).sub (hu i)) x
  simp only [sub_add_sub_cancel] at h3
  exact (h3.trans (add_le_add hj (hN i hi j hij x hx))).trans_eq (ENNReal.add_halves ε)

end FurtherProofs.InstantonKnot.MetricBundle
