/-
Chains of limit paths and convergence to a broken trajectory.
-/
import Canon.Lemmas.FloerAnalysis.CPT.Breaking
import Canon.Published2.BrokenTrajectory

/-!
# Chains of limit paths are broken trajectories

The proofs about compactness follow a sequence of paths up to its last translation and a bounded
time beyond it; what happens later is not recorded in their chains.  So a chain is a broken
trajectory to which the paths converge officially, on suitable intervals without a lower end.
The chains of the proofs also keep account of the energy and of a family that contains the limits.

## Main results

* `Published2.Links.BrokenTrajectory.isChain_iff`: the energies and the family are conditions apart.
* `Published2.Links.BrokenTrajectory.isChain_iff_convergesToBroken`: for given times the other
  conditions are the official convergence to a broken trajectory with these times.
* `Published2.Links.BrokenTrajectory.exists_isChain_iff`: such times exist exactly when the paths
  converge to the broken trajectory.
-/

open Filter Set Topology FloerAnalysis

namespace Published2.Links.BrokenTrajectory

/-- Functions converge locally uniformly to a continuous function if and only if their values at
points that converge to `x` converge to the value at `x`. -/
theorem tendstoLocallyUniformly_and_continuous_iff {ι α β : Type*} [TopologicalSpace α]
    [UniformSpace β] {p : Filter ι} [p.NeBot] {F : ι → α → β} {f : α → β} :
    TendstoLocallyUniformly F f p ∧ Continuous f ↔
      ∀ x, Tendsto (fun q : ι × α => F q.1 q.2) (p ×ˢ 𝓝 x) (𝓝 (f x)) := by
  refine ⟨fun h x => ((h.2.tendsto x).comp tendsto_snd).congr_uniformity
    (tendstoLocallyUniformly_iff_forall_tendsto.1 h.1 x), fun h => ?_⟩
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x =>
    (closed_nhds_basis (f x)).tendsto_right_iff.2 fun C hC => by
      obtain ⟨_, h1, _, h2, h3⟩ := eventually_prod_iff.1 ((h x).eventually hC.1)
      filter_upwards [h2] with y hy
      refine hC.2.mem_of_tendsto ((h y).comp (tendsto_id.prodMk (tendsto_const_pure.mono_right
        (pure_le_nhds y)))) (h1.mono fun n hn => h3 hn hy)
  exact ⟨tendstoLocallyUniformly_iff_forall_tendsto.2 fun x => (((hf.tendsto x).comp
    tendsto_snd).prodMk_nhds (h x)).mono_right (nhds_le_uniformity (f x)), hf⟩

/-- Countably many properties of the large numbers hold together for a sequence of indices that
goes to infinity. -/
theorem exists_tendsto_atTop {Q : ℕ → ℕ → Prop} (h : ∀ N, ∀ᶠ n in atTop, Q N n) :
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧ ∀ᶠ n in atTop, Q (s n) n := by
  classical
  refine ⟨fun n => Nat.findGreatest (fun N => Q N n) n, tendsto_atTop.2 fun N => ?_, ?_⟩
  · filter_upwards [h N, eventually_ge_atTop N] with n hn hN using Nat.le_findGreatest hN hn
  · filter_upwards [h 0] with n hn using Nat.findGreatest_spec (P := fun N => Q N n) n.zero_le hn

/-- Along an ultrafilter a sequence of real numbers is bounded or goes to plus or minus
infinity. -/
theorem bounded_or_tendsto {α : Type*} (l : Ultrafilter α) (a : α → ℝ) :
    (∃ R, ∀ᶠ n in l, |a n| ≤ R) ∨ Tendsto a l atTop ∨ Tendsto a l atBot := by
  by_contra! h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : ∀ R, ∀ᶠ n in l, R < |a n| := fun R => by
    simpa only [Ultrafilter.frequently_iff_eventually, not_eventually, not_le] using h1 R
  obtain h5 | h5 := l.em fun n => 0 ≤ a n
  · refine h2 (tendsto_atTop.2 fun R => ?_)
    filter_upwards [h4 R, h5] with n hn hn' using by rw [abs_of_nonneg hn'] at hn; exact hn.le
  · refine h3 (tendsto_atBot.2 fun R => ?_)
    filter_upwards [h4 (-R), h5] with n hn hn'
    rw [abs_of_neg (not_le.1 hn')] at hn
    linarith

variable {P : Type*} [MetricSpace P] {γ : ℕ → ℝ → P} {m : ℕ} {g : ℕ → P} {v : ℕ → ℝ → P}

/-- A chain with energies and a family of limits is a chain without them whose limits belong to the
family and keep their energy. -/
theorem isChain_iff {E : ℕ → ℝ → ℝ → ℝ} {N : Set (ℝ → P)} {F : (ℝ → P) → ℝ → ℝ → ℝ}
    {τ : ℕ → ℕ → ℝ} :
    IsChain γ E N F m g τ v ↔ IsChain γ 0 univ 0 m g τ v ∧ (∀ i < m, v i ∈ N) ∧
      ∀ i < m, ∀ a b c, a ≤ b → c < F (v i) a b →
        ∀ᶠ n in atTop, c < E n (τ i n + a) (τ i n + b) :=
  ⟨fun h => ⟨⟨h.gap, h.tendsto, fun _ _ => mem_univ _, h.tendsto_atBot, h.tendsto_atTop,
    h.ne_const, fun _ _ _ _ _ _ hc => .of_forall fun _ => hc, h.near⟩, h.mem, h.energy_lt⟩,
    fun ⟨h, h1, h2⟩ => ⟨h.gap, h.tendsto, h1, h.tendsto_atBot, h.tendsto_atTop, h.ne_const, h2,
      h.near⟩⟩

/-- The paths of a chain stay near its last point on some intervals without an upper bound for the
time after the last translation. -/
theorem exists_isLowerSet {τ : ℕ → ℕ → ℝ} (h : IsChain γ 0 univ 0 m g τ v) :
    ∃ I : ℕ → Set ℝ, (∀ n, IsLowerSet (I n)) ∧
      (∀ i < m, ∀ T, ∀ᶠ n in atTop, Icc (τ i n - T) (τ i n + T) ⊆ I n) ∧
      ∀ ε > 0, ∃ T, ∀ᶠ n in atTop, ∀ t ∈ I n, (∀ i < m, τ i n + T ≤ t) →
        dist (γ n t) (g m) ≤ ε := by
  obtain _ | k := m
  · exact ⟨fun _ => ∅, fun _ => isLowerSet_empty, by simp, fun ε _ => ⟨0, by simp⟩⟩
  obtain ⟨s, hs, hs'⟩ := exists_tendsto_atTop (Q := fun N n => ∀ t ∈ Icc (-(N : ℝ)) N,
    dist (v k t) (γ n (τ k n + t)) < 1 / (N + 1)) fun N =>
      Metric.tendstoUniformlyOn_iff.1 ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        isCompact_Icc).1 ((h.tendsto k k.lt_succ_self).tendstoLocallyUniformlyOn)) _
          Nat.one_div_pos_of_nat
  refine ⟨fun n => Iic (τ k n + s n), fun n => isLowerSet_Iic _, fun i hi T => ?_, fun ε hε => ?_⟩
  · have hT : ∀ᶠ n in atTop, τ i n + T ≤ τ k n + s n := by
      obtain rfl | hik := (Nat.lt_succ_iff.1 hi).eq_or_lt
      · filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).comp hs |>.eventually_ge_atTop T]
          with n hn using add_le_add_right hn _
      · filter_upwards [h.eventually_add_le hik k.lt_succ_self T] with n hn
        exact hn.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact hT.mono fun n hn t ht => ht.2.trans hn
  · obtain ⟨T, hT⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (h.tendsto_atTop k k.lt_succ_self)
      (ε / 2) (half_pos hε))
    refine ⟨max T 0, ?_⟩
    filter_upwards [hs', (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hs |>.eventually
      (gt_mem_nhds (half_pos hε))] with n hn hn' t ht hi
    have hk := hi k k.lt_succ_self
    have h0 := le_max_right T 0
    have h1 := hn (t - τ k n) ⟨by linarith [(s n).cast_nonneg (α := ℝ)], by
      linarith [mem_Iic.1 ht]⟩
    have h2 := hT (t - τ k n) (by linarith [le_max_left T 0])
    rw [add_sub_cancel, dist_comm] at h1
    exact (dist_triangle _ _ _).trans (by linarith [h1.trans hn'])

/-- Times at which the paths come near the components of a broken trajectory, in order and with
growing distances, stay at a bounded distance from the times of the convergence. -/
theorem eventually_abs_sub_le {I : ℕ → Set ℝ} {τ σ : Fin m → ℕ → ℝ}
    (h1 : ∀ i j, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop)
    (h2 : ∀ i t, Tendsto (fun n => γ n (t + τ i n)) atTop (𝓝 (v i t)))
    (h3 : ∀ i T, ∀ᶠ n in atTop, T + τ i n ∈ I n) (hv : ∀ i : Fin m, ∃ s t, v i s ≠ v i t)
    (h4 : ∀ i j, i < j → Tendsto (fun n => σ j n - σ i n) atTop atTop)
    (h5 : ∀ i : Fin (m + 1), ∀ U ∈ 𝓝 (g i), ∃ T, ∀ᶠ n in atTop, ∀ t ∈ I n,
      (∀ j : Fin m, j.castSucc < i → σ j n + T ≤ t) →
        (∀ j : Fin m, i ≤ j.castSucc → t ≤ σ j n - T) → γ n t ∈ U) (i : Fin m) :
    ∃ R, ∀ᶠ n in atTop, |τ i n - σ i n| ≤ R := by
  have key : ∀ l : Ultrafilter ℕ, (l : Filter ℕ) ≤ atTop → ∀ i, ∃ R, ∀ᶠ n in l,
      |τ i n - σ i n| ≤ R := by
    intro l hl
    have h6 : ∀ i, ∃ j R, ∀ᶠ n in l, |τ i n - σ j n| ≤ R := by
      by_contra h
      simp only [not_forall, not_exists] at h
      obtain ⟨i, hi⟩ := h
      have h7 := fun j => (bounded_or_tendsto l fun n => τ i n - σ j n).resolve_left
        fun ⟨R, hR⟩ => hi j R hR
      obtain ⟨c, hc, hc'⟩ : ∃ c : Fin (m + 1),
          (∀ j : Fin m, j.castSucc < c → Tendsto (fun n => τ i n - σ j n) l atTop) ∧
          ∀ j : Fin m, c ≤ j.castSucc → Tendsto (fun n => τ i n - σ j n) l atBot := by
        obtain ⟨c, hc, hc'⟩ := wellFounded_lt.has_min {c : Fin (m + 1) | ∀ j : Fin m,
          c ≤ j.castSucc → Tendsto (fun n => τ i n - σ j n) l atBot}
            ⟨Fin.last m, fun j hj => absurd hj j.castSucc_lt_last.not_ge⟩
        refine ⟨c, fun j hj => ?_, hc⟩
        by_contra hj'
        refine hc' j.castSucc (fun k hk => (h7 k).resolve_left fun hk' => hj' ?_) hj
        obtain rfl | hk := (Fin.castSucc_le_castSucc_iff.1 hk).eq_or_lt
        · exact hk'
        · simpa using hk'.atTop_add_atTop ((h4 j k hk).mono_left hl)
      obtain ⟨s, t, hst⟩ := hv i
      refine hst ?_
      have h8 : ∀ t, v i t = g c := fun t => by
        refine tendsto_nhds_unique ((h2 i t).mono_left hl) (tendsto_def.2 fun U hU => ?_)
        obtain ⟨T, hT⟩ := h5 c U hU
        have h9 : ∀ᶠ n in l, ∀ j : Fin m, j.castSucc < c → σ j n + T ≤ t + τ i n :=
          eventually_all.2 fun j => by
            by_cases hj : j.castSucc < c
            · filter_upwards [(hc j hj).eventually_ge_atTop (T - t)] with n hn _
              linarith
            · exact .of_forall fun n h => absurd h hj
        have h10 : ∀ᶠ n in l, ∀ j : Fin m, c ≤ j.castSucc → t + τ i n ≤ σ j n - T :=
          eventually_all.2 fun j => by
            by_cases hj : c ≤ j.castSucc
            · filter_upwards [(hc' j hj).eventually_le_atBot (-T - t)] with n hn _
              linarith
            · exact .of_forall fun n h => absurd h hj
        filter_upwards [hl hT, hl (h3 i t), h9, h10] with n hn hn3 hn9 hn10
          using hn _ hn3 hn9 hn10
      rw [h8, h8]
    choose f R hR using h6
    have hf : StrictMono f := fun i j hij => by
      by_contra! h
      have h7 : ∀ᶠ n in l, σ (f j) n ≤ σ (f i) n := by
        obtain h | h := h.eq_or_lt
        · simp [h]
        · filter_upwards [hl ((h4 _ _ h).eventually_ge_atTop 0)] with n hn using sub_nonneg.1 hn
      obtain ⟨n, hn, hn', hn1, hn2⟩ := (h7.and ((((h1 i j hij).mono_left hl).eventually_gt_atTop
        (R i + R j)).and ((hR i).and (hR j)))).exists
      rw [abs_le] at hn1 hn2
      linarith
    exact fun i => ⟨R i, by simpa [hf.eq_id] using hR i⟩
  by_contra! h
  have h6 : ∀ N : ℕ, ∃ n ≥ N, (N : ℝ) < |τ i n - σ i n| := fun N => by
    simpa using frequently_atTop.1 (by simpa using h N) N
  choose φ hφ hφ' using h6
  have hφ1 : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨R, hR⟩ := key (Ultrafilter.of (map φ atTop)) ((Ultrafilter.of_le _).trans hφ1) i
  obtain ⟨N, hN⟩ := exists_nat_ge R
  have h7 : ∀ᶠ n in Ultrafilter.of (map φ atTop), R < |τ i n - σ i n| :=
    Ultrafilter.of_le _ (eventually_map.2 ((eventually_ge_atTop N).mono fun k hk =>
      hN.trans_lt ((Nat.cast_le.2 hk).trans_lt (hφ' k))))
  obtain ⟨n, hn, hn'⟩ := (hR.and h7).exists
  exact hn.not_gt hn'

/-- **Chains with given times.** The paths form a chain with the times `τ` and continuous limits
exactly when they converge to the broken trajectory of these limits, in the official sense, on some
intervals without a lower end, and `τ` are times of this convergence: they lie in the intervals,
away from the ends, they move apart, and the paths shifted by them converge to the limits. -/
theorem isChain_iff_convergesToBroken {τ : ℕ → ℕ → ℝ} :
    IsChain γ 0 univ 0 m g τ v ∧ (∀ i < m, Continuous (v i)) ↔
      (∀ i j : Fin m, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop) ∧
      (∀ (i : Fin m) t, Tendsto (fun p : ℕ × ℝ => γ p.1 (p.2 + τ i p.1)) (atTop ×ˢ 𝓝 t)
        (𝓝 (v i t))) ∧
      ∃ I : ℕ → Set ℝ, (∀ n, IsLowerSet (I n)) ∧
        (∀ (i : Fin m) T, ∀ᶠ n in atTop, T + τ i n ∈ I n) ∧
        Published2.BrokenTrajectory.ConvergesToBroken I γ (fun i : Fin (m + 1) => g i)
          fun i : Fin m => v i := by
  constructor
  · rintro ⟨h, hv⟩
    obtain ⟨I, hI, h1, h2⟩ := exists_isLowerSet h
    have h3 : ∀ i j : Fin m, i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop :=
      fun i j hij => tendsto_atTop.2 fun R => (h.eventually_add_le hij j.2 R).mono fun n hn => by
        linarith
    have h4 : ∀ (i : Fin m) t, Tendsto (fun p : ℕ × ℝ => γ p.1 (p.2 + τ i p.1)) (atTop ×ˢ 𝓝 t)
        (𝓝 (v i t)) := fun i t => by
      simpa only [add_comm] using tendstoLocallyUniformly_and_continuous_iff.1
        ⟨h.tendsto i i.2, hv i i.2⟩ t
    refine ⟨h3, h4, I, hI, fun i T => (h1 i i.2 |T|).mono fun n hn => hn ⟨?_, ?_⟩,
      fun n => (hI n).ordConnected, fun i => ⟨?_, h.tendsto_atBot i i.2, h.tendsto_atTop i i.2⟩,
      fun i => τ i, h3, fun i => h1 i i.2, h4, fun i U hU => ?_⟩
    · linarith [neg_abs_le T]
    · linarith [le_abs_self T]
    · obtain ⟨t, ht⟩ := h.ne_const i i.2
      by_contra! hc
      exact ht (tendsto_nhds_unique ((tendsto_const_nhds (x := v i t)).congr fun s => hc t s)
        (h.tendsto_atBot i i.2))
    · obtain ⟨ε, hε, hU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
      obtain hi | hi := (Nat.lt_succ_iff.1 i.2).lt_or_eq
      · obtain ⟨T, hT⟩ := h.near i hi ε hε
        exact ⟨T, hT.mono fun n hn t _ hl hr => hU (hn t (fun j hj => hl ⟨j, hj.trans hi⟩ hj)
          (hr ⟨i, hi⟩ le_rfl))⟩
      · obtain ⟨T, hT⟩ := h2 ε hε
        refine ⟨T, hT.mono fun n hn t ht hl _ => hU ?_⟩
        simpa only [Metric.mem_closedBall, hi] using hn t ht fun j hj =>
          hl ⟨j, hj⟩ (hj.trans_eq hi.symm)
  · rintro ⟨h1, h2, I, hI, h3, -, h4, σ, h5, -, -, h6⟩
    have h7 : ∀ i : Fin m, TendstoLocallyUniformly (fun n t => γ n (τ i n + t)) (v i) atTop ∧
        Continuous (v i) := fun i => tendstoLocallyUniformly_and_continuous_iff.2 fun t => by
      simpa only [add_comm] using h2 i t
    have h8 := eventually_abs_sub_le (τ := fun i => τ i) h1
      (fun i t => (h2 i t).comp (tendsto_id.prodMk tendsto_const_nhds)) h3 (fun i => (h4 i).1) h5 h6
    choose R hR using h8
    obtain ⟨B, hB⟩ := (finite_range R).bddAbove
    have h9 : ∀ᶠ n in atTop, ∀ i : Fin m, |τ i n - σ i n| ≤ B :=
      eventually_all.2 fun i => (hR i).mono fun n hn => hn.trans (hB (mem_range_self i))
    refine ⟨⟨fun i hi => h1 ⟨i, i.lt_succ_self.trans hi⟩ ⟨i + 1, hi⟩ i.lt_succ_self,
      fun i hi => (h7 ⟨i, hi⟩).1, fun _ _ => mem_univ _, fun i hi => (h4 ⟨i, hi⟩).2.1,
      fun i hi => (h4 ⟨i, hi⟩).2.2, fun i hi => ?_, fun _ _ _ _ _ _ hc => .of_forall fun _ => hc,
      fun j hj ε hε => ?_⟩, fun i hi => (h7 ⟨i, hi⟩).2⟩
    · obtain ⟨a, b, hab⟩ := (h4 ⟨i, hi⟩).1
      by_contra! hc
      exact hab ((hc a).trans (hc b).symm)
    · obtain ⟨T, hT⟩ := h6 ⟨j, hj.trans m.lt_succ_self⟩ _ (Metric.closedBall_mem_nhds _ hε)
      have h10 : ∀ᶠ n in atTop, ∀ i : Fin m, j ≤ i → σ ⟨j, hj⟩ n ≤ σ i n :=
        eventually_all.2 fun i => by
          obtain hi | rfl | hi := lt_trichotomy (i : ℕ) j
          · exact .of_forall fun n h => absurd hi h.not_gt
          · exact .of_forall fun n _ => le_rfl
          · exact ((h5 ⟨j, hj⟩ i hi).eventually_ge_atTop 0).mono fun n hn _ => sub_nonneg.1 hn
      refine ⟨T + B, ?_⟩
      filter_upwards [hT, h9, h10, h3 ⟨j, hj⟩ (-(T + B))] with n hn hn9 hn10 hn3 t hl hr
      refine hn t (hI n (by linarith) hn3) (fun i hi => ?_) fun i hi => ?_
      · linarith [hl i hi, neg_abs_le (τ i n - σ i n), hn9 i]
      · linarith [hn10 i hi, le_abs_self (τ j n - σ ⟨j, hj⟩ n), hn9 ⟨j, hj⟩]

/-- The chains with continuous limits are the broken trajectories to which the paths converge on
some intervals without a lower end. -/
theorem exists_isChain_iff :
    (∃ τ, IsChain γ 0 univ 0 m g τ v) ∧ (∀ i < m, Continuous (v i)) ↔
      ∃ I : ℕ → Set ℝ, (∀ n, IsLowerSet (I n)) ∧
        Published2.BrokenTrajectory.ConvergesToBroken I γ (fun i : Fin (m + 1) => g i)
          fun i : Fin m => v i := by
  refine ⟨fun ⟨⟨τ, h⟩, hv⟩ => ?_, fun ⟨I, hI, h⟩ => ?_⟩
  · obtain ⟨-, -, I, hI, -, h'⟩ := isChain_iff_convergesToBroken.1 ⟨h, hv⟩
    exact ⟨I, hI, h'⟩
  · obtain ⟨-, -, τ, h1, h2, h3, -⟩ := id h
    have h4 := (isChain_iff_convergesToBroken
      (τ := fun i n => if hi : i < m then τ ⟨i, hi⟩ n else 0)).2 ⟨by simpa using h1,
        by simpa using h3, I, hI, fun i T => (h2 i |T|).mono fun n hn => hn ?_, h⟩
    · exact ⟨⟨_, h4.1⟩, h4.2⟩
    · simp only [i.2, dif_pos, Fin.eta, mem_Icc]
      constructor <;> linarith [neg_abs_le T, le_abs_self T]

end Published2.Links.BrokenTrajectory
