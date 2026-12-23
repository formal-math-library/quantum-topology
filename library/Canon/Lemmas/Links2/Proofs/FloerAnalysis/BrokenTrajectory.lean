/-
Chains of paths and broken trajectories.
-/
import Canon.Lemmas.FloerAnalysis.TRI.CornerModel
import Canon.Published2.BrokenTrajectory

/-!
# Chains of paths and broken trajectories

The proofs on holomorphic polygons say how half paths `γ n`, given after the times `a n`, break.
They form a chain, `FloerAnalysis.CornerBreaking.Chain`, or break once,
`FloerAnalysis.CornerBreaking.IsSingleBreak`.  This is the official convergence to a broken
trajectory, `Published2.BrokenTrajectory.ConvergesToBroken`, of the paths from a later time on.  The
official notion asks the paths to be near the first point from the start of their intervals, that of
the proofs only long after it.  So the start has to move away from `a n`, but slowly enough to stay
long before the first break; for all such starts the two agree.

## Main results

* `Published2.Links.BrokenTrajectory.chain_iff`: chains.
* `Published2.Links.BrokenTrajectory.exists_isSingleBreak_iff`: single breaks.
-/

open Filter Set Topology FloerAnalysis.CornerBreaking

namespace Published2.Links.BrokenTrajectory

variable {P : Type*} [MetricSpace P] {Line : (ℝ → P) → Prop} {γ : ℕ → ℝ → P} {a : ℕ → ℝ} {k : ℕ}

/-- After the times `a n` the paths `γ n` break at the times `τ i n` into the components `w i`
through the points `G i`. -/
structure BreaksAt (γ : ℕ → ℝ → P) (a : ℕ → ℝ) (G : Fin (k + 1) → P) (w : Fin k → ℝ → P)
    (τ : Fin k → ℕ → ℝ) : Prop where
  ends (i : Fin k) : (∃ s t, w i s ≠ w i t) ∧ Tendsto (w i) atBot (𝓝 (G i.castSucc)) ∧
    Tendsto (w i) atTop (𝓝 (G i.succ))
  start (i : Fin k) : Tendsto (fun n => τ i n - a n) atTop atTop
  apart (i j : Fin k) : i < j → Tendsto (fun n => τ j n - τ i n) atTop atTop
  limit (i : Fin k) : TranslatesTo γ (τ i) (w i)
  gap (i : Fin (k + 1)) (δ : ℝ) : 0 < δ → ∃ L, ∀ᶠ n in atTop, ∀ t, a n + L ≤ t →
    (∀ j : Fin k, j.castSucc < i → τ j n + L ≤ t) → (∀ j : Fin k, i ≤ j.castSucc → t ≤ τ j n - L) →
      dist (γ n t) (G i) ≤ δ

/-- A path that leaves its limit at `-∞` is not constant, and conversely. -/
theorem exists_ne_iff {v : ℝ → P} {g : P} (h : Tendsto v atBot (𝓝 g)) :
    (∃ t, v t ≠ g) ↔ ∃ s t, v s ≠ v t := by
  constructor
  · rintro ⟨t, ht⟩
    by_contra! hc
    exact ht (tendsto_nhds_unique (tendsto_const_nhds.congr fun s => hc t s) h)
  · rintro ⟨s, t, hst⟩
    by_contra! hc
    exact hst ((hc s).trans (hc t).symm)

/-- A chain in the sense of the proofs is a sequence of paths that break at times. -/
theorem chain_iff_breaksAt {g g' : P} : Chain Line γ a g g' ↔
    ∃ (k : ℕ) (G : Fin (k + 1) → P) (w : Fin k → ℝ → P) (τ : Fin k → ℕ → ℝ), G 0 = g ∧
      G (Fin.last k) = g' ∧ (∀ i, Line (w i)) ∧ BreaksAt γ a G w τ := by
  constructor
  · intro h
    induction h with
    | @nil a g h =>
      refine ⟨0, fun _ => g, nofun, nofun, rfl, rfl, nofun, nofun, nofun, nofun, nofun,
        fun i δ hδ => ?_⟩
      obtain ⟨L, hL⟩ := h δ hδ
      exact ⟨L, hL.mono fun n hn t ht _ _ => hn t ht⟩
    | @cons a τ g g₁ g' v hτ hv hne hbot htop hlim h hrest ih =>
      obtain ⟨k, G, w, σ, rfl, rfl, hw, hB⟩ := ih
      have h₁ (i : Fin k) : Tendsto (fun n => σ i n - a n) atTop atTop :=
        ((hB.start i).atTop_add_atTop hτ).congr fun n => by ring
      refine ⟨k + 1, Fin.cons g G, Fin.cons v w, Fin.cons τ σ, rfl, rfl, Fin.cases hv hw,
        { ends := Fin.cases ⟨(exists_ne_iff hbot).1 hne, hbot, htop⟩ hB.ends
          start := Fin.cases hτ h₁
          apart := Fin.cases (Fin.cases (fun h => absurd h (lt_irrefl _)) fun j _ => hB.start j)
            fun i => Fin.cases (fun h => absurd h (Fin.not_lt_zero _)) fun j hij =>
              hB.apart i j (Fin.succ_lt_succ_iff.1 hij)
          limit := Fin.cases hlim hB.limit
          gap := Fin.cases (fun δ hδ => ?_) fun i δ hδ => ?_ }⟩
      · obtain ⟨L, hL⟩ := h δ hδ
        exact ⟨L, hL.mono fun n hn t h₁ _ h₂ => hn t h₁ (h₂ 0 le_rfl)⟩
      · obtain ⟨L, hL⟩ := hB.gap i δ hδ
        exact ⟨L, hL.mono fun n hn t _ h₁ h₂ => hn t (h₁ 0 (Fin.succ_pos i))
          (fun j hj => h₁ j.succ (Fin.succ_lt_succ_iff.2 hj))
          fun j hj => h₂ j.succ (Fin.succ_le_succ_iff.2 hj)⟩
  · rintro ⟨k, G, w, τ, rfl, rfl, hw, hB⟩
    induction k generalizing a with
    | zero =>
      refine .nil fun δ hδ => ?_
      obtain ⟨L, hL⟩ := hB.gap 0 δ hδ
      exact ⟨L, hL.mono fun n hn t ht => hn t ht nofun nofun⟩
    | succ k ih =>
      refine .cons (g₁ := G 1) (hB.start 0) (hw 0) ((exists_ne_iff (hB.ends 0).2.1).2 (hB.ends 0).1)
        (hB.ends 0).2.1 (hB.ends 0).2.2 (hB.limit 0) (fun δ hδ => ?_)
        (ih (a := τ 0) (fun i => G i.succ) (fun i => w i.succ) (fun i => τ i.succ)
          (fun i => hw i.succ) ?_)
      · obtain ⟨L, hL⟩ := hB.gap 0 δ hδ
        have hτ : ∀ᶠ n in atTop, ∀ j : Fin (k + 1), τ 0 n ≤ τ j n :=
          eventually_all.2 (Fin.cases (.of_forall fun _ => le_rfl) fun j =>
            ((hB.apart 0 j.succ (Fin.succ_pos j)).eventually_ge_atTop 0).mono fun n hn => by
              linarith)
        refine ⟨L, ?_⟩
        filter_upwards [hL, hτ] with n hn hn' t h₁ h₂
        exact hn t h₁ (fun j hj => absurd hj (Fin.not_lt_zero _)) fun j _ => by linarith [hn' j]
      · refine ⟨fun i => hB.ends i.succ, fun i => hB.apart 0 i.succ (Fin.succ_pos i),
          fun i j hij => hB.apart _ _ (Fin.succ_lt_succ_iff.2 hij), fun i => hB.limit i.succ,
          fun i δ hδ => ?_⟩
        obtain ⟨L, hL⟩ := hB.gap i.succ δ hδ
        refine ⟨L, ?_⟩
        filter_upwards [hL, (hB.start 0).eventually_ge_atTop 0] with n hn hn' t h₁ h₂ h₃
        exact hn t (by linarith) (Fin.cases (fun _ => h₁) fun j hj =>
          h₂ j (Fin.succ_lt_succ_iff.1 hj)) (Fin.cases (fun h => absurd (Fin.succ_pos i) h.not_gt)
            fun j hj => h₃ j (Fin.succ_le_succ_iff.1 hj))

/-- The two forms of the convergence of translates agree when the limit is continuous. -/
theorem translatesTo_iff {τ : ℕ → ℝ} {v : ℝ → P} :
    (∀ t, Tendsto (fun p : ℕ × ℝ => γ p.1 (p.2 + τ p.1)) (atTop ×ˢ 𝓝 t) (𝓝 (v t))) ↔
      Continuous v ∧ TranslatesTo γ τ v := by
  have h₀ : TranslatesTo γ τ v ↔ TendstoLocallyUniformly (fun n t => γ n (t + τ n)) v atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    constructor
    · intro h K hK
      obtain ⟨L, hL⟩ := hK.isBounded.subset_closedBall 0
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      filter_upwards [h L (ε / 2) (half_pos hε)] with n hn t ht
      have := abs_le.1 ((Real.norm_eq_abs t).symm.trans_le (mem_closedBall_zero_iff.1 (hL ht)))
      rw [dist_comm, add_comm]
      exact (hn t this).trans_lt (half_lt_self hε)
    · intro h L δ hδ
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h _ isCompact_Icc) δ hδ] with n hn t ht
      rw [dist_comm, add_comm]
      exact (hn t ht).le
  rw [h₀, tendstoLocallyUniformly_iff_forall_tendsto]
  refine ⟨fun h => ?_, fun h t => ((h.1.tendsto t).comp tendsto_snd).congr_uniformity (h.2 t)⟩
  have hv : Continuous v := continuous_iff_continuousAt.2 fun t => by
    refine (closed_nhds_basis (v t)).tendsto_right_iff.2 fun U hU => ?_
    obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (h t hU.1)
    filter_upwards [hq] with s hs
    refine hU.2.mem_of_tendsto ((h s).comp (tendsto_id.prodMk tendsto_const_nhds)) ?_
    exact hp.mono fun n hn => hpq hn hs
  exact ⟨hv, fun t => (((hv.tendsto t).comp tendsto_snd).prodMk_nhds (h t)).mono_right
    (nhds_le_uniformity _)⟩

/-- The paths break after the times `a n` exactly when they converge to the broken trajectory in the
official sense from any later times on that move away from `a n` slowly enough. -/
theorem exists_breaksAt_iff {G : Fin (k + 1) → P} {w : Fin k → ℝ → P}
    (hw : ∀ i, Continuous (w i)) : (∃ τ, BreaksAt γ a G w τ) ↔
      ∃ β : ℕ → ℝ, Tendsto (fun n => β n - a n) atTop atTop ∧ ∀ b : ℕ → ℝ, (∀ n, b n ≤ β n) →
        Tendsto (fun n => b n - a n) atTop atTop →
          BrokenTrajectory.ConvergesToBroken (fun n => Ici (b n)) γ G w := by
  constructor
  · rintro ⟨τ, hB⟩
    obtain ⟨β, hβ, hτ⟩ : ∃ β : ℕ → ℝ, Tendsto (fun n => β n - a n) atTop atTop ∧
        ∀ i, Tendsto (fun n => τ i n - β n) atTop atTop := by
      rcases k with _ | k
      · exact ⟨fun n => a n + n, by simpa using tendsto_natCast_atTop_atTop, nofun⟩
      · have h₀ := (hB.start 0).atTop_div_const two_pos
        have h₁ : ∀ i, ∀ᶠ n in atTop, τ 0 n ≤ τ i n :=
          Fin.cases (.of_forall fun _ => le_rfl) fun i =>
            ((hB.apart 0 i.succ (Fin.succ_pos i)).eventually_ge_atTop 0).mono fun n hn => by
              linarith
        exact ⟨fun n => a n + (τ 0 n - a n) / 2, by simpa using h₀, fun i =>
          tendsto_atTop_mono' _ ((h₁ i).mono fun n hn => by linarith) h₀⟩
    refine ⟨β, hβ, fun b hb hba => ⟨fun n => ordConnected_Ici, hB.ends, τ, hB.apart,
      fun i T => ?_, fun i => translatesTo_iff.2 ⟨hw i, hB.limit i⟩, fun i U hU => ?_⟩⟩
    · filter_upwards [(hτ i).eventually_ge_atTop T] with n hn t ht
      exact (hb n).trans (by linarith [ht.1])
    · obtain ⟨δ, hδ, hU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
      obtain ⟨L, hL⟩ := hB.gap i δ hδ
      refine ⟨L, ?_⟩
      filter_upwards [hL, hba.eventually_ge_atTop L] with n hn hn' t ht h₁ h₂
      exact hU (hn t (by linarith [mem_Ici.1 ht]) h₁ h₂)
  · rintro ⟨β, hβ, h⟩
    obtain ⟨-, ends, τ, apart, away, conv, near⟩ := h β (fun _ => le_rfl) hβ
    have hτ (i : Fin k) : ∀ᶠ n in atTop, β n ≤ τ i n :=
      (away i 0).mono fun n hn => hn ⟨by simp, by simp⟩
    refine ⟨τ, ends, fun i => tendsto_atTop_mono' _ ((hτ i).mono fun n hn =>
      sub_le_sub_right hn (a n)) hβ, apart, fun i => (translatesTo_iff.1 (conv i)).2,
      fun i δ hδ => ?_⟩
    -- between the given start and `β` the paths stay near the first point
    obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ᶠ n in atTop, ∀ t, a n + L ≤ t → t ≤ β n →
        dist (γ n t) (G 0) ≤ δ := by
      by_contra! hc
      obtain ⟨φ, hφ, hbad⟩ := extraction_forall_of_frequently fun m : ℕ => hc m
      choose t h₁ h₂ h₃ using hbad
      let b : ℕ → ℝ := Function.extend φ t β
      have hb : ∀ m, b (φ m) = t m := hφ.injective.extend_apply t β
      have hbβ : ∀ n, b n ≤ β n := fun n => by
        by_cases hn : ∃ m, φ m = n
        · obtain ⟨m, rfl⟩ := hn
          exact (hb m).trans_le (h₂ m)
        · exact (Function.extend_apply' t β n hn).le
      have hba : Tendsto (fun n => b n - a n) atTop atTop := tendsto_atTop.2 fun C => by
        filter_upwards [hβ.eventually_ge_atTop C, eventually_ge_atTop (φ ⌈C⌉₊)] with n hn hn'
        by_cases h' : ∃ m, φ m = n
        · obtain ⟨m, rfl⟩ := h'
          have := (Nat.le_ceil C).trans (Nat.cast_le.2 (hφ.le_iff_le.1 hn'))
          rw [hb]
          linarith [h₁ m]
        · rwa [show b n = β n from Function.extend_apply' t β n h']
      obtain ⟨-, -, σ, -, away', -, near'⟩ := h b hbβ hba
      obtain ⟨T, hT⟩ := near' 0 _ (Metric.closedBall_mem_nhds (G 0) hδ)
      obtain ⟨m, hm, hm'⟩ := (hφ.tendsto_atTop.eventually
        (hT.and (eventually_all.2 fun j => away' j |T|))).exists
      refine absurd (hm (t m) (hb m).le (fun j hj => absurd hj (Fin.not_lt_zero _)) fun j _ => ?_)
        (h₃ m).not_ge
      have := hm' j ⟨le_rfl, by linarith [abs_nonneg T]⟩
      rw [mem_Ici, hb] at this
      linarith [le_abs_self T]
    obtain ⟨T, hT⟩ := near i _ (Metric.closedBall_mem_nhds (G i) hδ)
    refine ⟨max L (max T 0), ?_⟩
    filter_upwards [hL, hT, eventually_all.2 hτ] with n h₁ h₂ h₃ t h₄ h₅ h₆
    have hLm := le_max_left L (max T 0)
    have hTm := (le_max_left T 0).trans (le_max_right L _)
    have h0m := (le_max_right T 0).trans (le_max_right L _)
    rcases le_or_gt (β n) t with ht | ht
    · exact h₂ t ht (fun j hj => by linarith [h₅ j hj]) fun j hj => by linarith [h₆ j hj]
    · obtain rfl | ⟨j, rfl⟩ := Fin.eq_zero_or_eq_succ i
      · exact h₁ t (by linarith) ht.le
      · linarith [h₃ j, h₅ j (Fin.castSucc_lt_succ)]

/-- **The paths form a chain exactly when they converge to a broken trajectory in the official
sense** from any times on that move away from their starts slowly enough.  The components of the
broken trajectory are the paths of the chain; these are continuous. -/
theorem chain_iff (hL : ∀ v, Line v → Continuous v) {g g' : P} : Chain Line γ a g g' ↔
    ∃ (k : ℕ) (G : Fin (k + 1) → P) (w : Fin k → ℝ → P), G 0 = g ∧ G (Fin.last k) = g' ∧
      (∀ i, Line (w i)) ∧ ∃ β : ℕ → ℝ, Tendsto (fun n => β n - a n) atTop atTop ∧
        ∀ b : ℕ → ℝ, (∀ n, b n ≤ β n) → Tendsto (fun n => b n - a n) atTop atTop →
          BrokenTrajectory.ConvergesToBroken (fun n => Ici (b n)) γ G w := by
  rw [chain_iff_breaksAt]
  refine exists_congr fun k => exists_congr fun G => exists_congr fun w => ?_
  constructor
  · rintro ⟨τ, h₀, h₁, hw, hB⟩
    exact ⟨h₀, h₁, hw, (exists_breaksAt_iff fun i => hL _ (hw i)).1 ⟨τ, hB⟩⟩
  · rintro ⟨h₀, h₁, hw, h⟩
    obtain ⟨τ, hB⟩ := (exists_breaksAt_iff fun i => hL _ (hw i)).2 h
    exact ⟨τ, h₀, h₁, hw, hB⟩

/-- **The paths break once exactly when they converge to a broken trajectory with one component in
the official sense**, from any times on that move away from their starts slowly enough. -/
theorem exists_isSingleBreak_iff {w : ℝ → P} (hw : Continuous w) (hw' : ∃ s t, w s ≠ w t)
    {g g' : P} : (∃ τ, IsSingleBreak γ a τ w g g') ↔
      ∃ β : ℕ → ℝ, Tendsto (fun n => β n - a n) atTop atTop ∧ ∀ b : ℕ → ℝ, (∀ n, b n ≤ β n) →
        Tendsto (fun n => b n - a n) atTop atTop →
          BrokenTrajectory.ConvergesToBroken (fun n => Ici (b n)) γ ![g, g'] ![w] := by
  rw [← exists_breaksAt_iff fun i => by rwa [Matrix.cons_val_fin_one]]
  constructor
  · rintro ⟨τ, h⟩
    refine ⟨fun _ => τ, Fin.forall_fin_one.2 ⟨hw', h.atBot, h.atTop⟩, fun _ => h.times,
      fun i j hij => absurd (Subsingleton.elim i j) hij.ne, Fin.forall_fin_one.2 h.translates,
      Fin.forall_fin_two.2 ⟨fun δ hδ => ?_, fun δ hδ => ?_⟩⟩
    · obtain ⟨L, hL⟩ := h.gap δ hδ
      exact ⟨L, hL.mono fun n hn t h₁ _ h₂ => hn t h₁ (h₂ 0 le_rfl)⟩
    · obtain ⟨L, hL⟩ := h.tail δ hδ
      exact ⟨L, hL.mono fun n hn t _ h₁ _ => hn t (h₁ 0 Fin.zero_lt_one)⟩
  · rintro ⟨τ, h⟩
    refine ⟨τ 0, h.start 0, (h.ends 0).2.1, (h.ends 0).2.2, h.limit 0, fun δ hδ => ?_,
      fun δ hδ => ?_⟩
    · obtain ⟨L, hL⟩ := h.gap 0 δ hδ
      exact ⟨L, hL.mono fun n hn t h₁ h₂ => hn t h₁ (fun j hj => absurd hj (Fin.not_lt_zero _))
        (Fin.forall_fin_one.2 fun _ => h₂)⟩
    · obtain ⟨L, hL⟩ := h.gap 1 δ hδ
      refine ⟨L, ?_⟩
      filter_upwards [hL, (h.start 0).eventually_ge_atTop 0] with n hn hn' t ht
      exact hn t (by linarith) (Fin.forall_fin_one.2 fun _ => ht)
        (Fin.forall_fin_one.2 fun h => absurd h (by decide))

end Published2.Links.BrokenTrajectory
