/-
Crossings of a moving diagram, followed in time.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.CommonPath
import Mathlib.Topology.UnitInterval

/-!
# Crossings in a family of diagrams

While a diagram moves its crossings neither appear nor vanish nor merge: through each crossing there
is exactly one continuous path of crossings, and it exists at all times.

## Main definitions and results

* `Published2.Links.MarkedSurface.IsCrossingPath`: parameters that follow a crossing.
* `Published2.Links.MarkedSurface.IsCrossingPath.eqOn`: two such paths that meet are equal.
* `Published2.Links.MarkedSurface.IsCrossing.exists_path_Icc`: each crossing can be followed.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {n : ℕ} {a : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}
  {i j : Fin n} {I : Set ℝ} {σ σ' : ℝ → ℝ × ℝ}

/-- The parameters `σ` follow a crossing of the curves `i` and `j` at the times of the set `I`. -/
structure IsCrossingPath (a : Fin n → Bool) (Φ : Fin n → ℝ → ℝ → S.carrier) (i j : Fin n)
    (I : Set ℝ) (σ : ℝ → ℝ × ℝ) : Prop where
  continuousOn : ContinuousOn σ I
  isCrossing : ∀ s ∈ I, IsCrossing a Φ i j s (σ s)

/-- A path of crossings, followed for a shorter time. -/
theorem IsCrossingPath.mono (h : IsCrossingPath a Φ i j I σ) {J : Set ℝ} (hJ : J ⊆ I) :
    IsCrossingPath a Φ i j J σ :=
  ⟨h.continuousOn.mono hJ, fun s hs => h.isCrossing s (hJ hs)⟩

/-- Each crossing moves, and there is no other one near it. -/
theorem IsCrossing.exists_path (h : IsDiagramFamily a Φ) {s : ℝ} {q : ℝ × ℝ}
    (hq : IsCrossing a Φ i j s q) : ∃ δ > 0, ∃ σ, IsCrossingPath a Φ i j (Metric.ball s δ) σ ∧
      σ s = q ∧ ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s, q), IsCrossing a Φ i j p.1 p.2 → p.2 = σ p.1 := by
  obtain ⟨σ, hσ, h0, hc, hu⟩ := exists_crossing_param h.contMDiffOn_prod h.isTransverse hq.1 hq.2.1
    hq.2.2.1.symm hq.2.2.2
  have hne : i = j → ∀ᶠ s' in 𝓝 s, (σ s').2 - (σ s').1 ∉ range ((↑) : ℤ → ℝ) := fun hij => by
    refine (hσ.continuousAt.snd.sub hσ.continuousAt.fst).eventually
      (Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.mem_nhds ?_)
    rintro ⟨k, hk⟩
    have hk : (k : ℝ) = (σ s).2 - (σ s).1 := hk
    rw [h0] at hk
    exact hq.2.2.2 ⟨hij, k, by linarith⟩
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hc.and
    ((eventually_imp_distrib_left.2 hne).and ((hσ.of_le (m := 1) (by simp)).eventually (by simp))))
  exact ⟨δ, hδ, σ, ⟨fun s' hs' => (hb s' hs').2.2.continuousAt.continuousWithinAt, fun s' hs' =>
    ⟨(hb s' hs').1.1, (hb s' hs').1.2.1, (hb s' hs').1.2.2.symm, fun ⟨e, k, hk⟩ =>
      (hb s' hs').2.1 e ⟨k, by linarith⟩⟩⟩, h0, hu.mono fun p hp hc => hp hc.2.2.1.symm⟩

/-- Paths of crossings that meet are equal. -/
theorem IsCrossingPath.eqOn (h : IsDiagramFamily a Φ) (hσ : IsCrossingPath a Φ i j I σ)
    (hσ' : IsCrossingPath a Φ i j I σ') (hI : IsPreconnected I) {s : ℝ} (hs : s ∈ I)
    (e : σ s = σ' s) : EqOn σ σ' I := fun s' hs' => by
  refine (hI.induction₂ (fun s s' => σ s = σ' s ↔ σ s' = σ' s') (fun s hs => ?_)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun _ _ _ _ h => h.symm) hs hs').1 e
  by_cases e : σ s = σ' s
  · obtain ⟨δ, -, τ, -, -, hu⟩ := (hσ.isCrossing s hs).exists_path h
    have hI : ∀ᶠ s' in 𝓝[I] s, s' ∈ I := eventually_mem_nhdsWithin
    have hid : Tendsto (fun s : ℝ => s) (𝓝[I] s) (𝓝 s) := tendsto_id'.2 nhdsWithin_le_nhds
    filter_upwards [hI, (hid.prodMk_nhds (hσ.continuousOn s hs).tendsto).eventually hu,
      (hid.prodMk_nhds (e ▸ (hσ'.continuousOn s hs).tendsto)).eventually hu] with s' hs' h1 h2
    exact iff_of_true e ((h1 (hσ.isCrossing s' hs')).trans (h2 (hσ'.isCrossing s' hs')).symm)
  · exact (((hσ.continuousOn s hs).tendsto.prodMk_nhds (hσ'.continuousOn s hs).tendsto).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds e)).mono fun s' h' => iff_of_false e h'

/-- Translated parameters of a crossing. -/
theorem IsCrossing.add (h : IsDiagramFamily a Φ) {s : ℝ} {q : ℝ × ℝ} (hq : IsCrossing a Φ i j s q)
    {k l : ℤ} (hk : a i = true → k = 0) (hl : a j = true → l = 0) :
    IsCrossing a Φ i j s (q + ((k : ℝ), (l : ℝ))) := by
  have hp := (h.isTransverse s).1
  refine ⟨add_mem_innerDomain hk hq.1, add_mem_innerDomain hl hq.2.1,
    (apply_add_int (hp i) hk q.1).trans (hq.2.2.1.trans (apply_add_int (hp j) hl q.2).symm), ?_⟩
  rintro ⟨hij, m, hm⟩
  refine hq.2.2.2 ⟨hij, m + k - l, ?_⟩
  have hm : q.2 + l = q.1 + k + m := hm
  push_cast
  linarith

/-- A translated path of crossings. -/
theorem IsCrossingPath.add (h : IsDiagramFamily a Φ) (hσ : IsCrossingPath a Φ i j I σ) {k l : ℤ}
    (hk : a i = true → k = 0) (hl : a j = true → l = 0) :
    IsCrossingPath a Φ i j I fun s => σ s + ((k : ℝ), (l : ℝ)) :=
  ⟨hσ.continuousOn.add continuousOn_const, fun s hs => (hσ.isCrossing s hs).add h hk hl⟩

/-- The unit interval consists of parameters of every curve. -/
theorem Icc_subset_paramDomain (c : Bool) : Icc (0 : ℝ) 1 ⊆ paramDomain c := by
  cases c
  exacts [subset_univ _, subset_rfl]

/-- Each inner parameter has a translation in the unit interval. -/
theorem exists_add_mem_Icc {c : Bool} {t : ℝ} (ht : t ∈ innerDomain c) :
    ∃ k : ℤ, (c = true → k = 0) ∧ t + k ∈ Icc (0 : ℝ) 1 := by
  cases c
  · refine ⟨-⌊t⌋, by simp, ?_⟩
    rw [Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor]
    exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  · exact ⟨0, fun _ => rfl, by simpa using Ioo_subset_Icc_self ht⟩

/-- The crossings at times near `x` can all be followed for the same length of time. -/
theorem IsDiagramFamily.exists_ball (h : IsDiagramFamily a Φ) (i j : Fin n) (x : ℝ) :
    ∃ δ > 0, ∀ s ∈ Metric.ball x δ, ∀ q, IsCrossing a Φ i j s q →
      ∃ σ, IsCrossingPath a Φ i j (Metric.ball x δ) σ ∧ σ s = q := by
  have key := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1))
    |>.eventually_forall_of_forall_eventually (x₀ := ((0 : ℝ), x))
    (P := fun z q => 0 < z.1 → IsCrossing a Φ i j z.2 q →
      ∃ σ, IsCrossingPath a Φ i j (Metric.ball x z.1) σ ∧ σ z.2 = q) fun q hq => ?_
  · obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 key
    refine ⟨ε / 2, half_pos hε, fun s hs q hc => ?_⟩
    obtain ⟨k, hk, hk'⟩ := exists_add_mem_Icc hc.1
    obtain ⟨l, hl, hl'⟩ := exists_add_mem_Icc hc.2.1
    obtain ⟨σ, hσ, e⟩ := hb (ε / 2, s) (by
      rw [← ball_prod_same]
      exact ⟨by simp [abs_of_pos hε, hε], Metric.ball_subset_ball (half_le_self hε.le) hs⟩)
      (q + ((k : ℝ), (l : ℝ))) ⟨hk', hl'⟩ (half_pos hε) (hc.add h hk hl)
    refine ⟨_, hσ.add h (k := -k) (l := -l) (fun h => by rw [hk h, neg_zero])
      fun h => by rw [hl h, neg_zero], ?_⟩
    show σ s + _ = q
    rw [e]
    exact Prod.ext (by simp) (by simp)
  · have h1 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => (z.1.2, z.2)) (𝓝 ((0, x), q)) (𝓝 (x, q)) :=
      (continuous_fst.snd.prodMk continuous_snd).tendsto' _ _ rfl
    by_cases hc : IsCrossing a Φ i j x q
    · obtain ⟨δ, hδ, σ, hσ, -, hu⟩ := hc.exists_path h
      have h2 : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => z.1.1) (𝓝 ((0, x), q)) (𝓝 0) :=
        continuous_fst.fst.tendsto' _ _ rfl
      filter_upwards [h1.eventually hu, h2.eventually (gt_mem_nhds hδ)] with z hz hδ' _ hz'
      exact ⟨σ, hσ.mono (Metric.ball_subset_ball hδ'.le), (hz hz').symm⟩
    · exact (h1.eventually (h.eventually_not_isCrossing (prod_mono (Icc_subset_paramDomain _)
        (Icc_subset_paramDomain _) hq) hc)).mono fun z hz _ hz' => absurd hz' hz

/-- **Each crossing can be followed at all times.** -/
theorem IsCrossing.exists_path_Icc (h : IsDiagramFamily a Φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {q : ℝ × ℝ} (hq : IsCrossing a Φ i j s q) :
    ∃ σ, IsCrossingPath a Φ i j (Icc 0 1) σ ∧ σ s = q := by
  choose δ hδ hball using h.exists_ball i j
  obtain ⟨t, h0, hm, ⟨m, hm1⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun x : ℝ => Subtype.val ⁻¹' Metric.ball x (δ x))
    (fun x => Metric.isOpen_ball.preimage continuous_subtype_val)
    fun x _ => mem_iUnion.2 ⟨x, Metric.mem_ball_self (hδ x)⟩
  suffices key : ∀ k, ∀ s ∈ Icc (0 : ℝ) (t k), ∀ q, IsCrossing a Φ i j s q →
      ∃ σ, IsCrossingPath a Φ i j (Icc 0 (t k)) σ ∧ σ s = q by
    have h1 := key m
    rw [hm1 m le_rfl] at h1
    exact h1 s hs q hq
  intro k
  induction k with
  | zero =>
    intro s hs q hq
    rw [h0] at hs ⊢
    obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    refine ⟨fun _ => q, ⟨continuousOn_const, fun s' hs' => ?_⟩, rfl⟩
    rwa [show s' = 0 from le_antisymm hs'.2 hs'.1]
  | succ k ih =>
    intro s hs q hq
    obtain ⟨x, hx⟩ := ht k
    have hle : (t k : ℝ) ≤ t (k + 1) := hm k.le_succ
    have hx : Icc (t k : ℝ) (t (k + 1)) ⊆ Metric.ball x (δ x) := fun y hy =>
      hx (show (⟨y, (t k).2.1.trans hy.1, hy.2.trans (t (k + 1)).2.2⟩ : unitInterval) ∈ _ from hy)
    obtain ⟨σ, σ', hσ, hσ', e, hq⟩ : ∃ σ σ', IsCrossingPath a Φ i j (Icc 0 (t k)) σ ∧
        IsCrossingPath a Φ i j (Icc (t k) (t (k + 1))) σ' ∧ σ (t k) = σ' (t k) ∧
        (if s ≤ t k then σ s else σ' s) = q := by
      rcases le_total s (t k) with h' | h'
      · obtain ⟨σ, hσ, e⟩ := ih s ⟨hs.1, h'⟩ q hq
        obtain ⟨σ', hσ', e'⟩ := hball x (t k) (hx ⟨le_rfl, hle⟩) _
          (hσ.isCrossing _ ⟨(t k).2.1, le_rfl⟩)
        exact ⟨σ, σ', hσ, hσ'.mono hx, e'.symm, (if_pos h').trans e⟩
      · obtain ⟨σ', hσ', e'⟩ := hball x s (hx ⟨h', hs.2⟩) q hq
        obtain ⟨σ, hσ, e⟩ := ih (t k) ⟨(t k).2.1, le_rfl⟩ _ (hσ'.isCrossing _ (hx ⟨le_rfl, hle⟩))
        refine ⟨σ, σ', hσ, hσ'.mono hx, e, ?_⟩
        split_ifs with h''
        · rw [← e', le_antisymm h'' h', e]
        · exact e'
    have h1 : EqOn (fun s : ℝ => if s ≤ t k then σ s else σ' s) σ (Icc 0 (t k)) := fun s hs =>
      if_pos hs.2
    have h2 : EqOn (fun s : ℝ => if s ≤ t k then σ s else σ' s) σ' (Icc (t k) (t (k + 1))) :=
      fun s hs => by
        by_cases h' : s ≤ t k
        · rw [le_antisymm h' hs.1]
          exact (if_pos le_rfl).trans e
        · exact if_neg h'
    refine ⟨fun s => if s ≤ t k then σ s else σ' s, ⟨?_, fun s hs => ?_⟩, hq⟩
    · rw [← Icc_union_Icc_eq_Icc (t k).2.1 hle]
      exact (hσ.continuousOn.congr h1).union_of_isClosed (hσ'.continuousOn.congr h2) isClosed_Icc
        isClosed_Icc
    · rcases le_total s (t k) with h' | h'
      · exact (congrArg (IsCrossing a Φ i j s) (h1 ⟨hs.1, h'⟩)).mpr (hσ.isCrossing s ⟨hs.1, h'⟩)
      · exact (congrArg (IsCrossing a Φ i j s) (h2 ⟨h', hs.2⟩)).mpr (hσ'.isCrossing s ⟨h', hs.2⟩)

end Published2.Links.MarkedSurface
