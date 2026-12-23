/-
Common points of the curves of a moving diagram.
-/
import Canon.Lemmas.Links2.Proofs.MarkedSurface.DiagramFamily
import Canon.Other.Proofs.Lemmas.Skein.MarkedIsotopy

/-!
# Common points in a family of diagrams

Near a common point of two curves of a moving diagram all common points are of one sort: they are
points of one strand, or the same ends of two strands at a marked point, or crossings
(`IsDiagramFamily.eventually_cases`).  Hence a common point that is followed in time does not change
its sort (`IsCommonPath.eventually`).
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Published2.Links.MarkedSurface

open Canon.MarkedSurface

variable {S : Canon.MarkedSurface} {n : ℕ} {a : Fin n → Bool} {Φ : Fin n → ℝ → ℝ → S.carrier}

/-- The smoothness of a family in the form of the product of the models. -/
theorem IsDiagramFamily.contMDiffOn_prod (h : IsDiagramFamily a Φ) (i : Fin n) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (fun p : ℝ × ℝ => Φ i p.1 p.2)
      (univ ×ˢ paramDomain (a i)) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact h.contMDiffOn i

/-- Near a parameter at one time a curve is injective at every time. -/
theorem IsDiagramFamily.exists_injective_nhds (h : IsDiagramFamily a Φ) (i : Fin n) (s₀ : ℝ) {t : ℝ}
    (ht : t ∈ paramDomain (a i)) :
    ∃ U ∈ 𝓝[univ ×ˢ paramDomain (a i)] (s₀, t), ∀ p ∈ U, ∀ q ∈ U,
      p.1 = q.1 → Φ i p.1 p.2 = Φ i q.1 q.2 → p.2 = q.2 := by
  obtain ⟨L, hcd, hd, hv⟩ := exists_chart_family h.contMDiffOn_prod (s₀ := s₀) ht
  have hne : 0 < ‖L (0, 1)‖ := norm_pos_iff.2 (hv ▸ (h.isTransverse s₀).2.2.1 i t ht)
  set D := (univ : Set ℝ) ×ˢ paramDomain (a i)
  have hD : UniqueDiffOn ℝ D := uniqueDiffOn_univ.prod (uniqueDiffOn_paramDomain _)
  have hx : (s₀, t) ∈ D := ⟨trivial, ht⟩
  obtain ⟨V, hV, hxV, hcV⟩ := hcd.contDiffOn' (m := 1) (by simp) (by simp)
  rw [insert_eq_of_mem hx] at hcV
  have hL : fderivWithin ℝ (fun p : ℝ × ℝ => extChartAt (𝓡∂ 2) (Φ i s₀ t) (Φ i p.1 p.2)) (D ∩ V)
      (s₀, t) = L := by
    rw [fderivWithin_inter (hV.mem_nhds hxV)]
    exact hd.fderivWithin (hD _ hx)
  have hnear := (hcV.continuousOn_fderivWithin (hD.inter hV) le_rfl _
    ⟨hx, hxV⟩).preimage_mem_nhdsWithin (Metric.closedBall_mem_nhds _ (half_pos hne))
  rw [hL, nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV))] at hnear
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 (inter_mem hnear
    (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hxV)))
  have hc : Convex ℝ (Metric.ball (s₀, t) δ ∩ D) :=
    (convex_ball _ _).inter (convex_univ.prod (convex_paramDomain _))
  refine ⟨_, inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hδ)) self_mem_nhdsWithin,
    fun p hp q hq h1 he => ?_⟩
  have key := hc.norm_image_sub_le_of_norm_hasFDerivWithin_le' (φ := L) (C := ‖L (0, 1)‖ / 2)
    (fun r hr => ((hcV.differentiableOn one_ne_zero) r ⟨hr.2, (hball hr).2⟩).hasFDerivWithinAt.mono
      fun r hr => ⟨hr.2, (hball hr).2⟩)
    (fun r hr => by simpa [dist_eq_norm] using (hball hr).1) hp hq
  have hqp : q - p = (q.2 - p.2) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp [h1]
  have hn : ‖((0 : ℝ), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
  rw [he, sub_self, zero_sub, norm_neg, hqp, map_smul, norm_smul, norm_smul, hn, mul_one] at key
  by_contra hne'
  nlinarith [norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hne'))]

/-- The parameters of a loop count up to translation by integers. -/
theorem apply_add_int {α : Type*} {f : ℝ → α} {c : Bool} (hf : c = false → f.Periodic 1) {k : ℤ}
    (hk : c = true → k = 0) (t : ℝ) : f (t + k) = f t := by
  cases c
  · have := (hf rfl).int_mul k t
    rwa [mul_one] at this
  · rw [hk rfl, Int.cast_zero, add_zero]

/-- Translated inner parameters. -/
theorem add_mem_innerDomain {c : Bool} {k : ℤ} (hk : c = true → k = 0) {t : ℝ}
    (ht : t ∈ innerDomain c) : t + k ∈ innerDomain c := by
  cases c
  · trivial
  · rwa [hk rfl, Int.cast_zero, add_zero]

/-- An arc has no other integral translations of its parameters. -/
theorem eq_zero_of_add_mem {c : Bool} {t : ℝ} {k : ℤ} (ht : t ∈ innerDomain c)
    (hk : t + k ∈ innerDomain c) (hc : c = true) : k = 0 := by
  subst hc
  have h1 : (k : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [ht.1, hk.2]
  have h2 : ((-1 : ℤ) : ℝ) < k := by push_cast; linarith [ht.2, hk.1]
  rw [Int.cast_lt] at h1 h2
  omega

/-- The parameters `q` are those of a crossing of the curves `i` and `j` at the time `s`. -/
def IsCrossing (a : Fin n → Bool) (Φ : Fin n → ℝ → ℝ → S.carrier) (i j : Fin n) (s : ℝ)
    (q : ℝ × ℝ) : Prop :=
  q.1 ∈ innerDomain (a i) ∧ q.2 ∈ innerDomain (a j) ∧ Φ i s q.1 = Φ j s q.2 ∧
    ¬(i = j ∧ ∃ k : ℤ, q.2 = q.1 + k)

/-- **Three sorts of common points.**  The common points of two curves near one of them belong to
one strand, or they are the same ends of two strands, or they are crossings. -/
theorem IsDiagramFamily.eventually_cases (h : IsDiagramFamily a Φ) {i j : Fin n} {s : ℝ}
    {q : ℝ × ℝ} (hq : q ∈ paramDomain (a i) ×ˢ paramDomain (a j)) (he : Φ i s q.1 = Φ j s q.2) :
    (i = j ∧ ∃ k : ℤ, (a i = true → k = 0) ∧
      ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝[univ ×ˢ paramDomain (a i) ×ˢ paramDomain (a j)] (s, q),
        Φ i p.1 p.2.1 = Φ j p.1 p.2.2 → p.2.2 = p.2.1 + k) ∨
    (a i = true ∧ a j = true ∧ ∃ c d, ¬(i = j ∧ c = d) ∧
      ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝[univ ×ˢ paramDomain (a i) ×ˢ paramDomain (a j)] (s, q),
        Φ i p.1 p.2.1 = Φ j p.1 p.2.2 → p.2 = (endParam c, endParam d)) ∨
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝[univ ×ˢ paramDomain (a i) ×ˢ paramDomain (a j)] (s, q),
      Φ i p.1 p.2.1 = Φ j p.1 p.2.2 → IsCrossing a Φ i j p.1 p.2 := by
  obtain ⟨t, u⟩ := q
  set N := 𝓝[univ ×ˢ paramDomain (a i) ×ˢ paramDomain (a j)] (s, t, u) with hN
  have hD : ∀ᶠ p in N, p.2.1 ∈ paramDomain (a i) ∧ p.2.2 ∈ paramDomain (a j) :=
    eventually_mem_nhdsWithin.mono fun p hp => hp.2
  have hs : Tendsto (fun p : ℝ × ℝ × ℝ => p.1) N (𝓝 s) :=
    (continuous_fst.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun p : ℝ × ℝ × ℝ => p.2.1) N (𝓝 t) :=
    (continuous_snd.fst.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
  have hu : Tendsto (fun p : ℝ × ℝ × ℝ => p.2.2) N (𝓝 u) :=
    (continuous_snd.snd.tendsto' _ _ rfl).mono_left nhdsWithin_le_nhds
  by_cases hsame : i = j ∧ ∃ k : ℤ, u = t + k ∧ (a i = true → k = 0)
  · obtain ⟨rfl, k, hk, hk0⟩ := hsame
    obtain ⟨U, hU, hinj⟩ := h.exists_injective_nhds i s hq.1
    have hmem : ∀ u ∈ paramDomain (a i), u - k ∈ paramDomain (a i) := fun u hu => by
      cases hi : a i
      · trivial
      · rwa [hk0 hi, Int.cast_zero, sub_zero, ← hi]
    have h1 : Tendsto (fun p : ℝ × ℝ × ℝ => (p.1, p.2.1)) N
        (𝓝[univ ×ˢ paramDomain (a i)] (s, t)) :=
      tendsto_nhdsWithin_iff.2 ⟨hs.prodMk_nhds ht, hD.mono fun p hp => ⟨trivial, hp.1⟩⟩
    have h2 : Tendsto (fun p : ℝ × ℝ × ℝ => (p.1, p.2.2 - k)) N
        (𝓝[univ ×ˢ paramDomain (a i)] (s, t)) :=
      tendsto_nhdsWithin_iff.2 ⟨hs.prodMk_nhds (by simpa [hk] using hu.sub_const (k : ℝ)),
        hD.mono fun p hp => ⟨trivial, hmem _ hp.2⟩⟩
    refine .inl ⟨rfl, k, hk0, ?_⟩
    filter_upwards [h1 hU, h2 hU] with p h1 h2 e
    have := apply_add_int (h.isTransverse p.1).periodic hk0 (p.2.2 - k)
    rw [sub_add_cancel] at this
    linarith [hinj _ h1 _ h2 rfl (e.trans this)]
  · right
    rcases mem_innerDomain_or_eq_endParam hq.1 with ht' | ⟨hi, c, hc⟩
    · right
      have hu' : u ∈ innerDomain (a j) := by
        refine (mem_innerDomain_or_eq_endParam hq.2).resolve_right ?_
        rintro ⟨hj, d, hd⟩
        refine (h.isTransverse s).notMem_marked ht' ?_
        show Φ i s t ∈ S.marked
        rw [he, hd]
        exact (h.isTransverse s).end_mem_marked hj d
      have hne : i = j → ∀ᶠ p : ℝ × ℝ × ℝ in N, p.2.2 - p.2.1 ∉ range ((↑) : ℤ → ℝ) := by
        rintro rfl
        refine (hu.sub ht).eventually
          (Int.isClosedEmbedding_coe_real.isClosed_range.isOpen_compl.mem_nhds ?_)
        rintro ⟨k, hk⟩
        have hk : u = t + k := by linarith
        exact hsame ⟨rfl, k, hk, eq_zero_of_add_mem ht' (hk ▸ hu')⟩
      filter_upwards [ht.eventually ((isOpen_innerDomain _).mem_nhds ht'),
        hu.eventually ((isOpen_innerDomain _).mem_nhds hu'), eventually_imp_distrib_left.2 hne]
        with p h1 h2 h3 e
      exact ⟨h1, h2, e, fun ⟨e, k, hk⟩ => h3 e ⟨k, by linarith⟩⟩
    · left
      obtain ⟨hj, d, hd⟩ := ((h.isTransverse s).mem_marked_iff hq.2).1 (by
        show Φ j s u ∈ S.marked
        rw [← show Φ i s t = Φ j s u from he, show t = endParam c from hc]
        exact (h.isTransverse s).end_mem_marked hi c)
      obtain rfl : t = endParam c := hc
      obtain rfl : u = endParam d := hd
      have hcd : ¬(i = j ∧ c = d) := by
        rintro ⟨rfl, rfl⟩
        exact hsame ⟨rfl, 0, by rw [Int.cast_zero, add_zero], fun _ => rfl⟩
      refine ⟨hi, hj, c, d, hcd, ?_⟩
      have hnm := eventually_not_meets_at_end h.contMDiffOn_prod h.isTransverse hi hj hcd he
      rw [eventually_nhdsWithin_iff] at hnm
      have hfar : ∀ {t : ℝ} {c c' : Bool}, |t - endParam c| < 1 → t = endParam c' →
          t = endParam c := by
        rintro t c c' h rfl
        cases c <;> cases c' <;> simp [endParam] at h ⊢
      filter_upwards [hD, nhdsWithin_le_nhds hnm, ht.eventually (Metric.ball_mem_nhds _ one_pos),
        hu.eventually (Metric.ball_mem_nhds _ one_pos)] with p hp h1 h2 h3 e
      have hm := (h.isTransverse p.1).mem_marked_iff hp.1
      have hm' := (h.isTransverse p.1).mem_marked_iff hp.2
      rw [← show Φ i p.1 p.2.1 = Φ j p.1 p.2.2 from e] at hm'
      rcases mem_innerDomain_or_eq_endParam hp.1 with ht | ⟨-, c', hc'⟩
      · refine absurd e (h1 ⟨hi ▸ ht, hj ▸ ?_⟩)
        exact (mem_innerDomain_or_eq_endParam hp.2).resolve_right fun e =>
          (h.isTransverse p.1).notMem_marked ht (hm'.2 e)
      · obtain ⟨-, d', hd'⟩ := hm'.1 (hm.2 ⟨hi, c', hc'⟩)
        exact Prod.ext (hfar h2 hc') (hfar h3 hd')

/-- The parameters `τ` and `υ` follow a common point of the curves `i` and `j` at the times of the
set `I`. -/
structure IsCommonPath (a : Fin n → Bool) (Φ : Fin n → ℝ → ℝ → S.carrier) (i j : Fin n) (I : Set ℝ)
    (τ υ : ℝ → ℝ) : Prop where
  continuousOn_left : ContinuousOn τ I
  continuousOn_right : ContinuousOn υ I
  mem_left : ∀ s ∈ I, τ s ∈ paramDomain (a i)
  mem_right : ∀ s ∈ I, υ s ∈ paramDomain (a j)
  apply_eq : ∀ s ∈ I, Φ i s (τ s) = Φ j s (υ s)

/-- A common point stays a point of one strand, or the ends of two strands, or a crossing. -/
theorem IsCommonPath.eventually (h : IsDiagramFamily a Φ) {i j : Fin n} {I : Set ℝ} {τ υ : ℝ → ℝ}
    (hp : IsCommonPath a Φ i j I τ υ) {s₀ : ℝ} (hs : s₀ ∈ I) :
    (i = j ∧ ∃ k : ℤ, (a i = true → k = 0) ∧ ∀ᶠ s in 𝓝[I] s₀, υ s = τ s + k) ∨
    (a i = true ∧ a j = true ∧ ∃ c d, ¬(i = j ∧ c = d) ∧
      ∀ᶠ s in 𝓝[I] s₀, (τ s, υ s) = (endParam c, endParam d)) ∨
    ∀ᶠ s in 𝓝[I] s₀, IsCrossing a Φ i j s (τ s, υ s) := by
  have hI : ∀ᶠ s in 𝓝[I] s₀, s ∈ I := eventually_mem_nhdsWithin
  have hT : Tendsto (fun s => (s, τ s, υ s)) (𝓝[I] s₀)
      (𝓝[univ ×ˢ paramDomain (a i) ×ˢ paramDomain (a j)] (s₀, τ s₀, υ s₀)) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_id'.2 nhdsWithin_le_nhds).prodMk_nhds
      ((hp.continuousOn_left s₀ hs).tendsto.prodMk_nhds (hp.continuousOn_right s₀ hs)),
      hI.mono fun s hs => ⟨trivial, hp.mem_left s hs, hp.mem_right s hs⟩⟩
  have he := hI.mono hp.apply_eq
  refine (h.eventually_cases (q := (τ s₀, υ s₀)) ⟨hp.mem_left s₀ hs, hp.mem_right s₀ hs⟩
    (hp.apply_eq s₀ hs)).imp ?_ (.imp ?_ fun H => he.mp (hT.eventually H))
  · exact fun ⟨hij, k, hk, H⟩ => ⟨hij, k, hk, he.mp (hT.eventually H)⟩
  · exact fun ⟨hi, hj, c, d, hcd, H⟩ => ⟨hi, hj, c, d, hcd, he.mp (hT.eventually H)⟩

/-- Near parameters that are not those of a crossing there are no crossings. -/
theorem IsDiagramFamily.eventually_not_isCrossing (h : IsDiagramFamily a Φ) {i j : Fin n} {s : ℝ}
    {q : ℝ × ℝ} (hq : q ∈ paramDomain (a i) ×ˢ paramDomain (a j)) (hn : ¬IsCrossing a Φ i j s q) :
    ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝 (s, q), ¬IsCrossing a Φ i j p.1 p.2 := by
  suffices h' : ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝[univ ×ˢ paramDomain (a i) ×ˢ paramDomain (a j)] (s, q),
      ¬IsCrossing a Φ i j p.1 p.2 by
    rw [eventually_nhdsWithin_iff] at h'
    exact h'.mono fun p hp hc => hp ⟨trivial, innerDomain_subset _ hc.1,
      innerDomain_subset _ hc.2.1⟩ hc
  by_cases he : Φ i s q.1 = Φ j s q.2
  · rcases h.eventually_cases hq he with ⟨hij, k, -, H⟩ | ⟨hi, -, c, d, -, H⟩ | H
    · exact H.mono fun p hp hc => hc.2.2.2 ⟨hij, k, hp hc.2.2.1⟩
    · refine H.mono fun p hp hc => ?_
      have h1 := hc.1
      rw [hp hc.2.2.1, hi] at h1
      cases c <;> simp [endParam, innerDomain] at h1
    · exact absurd (H.self_of_nhdsWithin ⟨trivial, hq⟩ he) hn
  · have hc : ∀ {k : Fin n} {f : ℝ × ℝ → ℝ}, Continuous f → f q ∈ paramDomain (a k) →
        MapsTo f (paramDomain (a i) ×ˢ paramDomain (a j)) (paramDomain (a k)) →
        Tendsto (fun p : ℝ × ℝ × ℝ => Φ k p.1 (f p.2))
          (𝓝[univ ×ˢ paramDomain (a i) ×ˢ paramDomain (a j)] (s, q)) (𝓝 (Φ k s (f q))) :=
      fun {k f} hf hq' hm => by
        have h1 : ContinuousWithinAt (fun p : ℝ × ℝ × ℝ => (p.1, f p.2))
            (univ ×ˢ paramDomain (a i) ×ˢ paramDomain (a j)) (s, q) :=
          (continuous_fst.prodMk (hf.comp continuous_snd)).continuousWithinAt
        exact ((h.contMDiffOn k).continuousOn (s, f q) ⟨trivial, hq'⟩).tendsto.comp
          (h1.tendsto_nhdsWithin fun p hp => ⟨trivial, hm hp.2⟩)
    exact (((hc continuous_fst hq.1 fun p hp => hp.1).prodMk_nhds
      (hc continuous_snd hq.2 fun p hp => hp.2)).eventually
        (isClosed_diagonal.isOpen_compl.mem_nhds he)).mono fun p hp hc => hp hc.2.2.1

end Published2.Links.MarkedSurface
