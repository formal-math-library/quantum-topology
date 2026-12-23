/-
Framed arcs joined end to end.
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.Chains
import Canon.Lemmas.Skein.SLnCut.PlugWeb
import Canon.Lemmas.Skein.SLnCut.StrandSplice

/-!
# Framed arcs joined end to end

Framed arcs in a thickened surface whose ends are joined along a matching which pairs heads with
tails make up circles and edges.

## Main definitions

* `FurtherTheorems.SLnInjective.IsJoined`: the arcs fit together.
* `FurtherTheorems.SLnInjective.extend`: an arc continued by the arcs to which it is joined.
* `FurtherTheorems.SLnInjective.IsNet`: circles and edges that meet at most in ends of edges.

## Main results

* `FurtherTheorems.SLnInjective.IsJoined.exists_isNet`: the circles and edges made up of the arcs.
-/

open Set Filter RibbonGraphB RibbonGraphB.Chain Skein
open scoped Topology Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold J ∞ N]

/-- A curve which near a time is another curve run through at the speed `L` is as smooth there. -/
theorem regular_of_affine {F G : ℝ → TangentBundle J N} {σ σ' : Set ℝ} {t L d : ℝ}
    (hmaps : ∀ r ∈ σ, L * r - d ∈ σ') (h : ∀ᶠ r in 𝓝 t, F r = G (L * r - d))
    (hσ : UniqueDiffWithinAt ℝ σ t)
    (hG : ContMDiffWithinAt 𝓘(ℝ, ℝ) J ∞ (fun r => (G r).proj) σ' (L * t - d))
    (hGc : ContinuousWithinAt G σ' (L * t - d)) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) J ∞ (fun r => (F r).proj) σ t ∧ ContinuousWithinAt F σ t ∧
      @Eq E (curveVelocity F σ t) (L • (show E from curveVelocity G σ' (L * t - d))) := by
  have hd : HasDerivWithinAt (fun r : ℝ => L * r - d) L σ t := by
    simpa using ((hasDerivWithinAt_id t σ).const_mul L).sub_const d
  have h' : F =ᶠ[𝓝[σ] t] fun r => G (L * r - d) := h.filter_mono nhdsWithin_le_nhds
  have hp : (fun r => (F r).proj) =ᶠ[𝓝[σ] t] fun r => (G (L * r - d)).proj :=
    h'.mono fun r hr => congrArg _ hr
  refine ⟨?_, ?_, ?_⟩
  · refine ContMDiffWithinAt.congr_of_eventuallyEq ?_ hp (congrArg _ h.self_of_nhds)
    have hτ : ContDiff ℝ ∞ fun r : ℝ => L * r - d := by fun_prop
    exact ContMDiffWithinAt.comp (f := fun r : ℝ => L * r - d) (g := fun r => (G r).proj) t hG
      hτ.contMDiff.contMDiffAt.contMDiffWithinAt hmaps
  · refine ContinuousWithinAt.congr_of_eventuallyEq ?_ h' h.self_of_nhds
    exact ContinuousWithinAt.comp (f := fun r : ℝ => L * r - d) hGc hd.continuousWithinAt hmaps
  · have h1 := SLnCut.curveVelocity_congr_nhds (s := σ) h
    refine h1.trans ?_
    exact curveVelocity_reparam (hG.mdifferentiableWithinAt (by simp)) hd hmaps
      hσ.uniqueMDiffWithinAt

end Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {P : Type*} [Finite P] {M : Matching P}
  {γ : P → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}

variable (M γ) in
/-- The framed arcs `γ p` on `[0, 1]` are regular, embedded and disjoint except for their ends,
of which matched ones fit together smoothly. -/
structure IsJoined : Prop where
  /-- Heads are matched with tails. -/
  directed : IsDirected M
  /-- The arcs are regular. -/
  framed : ∀ p, IsFramedCurve (γ p) (Icc 0 1)
  /-- The framed points at matched ends agree. -/
  joint : ∀ p p', M.mate (p, true) = (p', false) → γ p 1 = γ p' 0
  /-- The two arcs at matched ends are together smooth. -/
  smooth : ∀ p p', M.mate (p, true) = (p', false) →
    ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun t => if t ≤ 0 then (γ p (1 + t)).proj else (γ p' t).proj) 0
  /-- The arcs meet at most in matched ends or in unmatched ones. -/
  embedded : ∀ p p', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, (γ p t).proj = (γ p' t').proj →
    (p = p' ∧ t = t') ∨ ∃ b b', t = endTime b ∧ t' = endTime b' ∧
      (M.mate (p, b) = (p', b') ∨ (M.mate (p, b) = (p, b) ∧ M.mate (p', b') = (p', b')))

variable (M γ) in
/-- The arc `γ p` continued beyond its matched ends by the arcs to which it is joined there. -/
def extend (p : P) (t : ℝ) : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  open Classical in
  if t < 0 ∧ M.mate (p, false) ≠ (p, false) then γ (M.mate (p, false)).1 (1 + t)
  else if 1 < t ∧ M.mate (p, true) ≠ (p, true) then γ (M.mate (p, true)).1 (t - 1) else γ p t

omit [IsManifold I ∞ S] [Finite P] in
theorem extend_of_mem {p : P} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : extend M γ p t = γ p t := by
  unfold extend
  rw [if_neg fun h => not_lt.2 ht.1 h.1, if_neg fun h => not_lt.2 ht.2 h.1]

omit [IsManifold I ∞ S] [Finite P] in
theorem extend_of_lt {p p' : P} {t : ℝ} (h : M.mate (p, false) = (p', true)) (ht : t < 0) :
    extend M γ p t = γ p' (1 + t) := by
  unfold extend
  rw [if_pos ⟨ht, by rw [h]; simp⟩, h]

omit [IsManifold I ∞ S] [Finite P] in
theorem extend_of_gt {p p' : P} {t : ℝ} (h : M.mate (p, true) = (p', false)) (ht : 1 < t) :
    extend M γ p t = γ p' (t - 1) := by
  unfold extend
  rw [if_neg fun h => by linarith [h.1], if_pos ⟨ht, by rw [h]; simp⟩, h]

variable (M) in
/-- The times at which a continued arc is considered: beyond `[0, 1]` only at matched ends. -/
def reach (p : P) : Set ℝ :=
  {t | (t < 0 → M.mate (p, false) ≠ (p, false)) ∧ (1 < t → M.mate (p, true) ≠ (p, true))}

omit [Finite P] in
theorem Icc_subset_reach (p : P) : Icc 0 1 ⊆ reach M p := fun _ ht =>
  ⟨fun h => absurd h (not_lt.2 ht.1), fun h => absurd h (not_lt.2 ht.2)⟩

namespace IsJoined

variable (h : IsJoined M γ)
include h

omit [Finite P] in
/-- Near a joint the two arcs there are continued by each other. -/
theorem extend_eq {p p' : P} (hp : M.mate (p, true) = (p', false)) {t : ℝ} (ht : |t| < 1) :
    extend M γ p (1 + t) = extend M γ p' t := by
  obtain ⟨h0, h1⟩ := abs_lt.1 ht
  have hp' : M.mate (p', false) = (p, true) := by rw [← hp, M.mate_mate]
  rcases lt_trichotomy t 0 with h2 | rfl | h2
  · rw [extend_of_mem ⟨by linarith, by linarith⟩, extend_of_lt hp' h2]
  · rw [add_zero, extend_of_mem (by simp), extend_of_mem (by simp), h.joint p p' hp]
  · rw [extend_of_gt hp (by linarith), extend_of_mem ⟨h2.le, h1.le⟩]
    congr 1
    ring

omit [Finite P] in
/-- The continued arcs fit together. -/
theorem fits : M.Fits (extend M γ) := by
  have hε : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < 1 := by
    have := Metric.ball_mem_nhds (0 : ℝ) one_pos
    filter_upwards [this] with t ht
    simpa using ht
  rintro ⟨p, b⟩ hx
  have hd := h.directed _ hx
  rcases hy : M.mate (turn (p, b)) with ⟨p', b'⟩
  rw [hy] at hd
  rcases b with _ | _
  · obtain rfl : b' = false := by simpa [turn] using hd
    filter_upwards [hε] with t ht
    exact h.extend_eq hy ht
  · obtain rfl : b' = true := by simpa [turn] using hd
    have hy' : M.mate (p', true) = (p, false) := by rw [← hy, M.mate_mate]; rfl
    filter_upwards [hε] with t ht
    show extend M γ p (if true then 1 - (1 + t) else _) = extend M γ p' (if true then 1 - t else _)
    rw [if_pos rfl, if_pos rfl]
    have := h.extend_eq hy' (t := -t) (by rwa [abs_neg])
    rw [← sub_eq_add_neg] at this
    rw [this]
    congr 1
    ring

omit [Finite P] in
/-- A continued arc is smooth at a joint at its head. -/
theorem contMDiffAt_extend_one {p p' : P} (hp : M.mate (p, true) = (p', false)) :
    ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => (extend M γ p t).proj) 1 ∧
      ContinuousAt (extend M γ p) 1 := by
  constructor
  · have h1 := h.smooth p p' hp
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun t => if t - 1 ≤ 0 then (γ p (1 + (t - 1))).proj else (γ p' (t - 1)).proj) 1 := by
      have hτ : ContDiff ℝ ∞ fun t : ℝ => t - 1 := by fun_prop
      refine ContMDiffAt.comp (f := fun t : ℝ => t - 1)
        (g := fun t => if t ≤ 0 then (γ p (1 + t)).proj else (γ p' t).proj) 1 ?_
        hτ.contMDiff.contMDiffAt
      rwa [sub_self]
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (1 : ℝ) one_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    obtain ⟨h3, h4⟩ := abs_lt.1 ht
    split_ifs with h5
    · rw [add_sub_cancel, extend_of_mem ⟨by linarith, by linarith⟩]
    · rw [extend_of_gt hp (by linarith)]
  · have hl : ContinuousWithinAt (extend M γ p) (Icc 0 1) 1 :=
      ((h.framed p).2.1 1 (by simp)).congr (fun t ht => extend_of_mem ht) (extend_of_mem (by simp))
    have hr : ContinuousWithinAt (extend M γ p) (Icc 1 2) 1 := by
      have h1 : ContinuousWithinAt (fun t => γ p' (t - 1)) (Icc 1 2) 1 := by
        refine ContinuousWithinAt.comp (f := fun t : ℝ => t - 1) (t := Icc 0 1) ?_
          (by fun_prop) fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [sub_self]
        exact (h.framed p').2.1 0 (by simp)
      refine h1.congr (fun t ht => ?_) ?_
      · have := h.extend_eq hp (t := t - 1)
        rcases eq_or_lt_of_le ht.1 with rfl | h2
        · rw [extend_of_mem (by simp), sub_self, h.joint p p' hp]
        · exact extend_of_gt hp h2
      · rw [extend_of_mem (by simp), sub_self, h.joint p p' hp]
    have := hl.union hr
    rw [Icc_union_Icc_eq_Icc zero_le_one one_le_two] at this
    exact this.continuousAt (Icc_mem_nhds zero_lt_one one_lt_two)

omit [Finite P] in
/-- A continued arc is regular within its reach. -/
theorem regular_extend (p : P) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => (extend M γ p t).proj) (reach M p) u ∧
      ContinuousWithinAt (extend M γ p) (reach M p) u ∧
      @Eq (E × ℝ) (curveVelocity (extend M γ p) (reach M p) u)
        (curveVelocity (γ p) (Icc 0 1) u) := by
  have hI : ContMDiffWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => (extend M γ p t).proj)
      (Icc 0 1) u := ((h.framed p).1 u hu).congr (fun t ht => by rw [extend_of_mem ht])
        (by rw [extend_of_mem hu])
  have hIc : ContinuousWithinAt (extend M γ p) (Icc 0 1) u :=
    ((h.framed p).2.1 u hu).congr (fun t ht => extend_of_mem ht) (extend_of_mem hu)
  have key : ContMDiffWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => (extend M γ p t).proj)
      (reach M p) u ∧ ContinuousWithinAt (extend M γ p) (reach M p) u := by
    by_cases hn : Icc (0 : ℝ) 1 ∈ 𝓝[reach M p] u
    · exact ⟨hI.mono_of_mem_nhdsWithin hn, hIc.mono_of_mem_nhdsWithin hn⟩
    have hu' : u = 0 ∨ u = 1 := by
      by_contra hc
      rw [not_or] at hc
      exact hn (mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (lt_of_le_of_ne hu.1 (Ne.symm hc.1))
        (lt_of_le_of_ne hu.2 hc.2)))
    rcases hu' with rfl | rfl
    · have hm : M.mate (p, false) ≠ (p, false) := fun hm => hn (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)]
          with t ht ht'
        exact ⟨not_lt.1 fun h0 => ht.1 h0 hm, le_of_lt ht'⟩)
      rcases hy : M.mate (p, false) with ⟨p', b⟩
      have hb := h.directed _ hm
      rw [hy] at hb
      obtain rfl : b = true := by simpa using hb
      have hy' : M.mate (p', true) = (p, false) := by rw [← hy, M.mate_mate]
      obtain ⟨h1, h2⟩ := h.contMDiffAt_extend_one hy'
      have he : ∀ᶠ t in 𝓝 (0 : ℝ), extend M γ p t = extend M γ p' (1 * t - (-1)) := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
        rw [← h.extend_eq hy' ht]
        congr 1
        ring
      have h3 := regular_of_affine (σ := univ) (σ' := univ) (fun _ _ => mem_univ _) he
        uniqueDiffWithinAt_univ
        (by norm_num; exact h1.contMDiffWithinAt) (by norm_num; exact h2.continuousWithinAt)
      exact ⟨h3.1.mono (subset_univ _), h3.2.1.mono (subset_univ _)⟩
    · have hm : M.mate (p, true) ≠ (p, true) := fun hm => hn (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)]
          with t ht ht'
        exact ⟨le_of_lt ht', not_lt.1 fun h0 => ht.2 h0 hm⟩)
      rcases hy : M.mate (p, true) with ⟨p', b⟩
      have hb := h.directed _ hm
      rw [hy] at hb
      obtain rfl : b = false := by simpa using hb
      obtain ⟨h1, h2⟩ := h.contMDiffAt_extend_one hy
      exact ⟨h1.contMDiffWithinAt, h2.continuousWithinAt⟩
  refine ⟨key.1, key.2, ?_⟩
  exact curveVelocity_eq_of_eqOn (key.1.mdifferentiableWithinAt (by simp))
    (((h.framed p).1 u hu).mdifferentiableWithinAt (by simp)) (Icc_subset_reach p) subset_rfl
    (fun t ht => extend_of_mem ht) hu (uniqueDiffOn_Icc_zero_one u hu).uniqueMDiffWithinAt

end IsJoined

variable (M) in
/-- The times of the curve of a chain: `[0, 1]` for a path, all times for a cycle. -/
def lineTimes (R : M.Chain) : Set ℝ :=
  {t | M.IsPath R → t ∈ Icc (0 : ℝ) 1}

theorem lineTimes_of_isPath {R : M.Chain} (hR : M.IsPath R) : lineTimes M R = Icc 0 1 :=
  ext fun _ => ⟨fun h => h hR, fun h _ => h⟩

theorem lineTimes_of_not_isPath {R : M.Chain} (hR : ¬M.IsPath R) : lineTimes M R = univ :=
  ext fun _ => ⟨fun _ => mem_univ _, fun _ h => absurd h hR⟩

theorem uniqueDiffOn_lineTimes (R : M.Chain) : UniqueDiffOn ℝ (lineTimes M R) := by
  by_cases hR : M.IsPath R
  · rw [lineTimes_of_isPath hR]
    exact uniqueDiffOn_Icc_zero_one
  · rw [lineTimes_of_not_isPath hR]
    exact uniqueDiffOn_univ

/-- Every time of the curve of a chain is, up to a number of turns of a cycle, a time of one of
its arcs. -/
theorem exists_eq_add_div_add {R : M.Chain} {s : ℝ} (hs : s ∈ lineTimes M R) :
    ∃ j < M.len R, ∃ u ∈ Icc (0 : ℝ) 1, ∃ k : ℤ, (M.IsPath R → k = 0) ∧
      s = (j + u) / (M.len R : ℝ) + k := by
  by_cases hR : M.IsPath R
  · obtain ⟨j, hj, u, hu, h⟩ := Matching.exists_eq_add_div R (hs hR)
    exact ⟨j, hj, u, hu, 0, fun _ => rfl, by simpa using h⟩
  · obtain ⟨j, hj, u, hu, h⟩ := Matching.exists_eq_add_div R
      (show Int.fract s ∈ Icc (0 : ℝ) 1 from ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩)
    refine ⟨j, hj, u, hu, ⌊s⌋, fun h0 => absurd h0 hR, ?_⟩
    rw [← h]
    exact (Int.fract_add_floor s).symm

omit [IsManifold I ∞ S] in
/-- The curve of a cycle after a number of turns. -/
theorem line_add_int {F : P → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {R : M.Chain} {k : ℤ}
    (h : M.IsPath R → k = 0) (s : ℝ) : line M F R (s + k) = line M F R s := by
  by_cases hR : M.IsPath R
  · rw [h hR, Int.cast_zero, add_zero]
  · have h1 : Function.Periodic (line M F R) 1 := line_add_one hR
    simpa using h1.int_mul k s

namespace IsJoined

variable (h : IsJoined M γ)
include h

/-- The curve of a chain at a time of its `j`-th arc. -/
theorem line_eq {R : M.Chain} {j : ℕ} (hj : j < M.len R) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k : ℤ}
    (hk : M.IsPath R → k = 0) :
    line M (extend M γ) R ((j + u) / (M.len R : ℝ) + k) = γ (fwd M R j) u := by
  rw [line_add_int hk, line_apply h.directed h.fits R hj hu, extend_of_mem hu]

/-- The curve of a chain is regular, and has at each time the framed points of one of its arcs. -/
theorem regular_line {R : M.Chain} {j : ℕ} (hj : j < M.len R) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {k : ℤ} (hk : M.IsPath R → k = 0) :
    ContMDiffWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun t => (line M (extend M γ) R t).proj)
        (lineTimes M R) ((j + u) / (M.len R : ℝ) + k) ∧
      ContinuousWithinAt (line M (extend M γ) R) (lineTimes M R) ((j + u) / (M.len R : ℝ) + k) ∧
      @Eq (E × ℝ) (curveVelocity (line M (extend M γ) R) (lineTimes M R)
          ((j + u) / (M.len R : ℝ) + k))
        ((M.len R : ℝ) • (show E × ℝ from curveVelocity (γ (fwd M R j)) (Icc 0 1) u)) := by
  have hL : (0 : ℝ) < M.len R := by exact_mod_cast M.len_pos R
  set s : ℝ := (j + u) / (M.len R : ℝ) + k with hs
  have hsu : (M.len R : ℝ) * s - (j + M.len R * k) = u := by
    rw [hs]
    field_simp
    ring
  have hev : ∀ᶠ r in 𝓝 s, line M (extend M γ) R r =
      extend M γ (fwd M R j) ((M.len R : ℝ) * r - (j + M.len R * k)) := by
    have h1 := line_eventuallyEq h.directed h.fits R hj hu
    have h2 : Tendsto (fun r : ℝ => r - k) (𝓝 s) (𝓝 ((j + u) / (M.len R : ℝ))) := by
      have : Tendsto (fun r : ℝ => r - k) (𝓝 s) (𝓝 (s - k)) := tendsto_id.sub_const _
      rwa [hs, add_sub_cancel_right] at this
    filter_upwards [h2.eventually h1] with r hr
    have h3 := line_add_int (F := extend M γ) hk (r - k)
    rw [sub_add_cancel] at h3
    rw [h3, hr]
    congr 1
    ring
  have hmaps : ∀ r ∈ lineTimes M R,
      (M.len R : ℝ) * r - (j + M.len R * k) ∈ reach M (fwd M R j) := by
    intro r hr
    constructor
    · intro h0 h1
      obtain ⟨rfl, hR⟩ := eq_zero_of_mate_eq h.directed R hj h1
      rw [hk hR] at h0
      have := mul_nonneg hL.le (hr hR).1
      simp at h0
      linarith
    · intro h0 h1
      obtain ⟨hj1, hR⟩ := eq_len_of_mate_eq h.directed R hj h1
      rw [hk hR] at h0
      have h2 := mul_le_of_le_one_right hL.le (hr hR).2
      have h3 : (j : ℝ) + 1 = M.len R := by exact_mod_cast hj1
      simp at h0
      linarith
  have hsm : s ∈ lineTimes M R := by
    intro hR
    have h1 : (j : ℝ) + 1 ≤ M.len R := by exact_mod_cast hj
    rw [hs, hk hR, Int.cast_zero, add_zero]
    exact ⟨div_nonneg (add_nonneg j.cast_nonneg hu.1) hL.le,
      (div_le_one hL).2 (by linarith [hu.2])⟩
  obtain ⟨r1, r2, r3⟩ := h.regular_extend (fwd M R j) hu
  obtain ⟨q1, q2, q3⟩ := regular_of_affine hmaps hev (uniqueDiffOn_lineTimes R s hsm)
    (by rwa [hsu]) (by rwa [hsu])
  refine ⟨q1, q2, q3.trans ?_⟩
  rw [hsu]
  exact congrArg ((M.len R : ℝ) • · : E × ℝ → E × ℝ) r3

/-- The curve of a chain is a regular framed curve. -/
theorem isFramedCurve_line (R : M.Chain) :
    IsFramedCurve (line M (extend M γ) R) (lineTimes M R) := by
  have hL : (0 : ℝ) < M.len R := by exact_mod_cast M.len_pos R
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩ <;>
    obtain ⟨j, hj, u, hu, k, hk, rfl⟩ := exists_eq_add_div_add hs
  · exact (h.regular_line hj hu hk).1
  · exact (h.regular_line hj hu hk).2.1
  · have h1 := (h.regular_line hj hu hk).2.2
    have h2 := (h.framed (fwd M R j)).2.2 u hu
    have h3 : @Eq (E × ℝ) (line M (extend M γ) R ((j + u) / (M.len R : ℝ) + k)).2
        (γ (fwd M R j) u).2 := congrArg
      (fun x : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (show E × ℝ from x.2))
      (h.line_eq hj hu hk)
    rw [LinearIndependent.pair_iff] at h2 ⊢
    intro a b hab
    have h4 := h2 (a * M.len R) b
      ((congrArg (fun v : E × ℝ => v + b • (show E × ℝ from (γ (fwd M R j) u).2))
        (mul_smul a (M.len R : ℝ) (show E × ℝ from curveVelocity (γ (fwd M R j)) (Icc 0 1) u))).trans
        ((congrArg₂ (fun v w : E × ℝ => a • v + b • w) h1 h3).symm.trans hab))
    exact ⟨(mul_eq_zero.1 h4.1).resolve_right hL.ne', h4.2⟩

/-- The framed points of the curve of a chain are those of its arcs. -/
theorem framedPoints_line (R : M.Chain) :
    framedPoints (line M (extend M γ) R) (lineTimes M R) =
      ⋃ j ∈ {j | j < M.len R}, framedPoints (γ (fwd M R j)) (Icc 0 1) := by
  have hL : (0 : ℝ) < M.len R := by exact_mod_cast M.len_pos R
  have key : ∀ j, j < M.len R → ∀ u ∈ Icc (0 : ℝ) 1, ∀ k : ℤ, (M.IsPath R → k = 0) →
      framedPointsAt (line M (extend M γ) R) (lineTimes M R) ((j + u) / (M.len R : ℝ) + k) =
        framedPointsAt (γ (fwd M R j)) (Icc 0 1) u := fun j hj u hu k hk =>
    framedPointsAt_congr (h.line_eq hj hu hk) hL (h.regular_line hj hu hk).2.2
  simp only [framedPoints_eq_iUnion]
  ext x
  simp only [mem_iUnion, exists_prop]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨j, hj, u, hu, k, hk, rfl⟩ := exists_eq_add_div_add hs
    rw [key j hj u hu k hk] at hx
    exact ⟨j, hj, u, hu, hx⟩
  · rintro ⟨j, hj, u, hu, hx⟩
    refine ⟨(j + u) / (M.len R : ℝ) + (0 : ℤ), fun _ => ?_, ?_⟩
    · have h1 : (j : ℝ) + 1 ≤ M.len R := by exact_mod_cast (hj : j < M.len R)
      rw [Int.cast_zero, add_zero]
      exact ⟨div_nonneg (add_nonneg j.cast_nonneg hu.1) hL.le,
        (div_le_one hL).2 (by linarith [hu.2])⟩
    · rw [key j hj u hu 0 fun _ => rfl]
      exact hx

/-- Two times of the curves of chains with the same point are one time of one chain, up to turns,
or ends of paths. -/
theorem eq_or_of_line_proj_eq {R R' : M.Chain} {s s' : ℝ} (hs : s ∈ lineTimes M R)
    (hs' : s' ∈ lineTimes M R')
    (he : (line M (extend M γ) R s).proj = (line M (extend M γ) R' s').proj) :
    (R = R' ∧ ∃ k : ℤ, s' = s + k) ∨ (M.IsPath R ∧ M.IsPath R' ∧ (s = 0 ∨ s = 1) ∧
      (s' = 0 ∨ s' = 1)) := by
  obtain ⟨j, hj, u, hu, k, hk, rfl⟩ := exists_eq_add_div_add hs
  obtain ⟨j', hj', u', hu', k', hk', rfl⟩ := exists_eq_add_div_add hs'
  rw [h.line_eq hj hu hk, h.line_eq hj' hu' hk'] at he
  have hLne : ∀ R : M.Chain, (M.len R : ℝ) ≠ 0 := fun R => by exact_mod_cast (M.len_pos R).ne'
  -- a point at a time of one arc
  have same : fwd M R j = fwd M R' j' → u = u' → (R = R' ∧ ∃ m : ℤ,
      (j' + u') / (M.len R' : ℝ) + k' = (j + u) / (M.len R : ℝ) + k + m) := by
    intro h1 h2
    obtain rfl := chain_eq_of_fwd_eq h1
    obtain rfl := fwd_injective R hj hj' h1
    exact ⟨rfl, k' - k, by rw [h2]; push_cast; ring⟩
  -- the head of one arc joined to the tail of the next one
  have next : ∀ {R R' : M.Chain} {j j' : ℕ}, j < M.len R → j' < M.len R' →
      M.mate (fwd M R j, true) = (fwd M R' j', false) → ∀ k k' : ℤ, R = R' ∧ ∃ m : ℤ,
        (j' + 0) / (M.len R' : ℝ) + k' = (j + 1) / (M.len R : ℝ) + k + m := by
    intro R R' j j' hj hj' h1 k k'
    rcases mate_fwd h.directed R hj with h2 | h2 | h2
    · have h3 := congrArg Prod.fst (h2.2.symm.trans h1)
      obtain rfl := chain_eq_of_fwd_eq h3
      obtain rfl := fwd_injective R h2.1 hj' h3
      exact ⟨rfl, k' - k, by push_cast; ring⟩
    · have h3 := congrArg Prod.fst (h2.2.2.symm.trans h1)
      obtain rfl := chain_eq_of_fwd_eq h3
      obtain rfl := fwd_injective R (M.len_pos R) hj' h3
      refine ⟨rfl, k' - k - 1, ?_⟩
      have h4 : (j : ℝ) + 1 = M.len R := by exact_mod_cast h2.1
      rw [h4, div_self (hLne R)]
      push_cast
      ring
    · rw [h2.2.2] at h1
      simp at h1
  rcases h.embedded _ _ u hu u' hu' he with ⟨h1, h2⟩ | ⟨b, b', rfl, rfl, h1 | ⟨h1, h2⟩⟩
  · exact Or.inl (same h1 h2)
  · by_cases hb : M.mate (fwd M R j, b) = (fwd M R j, b)
    · rw [hb] at h1
      obtain ⟨h2, rfl⟩ := Prod.mk.inj h1
      exact Or.inl (same h2 rfl)
    have h2 := h.directed _ hb
    rw [h1] at h2
    left
    rcases b with _ | _
    · obtain rfl : b' = true := h2
      have h3 : M.mate (fwd M R' j', true) = (fwd M R j, false) := by rw [← h1, M.mate_mate]
      obtain ⟨rfl, m, hm⟩ := next hj' hj h3 k' k
      refine ⟨rfl, -m, ?_⟩
      simp only [endTime]
      rw [hm]
      push_cast
      ring
    · obtain rfl : b' = false := h2
      exact next hj hj' h1 k k'
  · right
    have key : ∀ {R : M.Chain} {j : ℕ} {b : Bool} {k : ℤ}, j < M.len R → (M.IsPath R → k = 0) →
        M.mate (fwd M R j, b) = (fwd M R j, b) → M.IsPath R ∧
          ((j + endTime b) / (M.len R : ℝ) + k = 0 ∨ (j + endTime b) / (M.len R : ℝ) + k = 1) := by
      intro R j b k hj hk h1
      rcases b with _ | _
      · obtain ⟨rfl, hR⟩ := eq_zero_of_mate_eq h.directed R hj h1
        exact ⟨hR, Or.inl (by simp [endTime, hk hR])⟩
      · obtain ⟨h3, hR⟩ := eq_len_of_mate_eq h.directed R hj h1
        have h4 : (j : ℝ) + 1 = M.len R := by exact_mod_cast h3
        exact ⟨hR, Or.inr (by simp [endTime, hk hR, h4, hLne R])⟩
    exact ⟨(key hj hk h1).1, (key hj' hk' h2).1, (key hj hk h1).2, (key hj' hk' h2).2⟩

/-- The unmatched end `b` of a path. -/
def pathEnd (R : {R : M.Chain // M.IsPath R}) (b : Bool) : {x : P × Bool // M.mate x = x} :=
  ⟨(fwd M R.1 (if b then M.len R.1 - 1 else 0), b), by
    have hL := M.len_pos R.1
    rcases b with _ | _
    · exact mate_fwd_zero h.directed R.2
    · rcases mate_fwd h.directed R.1 (show M.len R.1 - 1 < M.len R.1 by omega) with h1 | h1 | h1
      · omega
      · exact absurd R.2 h1.2.1
      · exact h1.2.2⟩

/-- Every unmatched end is one of a path, and of one only. -/
theorem bijective_pathEnd :
    Function.Bijective fun x : {R : M.Chain // M.IsPath R} × Bool => h.pathEnd x.1 x.2 := by
  constructor
  · rintro ⟨R, b⟩ ⟨R', b'⟩ he
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext (chain_eq_of_fwd_eq h1)) rfl
  · rintro ⟨⟨p, b⟩, hp⟩
    obtain ⟨R, j, hj, rfl⟩ := exists_fwd_eq (M := M) p
    rcases b with _ | _
    · obtain ⟨rfl, hR⟩ := eq_zero_of_mate_eq h.directed R hj hp
      exact ⟨(⟨R, hR⟩, false), rfl⟩
    · obtain ⟨hj1, hR⟩ := eq_len_of_mate_eq h.directed R hj hp
      refine ⟨(⟨R, hR⟩, true), Subtype.ext (Prod.ext ?_ rfl)⟩
      show fwd M R (M.len R - 1) = fwd M R j
      rw [← hj1, Nat.add_sub_cancel]

/-- The curve of a path at its ends. -/
theorem line_endTime (R : {R : M.Chain // M.IsPath R}) (b : Bool) :
    line M (extend M γ) R.1 (endTime b) = γ (h.pathEnd R b).1.1 (endTime b) ∧
      @Eq (E × ℝ) (curveVelocity (line M (extend M γ) R.1) (Icc 0 1) (endTime b))
        ((M.len R.1 : ℝ) •
          (show E × ℝ from curveVelocity (γ (h.pathEnd R b).1.1) (Icc 0 1) (endTime b))) := by
  have hL := M.len_pos R.1
  have hL0 : (M.len R.1 : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have ht : endTime b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endTime]
  have hj : (if b then M.len R.1 - 1 else 0) < M.len R.1 := by split_ifs <;> omega
  have he : (((if b then M.len R.1 - 1 else 0 : ℕ) : ℝ) + endTime b) / (M.len R.1 : ℝ) +
      ((0 : ℤ) : ℝ) = endTime b := by
    rcases b with _ | _
    · simp [endTime]
    · simp only [if_true, endTime, Int.cast_zero, add_zero]
      rw [Nat.cast_sub hL, Nat.cast_one, sub_add_cancel, div_self hL0]
  have h1 := h.line_eq hj ht (k := 0) fun _ => rfl
  have h2 := (h.regular_line hj ht (k := 0) fun _ => rfl).2.2
  rw [he] at h1 h2
  rw [lineTimes_of_isPath R.2] at h2
  exact ⟨h1, h2⟩

end IsJoined

variable {nC nE : ℕ}

/-- The circles `c` and the edges `e` are regular framed curves, embedded and disjoint except that
ends of edges may coincide. -/
structure IsNet (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  /-- Circles are regular and have the period `1`. -/
  circle : ∀ i, IsFramedCurve (c i) univ ∧ ∀ t, c i (t + 1) = c i t
  /-- Edges are regular. -/
  edge : ∀ j, IsFramedCurve (e j) (Icc 0 1)
  /-- Circles are embedded and disjoint. -/
  circle_circle : ∀ i i' t t', (c i t).proj = (c i' t').proj → i = i' ∧ ∃ k : ℤ, t' = t + k
  /-- Circles do not meet edges. -/
  circle_edge : ∀ i j t, ∀ t' ∈ Icc (0 : ℝ) 1, (c i t).proj ≠ (e j t').proj
  /-- Edges meet at most in their ends. -/
  edge_edge : ∀ j j', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, (e j t).proj = (e j' t').proj →
    (j = j' ∧ t = t') ∨ ((t = 0 ∨ t = 1) ∧ (t' = 0 ∨ t' = 1))

/-- **Framed arcs joined end to end make up circles and edges**, whose ends are the unmatched ends
of the arcs. -/
theorem IsJoined.exists_isNet (h : IsJoined M γ) :
    ∃ (nC nE : ℕ) (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
      (σ : Fin nE × Bool ≃ {x : P × Bool // M.mate x = x}), IsNet c e ∧
      webFrames c e = ⋃ p, framedPoints (γ p) (Icc 0 1) ∧
      ∀ x, (σ x).1.2 = x.2 ∧ endFrame e x = γ (σ x).1.1 (endTime x.2) ∧ ∃ r : ℝ, 0 < r ∧
        endVelocity e x =
          r • (show E × ℝ from curveVelocity (γ (σ x).1.1) (Icc 0 1) (endTime x.2)) := by
  set C := {R : M.Chain // ¬M.IsPath R}
  set Q := {R : M.Chain // M.IsPath R}
  set eC : C ≃ Fin (Nat.card C) := Finite.equivFin C
  set eQ : Q ≃ Fin (Nat.card Q) := Finite.equivFin Q
  have hC : ∀ R : C, lineTimes M R.1 = univ := fun R => lineTimes_of_not_isPath R.2
  have hQ : ∀ R : Q, lineTimes M R.1 = Icc 0 1 := fun R => lineTimes_of_isPath R.2
  refine ⟨Nat.card C, Nat.card Q, fun i => line M (extend M γ) (eC.symm i).1,
    fun j => line M (extend M γ) (eQ.symm j).1,
    (Equiv.prodCongr eQ.symm (Equiv.refl Bool)).trans (Equiv.ofBijective _ h.bijective_pathEnd),
    ⟨fun i => ⟨?_, fun t => line_add_one (eC.symm i).2 t⟩, fun j => ?_, fun i i' t t' he => ?_,
      fun i j t t' ht' he => ?_, fun j j' t ht t' ht' he => ?_⟩, ?_, fun x => ⟨rfl, ?_, ?_⟩⟩
  · rw [← hC (eC.symm i)]
    exact h.isFramedCurve_line _
  · rw [← hQ (eQ.symm j)]
    exact h.isFramedCurve_line _
  · rcases h.eq_or_of_line_proj_eq (by rw [hC]; trivial) (by rw [hC]; trivial) he with h1 | h1
    · exact ⟨eC.symm.injective (Subtype.ext h1.1), h1.2⟩
    · exact absurd h1.1 (eC.symm i).2
  · rcases h.eq_or_of_line_proj_eq (by rw [hC]; trivial) (by rwa [hQ]) he with h1 | h1
    · exact (eC.symm i).2 (h1.1 ▸ (eQ.symm j).2)
    · exact (eC.symm i).2 h1.1
  · rcases h.eq_or_of_line_proj_eq (by rwa [hQ]) (by rwa [hQ]) he with ⟨h1, k, hk⟩ | h1
    · by_cases h0 : k = 0
      · exact Or.inl ⟨eQ.symm.injective (Subtype.ext h1), by rw [hk, h0]; simp⟩
      · right
        rcases lt_or_gt_of_ne h0 with h2 | h2
        · have h3 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h2
          exact ⟨Or.inr (by linarith [ht.2, ht'.1]), Or.inl (by linarith [ht.2, ht'.1])⟩
        · have h3 : (1 : ℝ) ≤ k := by exact_mod_cast h2
          exact ⟨Or.inl (by linarith [ht.1, ht'.2]), Or.inr (by linarith [ht.1, ht'.2])⟩
    · exact Or.inr h1.2.2
  · ext x
    simp only [webFrames, mem_union, mem_iUnion]
    have key : ∀ R : M.Chain, x ∈ framedPoints (line M (extend M γ) R) (lineTimes M R) ↔
        ∃ j < M.len R, x ∈ framedPoints (γ (fwd M R j)) (Icc 0 1) := fun R => by
      rw [h.framedPoints_line]
      simp only [mem_iUnion, exists_prop]
      rfl
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · rw [← hC (eC.symm i), key] at hi
        obtain ⟨j, -, hj⟩ := hi
        exact ⟨_, hj⟩
      · rw [← hQ (eQ.symm j), key] at hj
        obtain ⟨j, -, hj⟩ := hj
        exact ⟨_, hj⟩
    · rintro ⟨p, hp⟩
      obtain ⟨R, j, hj, rfl⟩ := exists_fwd_eq (M := M) p
      have h1 := (key R).2 ⟨j, hj, hp⟩
      by_cases hR : M.IsPath R
      · refine Or.inr ⟨eQ ⟨R, hR⟩, ?_⟩
        rw [eQ.symm_apply_apply]
        rwa [lineTimes_of_isPath hR] at h1
      · refine Or.inl ⟨eC ⟨R, hR⟩, ?_⟩
        rw [eC.symm_apply_apply]
        rwa [lineTimes_of_not_isPath hR] at h1
  · exact (h.line_endTime (eQ.symm x.1) x.2).1
  · exact ⟨M.len (eQ.symm x.1).1, by exact_mod_cast M.len_pos _,
      (h.line_endTime (eQ.symm x.1) x.2).2⟩

end FurtherTheorems.SLnInjective
