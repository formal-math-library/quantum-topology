/-
Rigid solutions that continue uniquely are finite in number and as many nearby.
-/
import Canon.Lemmas.FloerAnalysis.CONT.OrbitPersistence
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The number of solutions that continue uniquely

Let `M p` be sets of solutions for parameters tending to a limit, near each limiting solution
exactly one of them eventually, and let every sequence of solutions have a subsequence converging
to a limiting one.  Then there are finitely many limiting solutions, and eventually as many
solutions with each label.

## Main results

* `FurtherTheory.FloerNaturality.eventually_forall_of_near`: what holds near the limiting solutions
  holds of all solutions.
* `FurtherTheory.FloerNaturality.finite_of_unique_continuation`: finiteness.
* `FurtherTheory.FloerNaturality.eventually_ncard_eq_of_unique_continuation`: the count.
-/

open Filter Set TopologicalSpace FloerAnalysis
open scoped Topology

namespace FurtherTheory.FloerNaturality

/-- What eventually holds near each limiting solution eventually holds of all solutions, by
compactness. -/
theorem eventually_forall_of_near {P Ω : Type*} [TopologicalSpace Ω] {l : Filter P}
    [l.IsCountablyGenerated] {M : P → Set Ω} {M₀ : Set Ω} {Q : P → Ω → Prop}
    (hnear : ∀ u ∈ M₀, ∃ U ∈ 𝓝 u, ∀ᶠ p in l, ∀ v ∈ M p ∩ U, Q p v)
    (hcompact : ∀ (p : ℕ → P) (v : ℕ → Ω), Tendsto p atTop l → (∀ n, v n ∈ M (p n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u ∈ M₀, Tendsto (v ∘ φ) atTop (𝓝 u)) :
    ∀ᶠ p in l, ∀ v ∈ M p, Q p v := by
  by_contra h
  obtain ⟨p, hp, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 h)
  push Not at hbad
  choose v hv hQ using hbad
  obtain ⟨φ, hφ, u, hu, hlim⟩ := hcompact p v hp hv
  obtain ⟨U, hU, hUe⟩ := hnear u hu
  obtain ⟨n, hn, hnU⟩ := (((hp.comp hφ.tendsto_atTop).eventually hUe).and
    (hlim.eventually_mem hU)).exists
  exact hQ (φ n) (hn _ ⟨hv _, hnU⟩)

variable {P Ω C : Type*} [TopologicalSpace Ω] [MetrizableSpace Ω] {l : Filter P}
  [l.IsCountablyGenerated] {M : P → Set Ω} {M₀ : Set Ω}
  (hexists : ∀ u ∈ M₀, ∀ U ∈ 𝓝 u, ∀ᶠ p in l, (M p ∩ U).Nonempty)
  (hunique : ∀ u ∈ M₀, ∃ U ∈ 𝓝 u, ∀ᶠ p in l, ∀ v ∈ M p ∩ U, ∀ v' ∈ M p ∩ U, v = v')
  (hcompact : ∀ (p : ℕ → P) (v : ℕ → Ω), Tendsto p atTop l → (∀ n, v n ∈ M (p n)) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u ∈ M₀, Tendsto (v ∘ φ) atTop (𝓝 u))

include hexists hunique hcompact

/-- Limiting solutions that continue uniquely are finite in number, by compactness. -/
theorem finite_of_unique_continuation [l.NeBot] : M₀.Finite := by
  by_contra hinf
  let := metrizableSpaceMetric Ω
  have a := Set.Infinite.natEmbedding M₀ hinf
  obtain ⟨L, hL⟩ := l.exists_antitone_basis
  have hpick : ∀ n : ℕ, ∃ p ∈ L n, ∃ v ∈ M p, dist v (a n) < 1 / (n + 1 : ℝ) := fun n => by
    obtain ⟨p, ⟨v, hv, hva⟩, hp⟩ := ((hexists _ (a n).2 _ (Metric.ball_mem_nhds _
      Nat.one_div_pos_of_nat)).and (hL.mem n : ∀ᶠ p in l, p ∈ L n)).exists
    exact ⟨p, hp, v, hv, hva⟩
  choose p hp v hv hva using hpick
  obtain ⟨φ, hφ, u, hu, hlim⟩ := hcompact p v (hL.tendsto hp) hv
  have ha : Tendsto (fun n => (a (φ n) : Ω)) atTop (𝓝 u) :=
    hlim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun n => (hva (φ n)).le)
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))
  obtain ⟨U, hU, hUe⟩ := hunique u hu
  -- near the limit there is no other limiting solution
  have hsingle : ∀ u' ∈ M₀, U ∈ 𝓝 u' → u' = u := fun u' hu' hUu' => by
    by_contra hne
    obtain ⟨A, B, hA, hB, huA, huB, hAB⟩ := t2_separation hne
    obtain ⟨q, ⟨⟨w, hw, hwU, hwA⟩, w', hw', hw'U, hw'B⟩, hq⟩ := (((hexists u' hu' _
      (inter_mem hUu' (hA.mem_nhds huA))).and (hexists u hu _
      (inter_mem hU (hB.mem_nhds huB)))).and hUe).exists
    exact disjoint_left.1 hAB hwA (hq w ⟨hw, hwU⟩ w' ⟨hw', hw'U⟩ ▸ hw'B)
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((ha.eventually (eventually_mem_nhds_iff.2 hU)).mono
    fun n hn => hsingle _ (a (φ n)).2 hn)
  exact absurd (hφ.injective (a.injective (Subtype.ext ((hn n le_rfl).trans
    (hn (n + 1) (n.le_succ)).symm)))) (by simp)

/-- **The number of solutions that continue uniquely.**  Eventually the solutions are finite in
number, and those with each label are as many as the limiting ones. -/
theorem eventually_ncard_eq_of_unique_continuation {lab : Ω → C}
    (hlab : ∀ u ∈ M₀, ∀ᶠ v in 𝓝 u, lab v = lab u) :
    ∀ᶠ p in l, (M p).Finite ∧
      ∀ c, (M p ∩ lab ⁻¹' {c}).ncard = (M₀ ∩ lab ⁻¹' {c}).ncard := by
  obtain rfl | _ := l.eq_or_neBot
  · exact eventually_bot
  have hfin := finite_of_unique_continuation hexists hunique hcompact
  have hcompact' : ∀ (p : ℕ → P) (v : ℕ → Ω), Tendsto p atTop l → (∀ n, v n ∈ M (p n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u ∈ M₀, ∃ w : ℕ → Ω,
        (∀ n, w n ∈ M (p (φ n)) ∧ id (w n) = id (v (φ n))) ∧ Tendsto w atTop (𝓝 u) :=
    fun p v hp hv => by
      obtain ⟨φ, hφ, u, hu, hlim⟩ := hcompact p v hp hv
      exact ⟨φ, hφ, u, hu, v ∘ φ, fun n => ⟨hv _, rfl⟩, hlim⟩
  have hmove : ∀ u ∈ M₀, ∀ u' ∈ M₀, id u = id u' → ∀ (p : ℕ → P) (w : ℕ → Ω), Tendsto p atTop l →
      (∀ n, w n ∈ M (p n)) → Tendsto w atTop (𝓝 u) →
        ∃ w' : ℕ → Ω, (∀ n, w' n ∈ M (p n) ∧ id (w' n) = id (w n)) ∧ Tendsto w' atTop (𝓝 u') :=
    fun u _ u' _ huu p w _ hw hlim => ⟨w, fun n => ⟨hw n, rfl⟩, (show u = u' from huu) ▸ hlim⟩
  have hlim : ∀ (p : ℕ → P) (w w' : ℕ → Ω), Tendsto p atTop l →
      (∀ n, w n ∈ M (p n) ∧ w' n ∈ M (p n) ∧ id (w n) = id (w' n)) → ∀ u ∈ M₀, ∀ u' ∈ M₀,
        Tendsto w atTop (𝓝 u) → Tendsto w' atTop (𝓝 u') → id u = id u' :=
    fun p w w' _ hw u _ u' _ hu hu' =>
      tendsto_nhds_unique hu ((show w = w' from funext fun n => (hw n).2.2) ▸ hu')
  have hfin' : (id '' M₀).Finite := by simpa using hfin
  filter_upwards [OrbitPersistence.eventually_bijOn hfin' hexists hunique hcompact' hmove hlim hlab,
    OrbitPersistence.eventually_ncard_eq hfin' hexists hunique hcompact' hmove hlim hlab
      (fun _ _ _ _ _ h => congrArg lab h) fun _ _ _ _ h => congrArg lab h] with p ⟨e, he, _⟩ hp
  exact ⟨by simpa using he.finite_iff_finite.1 hfin', fun c => by simpa using hp c⟩

end FurtherTheory.FloerNaturality
