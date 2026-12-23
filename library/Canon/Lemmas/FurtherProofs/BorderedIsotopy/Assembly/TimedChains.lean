/-
Chains of maps with a clock.
-/
import Canon.Lemmas.BorderedFloer.Strips.Assembly.ChainBroken
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.ChainMoves
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.Timed

/-!
# Chains of maps with a clock

A sequence of maps that breaks into two stories, one of which stays at its time, breaks with the
clock as well: the clock of the other story stands still.  So its orbits come near the pair.

## Main results

* `FloerAnalysis.IsChainLimit.prodMk`: chains of pairs.
* `FloerAnalysis.Orbits.eventually_mem_brokenNhd_timed`: breaking into a pair of which one member
  leaves.
-/

open Metric Set Filter
open scoped Topology unitInterval

noncomputable section

namespace FloerAnalysis

open StripPath (stripPoint topPoint bottomPoint)

/-- **Chains of pairs**: two sequences with chains at the same times have the chain of the pairs. -/
theorem IsChainLimit.prodMk {W W' : Type*} [PseudoMetricSpace W] [PseudoMetricSpace W']
    {f : ℕ → ℝ × ℝ → W} {g : ℕ → ℝ × ℝ → W'} {m : ℕ} {p : Fin (m + 1) → W} {q : Fin (m + 1) → W'}
    {v : Fin m → ℝ × ℝ → W} {u : Fin m → ℝ × ℝ → W'} {c : ℕ → Fin m → ℝ}
    (h : IsChainLimit f m p v c) (h' : IsChainLimit g m q u c) :
    IsChainLimit (fun n z => (f n z, g n z)) m (fun j => (p j, q j)) (fun i z => (v i z, u i z))
      c := by
  refine ⟨h.gap, fun i R ε hε => ?_, fun i ε hε => ?_, fun i ε hε => ?_, fun ε hε => ?_⟩
  · filter_upwards [h.tendsto i R ε hε, h'.tendsto i R ε hε] with n hn hn' z hz
    exact max_lt (hn z hz) (hn' z hz)
  · obtain ⟨R, hR⟩ := h.end_bot i ε hε
    obtain ⟨R', hR'⟩ := h'.end_bot i ε hε
    exact ⟨max R R', fun z hz => max_lt
      (hR z ⟨hz.1, Iic_subset_Iic.2 (neg_le_neg (le_max_left _ _)) hz.2⟩)
      (hR' z ⟨hz.1, Iic_subset_Iic.2 (neg_le_neg (le_max_right _ _)) hz.2⟩)⟩
  · obtain ⟨R, hR⟩ := h.end_top i ε hε
    obtain ⟨R', hR'⟩ := h'.end_top i ε hε
    exact ⟨max R R', fun z hz => max_lt (hR z ⟨hz.1, Ici_subset_Ici.2 (le_max_left _ _) hz.2⟩)
      (hR' z ⟨hz.1, Ici_subset_Ici.2 (le_max_right _ _) hz.2⟩)⟩
  · obtain ⟨R, hR⟩ := h.neck ε hε
    obtain ⟨R', hR'⟩ := h'.neck ε hε
    refine ⟨max R R', ?_⟩
    filter_upwards [hR, hR'] with n hn hn' j z hz h₁ h₂
    exact max_lt
      (hn j z hz (fun i hi => by linarith [h₁ i hi, le_max_left R R'])
        fun i hi => by linarith [h₂ i hi, le_max_left R R'])
      (hn' j z hz (fun i hi => by linarith [h₁ i hi, le_max_right R R'])
        fun i hi => by linarith [h₂ i hi, le_max_right R R'])

namespace Orbits

/-- The clock alone is a chain of one member. -/
theorem isChainLimit_clock :
    IsChainLimit (fun (_ : ℕ) z => stripForm clock z) 1 ![0, 1] (fun _ => stripForm clock)
      fun _ _ => 0 := by
  have hform : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∃ p : ℝ × I, p.1 = z.2 ∧
      stripForm clock z = clock (stripPoint p) := fun z hz =>
    ⟨(z.2, ⟨z.1, hz.1⟩), rfl, (StripPath.stripArc_eq_stripForm clock z.2 ⟨z.1, hz.1⟩).symm⟩
  have hbot : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z.2 ≤ -R →
      dist (stripForm clock z) 0 < ε := fun ε hε => by
    obtain ⟨R, hR⟩ := StripPath.exists_forall_mem_bottom
      (clock.continuous.continuousAt (ball_mem_nhds (clock bottomPoint) hε))
    rw [clock_bottomPoint] at hR
    refine ⟨-R, fun z hz hzR => ?_⟩
    obtain ⟨p, hp, he⟩ := hform z hz
    rw [he]
    exact hR p (by linarith)
  have htop : ∀ ε > 0, ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ z.2 →
      dist (stripForm clock z) 1 < ε := fun ε hε => by
    obtain ⟨R, hR⟩ := StripPath.exists_forall_mem_top
      (clock.continuous.continuousAt (ball_mem_nhds (clock topPoint) hε))
    rw [clock_topPoint] at hR
    refine ⟨R, fun z hz hzR => ?_⟩
    obtain ⟨p, hp, he⟩ := hform z hz
    rw [he]
    exact hR p (by linarith)
  refine ⟨fun i j hij => absurd (Subsingleton.elim i j) hij.ne, fun i R ε hε => ?_,
    fun i ε hε => ?_, fun i ε hε => ?_, fun ε hε => ?_⟩
  · refine Eventually.of_forall fun n z _ => ?_
    rw [add_zero, dist_self]
    exact hε
  · obtain ⟨R, hR⟩ := hbot ε hε
    refine ⟨R, fun z hz => ?_⟩
    fin_cases i
    exact hR z ⟨hz.1, mem_univ _⟩ hz.2
  · obtain ⟨R, hR⟩ := htop ε hε
    refine ⟨R, fun z hz => ?_⟩
    fin_cases i
    exact hR z ⟨hz.1, mem_univ _⟩ hz.2
  · obtain ⟨R, hR⟩ := hbot ε hε
    obtain ⟨R', hR'⟩ := htop ε hε
    refine ⟨max R R', Eventually.of_forall fun n j z hz h₁ h₂ => ?_⟩
    fin_cases j
    · exact hR z hz (by linarith [h₂ 0 le_rfl, le_max_left R R'])
    · exact hR' z hz (by linarith [h₁ 0 (by decide), le_max_right R R'])

/-- With a member that stands still at times far from zero the clock is a chain of two members. -/
theorem isChainLimit_heights (k : Fin 2) {c : ℕ → Fin 2 → ℝ}
    (hgap : Tendsto (fun n => c n 1 - c n 0) atTop atTop) (h0 : ∀ n, c n (1 - k) = 0) :
    IsChainLimit (fun (_ : ℕ) z => stripForm clock z) 2 (fun j => ![0, 1] (k.predAbove j))
      (fun i => stripForm (heights k i)) c := by
  have hc : c = fun n => (Fin.insertNth k (c n k) fun _ => 0 : Fin 2 → ℝ) := by
    funext n i
    fin_cases k <;> fin_cases i
    exacts [rfl, h0 n, h0 n, rfl]
  have hv : (fun i => stripForm (heights k i)) =
      (Fin.insertNth k (fun _ => ![0, 1] k) fun _ => stripForm clock : Fin 2 → ℝ × ℝ → I) := by
    funext i z
    fin_cases k <;> fin_cases i
    · simp [heights, stripForm, HeegaardFloer.diskExtension]
    · rfl
    · rfl
    · simp [heights, stripForm, HeegaardFloer.diskExtension]
  rw [hc, hv]
  refine isChainLimit_clock.insert_const k (fun i hi => ?_) fun i hi => ?_
  · obtain rfl : k = 1 := by fin_cases i; exact (Fin.eq_one_of_ne_zero k hi.ne')
    exact hgap.congr fun n => by rw [← h0 n]; rfl
  · obtain rfl : k = 0 := by fin_cases i; exact le_antisymm hi (Fin.zero_le _)
    exact hgap.congr fun n => by rw [← h0 n]; rfl

/-- The strip form of a pair. -/
theorem stripForm_prodMk {X : Type*} [TopologicalSpace X] (w : C(closedBall (0 : ℂ) 1, X))
    (h : C(closedBall (0 : ℂ) 1, I)) (z : ℝ × ℝ) :
    stripForm (w.prodMk h) z = (stripForm w z, stripForm h z) := by
  unfold stripForm HeegaardFloer.diskExtension
  split_ifs <;> rfl

variable {X : Type*} [MetricSpace X] [CompactSpace X] {M : Set C(closedBall (0 : ℂ) 1, X)}
  {G : Type*} [MetricSpace G]

/-- **Breaking into a pair of which the member `k` leaves**, given up to its translations. -/
theorem eventually_mem_brokenNhd_timed {e : X → G} (he : Continuous e) (he' : Function.Injective e)
    (k : Fin 2) {u : ℕ → M} {Q : Fin 3 → X} {V : Fin 2 → ℝ × ℝ → X} {c : ℕ → Fin 2 → ℝ}
    (h : IsChainLimit (fun n z => e (stripForm (u n).1 z)) 2 (e ∘ Q) (fun i z => e (V i z)) c)
    (h0 : ∀ n, c n (1 - k) = 0) {v v' : Fin 2 → C(closedBall (0 : ℂ) 1, X)}
    (hv : ∀ i, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm (v i) z = V i z)
    (hk : ∃ a, translate a (v k) = v' k) (hk' : v (1 - k) = v' (1 - k)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, timedHomeomorph M (u n) ∈
      brokenNhd (timed M) ((v' 0).prodMk (heights k 0)) ((v' 1).prodMk (heights k 1)) ε := by
  obtain ⟨a, ha⟩ := hk
  have hchain : IsChainLimit
      (fun n z => Prod.map e id (stripForm (withClock (u n)).1 z)) 2
      (Prod.map e id ∘ fun j => (Q j, ![0, 1] (k.predAbove j)))
      (fun i z => Prod.map e id (V i z, stripForm (heights k i) z)) c := by
    have hf : (fun (n : ℕ) z => Prod.map e id (stripForm (withClock (u n)).1 z)) =
        fun n z => (e (stripForm (u n).1 z), stripForm clock z) :=
      funext fun n => funext fun z => congrArg (Prod.map e id) (stripForm_prodMk _ _ z)
    rw [hf]
    exact h.prodMk (isChainLimit_heights k (h.gap 0 1 (by decide)) h0)
  have key := eventually_mem_brokenNhd_translate (M := timed M)
    (he.prodMap continuous_id) (he'.prodMap Function.injective_id) hchain
    (v := fun i => (v i).prodMk (heights k i))
    (fun i z hz => (stripForm_prodMk _ _ z).trans (Prod.ext (hv i z hz) rfl))
    (Function.update 0 k a) hε
  have hstill : translate a (heights k k) = heights k k := by
    rw [translate_eq_comp_diskShift]
    fin_cases k <;> rfl
  have hmove : ∀ i, translate (Function.update (0 : Fin 2 → ℝ) k a i) ((v i).prodMk (heights k i)) =
      (v' i).prodMk (heights k i) := fun i => by
    rcases eq_or_ne i k with rfl | hi
    · conv_rhs => rw [← ha, ← hstill]
      simp only [Function.update_self, translate_eq_comp_diskShift]
      rfl
    · obtain rfl : i = 1 - k := by omega
      rw [Function.update_of_ne hi, Pi.zero_apply, translate_zero, hk']
  simp only [hmove] at key
  exact key

end Orbits

end FloerAnalysis
