/-
The parity of the ends of a line of maps of the disc.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Assembly.TimedEnds

/-!
# The parity of the ends of a line of maps

Let a set of maps of the disc, not preserved by the translations, be a one-manifold.  If its ends
are finitely many pairs of which one member leaves and finitely many maps off the set, and every
sequence has a limit or runs into one of them, they are evenly many.

## Main results

* `FloerAnalysis.Orbits.even_card_ends`: the parity.
-/

open Metric Set Filter
open scoped Topology unitInterval

noncomputable section

namespace FloerAnalysis.Orbits

open StripPath (stripPoint)

variable {X : Type*}

/-- A translation between maps with the clock moves nothing. -/
theorem eq_of_translate_prodMk_clock [TopologicalSpace X] {v w : C(closedBall (0 : ℂ) 1, X)} {a : ℝ}
    (h : translate a (v.prodMk clock) = w.prodMk clock) : v = w := by
  have h0 := timeOf_translate 0 w
  have ha := congrArg timeOf h
  rw [translate_zero] at h0
  rw [timeOf_translate, h0] at ha
  rw [ha, translate_zero] at h
  exact ContinuousMap.ext fun z => congrArg Prod.fst (DFunLike.congr_fun h z)

/-- The member that stays has the clock. -/
theorem heights_sub (k : Fin 2) : heights k (1 - k) = clock := by fin_cases k <;> rfl

/-- The members of a pair with heights up to translation. -/
theorem eq_of_translate_prodMk_heights [TopologicalSpace X]
    {v w : Fin 2 → C(closedBall (0 : ℂ) 1, X)} {k l : Fin 2}
    (h : ∀ i, ∃ a, translate a ((v i).prodMk (heights k i)) = (w i).prodMk (heights l i)) :
    k = l ∧ (∃ a, translate a (v k) = w k) ∧ v (1 - k) = w (1 - k) := by
  have hfst : ∀ i, ∃ a, translate a (v i) = w i := fun i => (h i).imp fun a ha => by
    rw [translate_eq_comp_diskShift] at ha ⊢
    exact ContinuousMap.ext fun z => congrArg Prod.fst (DFunLike.congr_fun ha z)
  have hstill : ∀ (v w : C(closedBall (0 : ℂ) 1, X)) (c : I), ¬ ((∃ a, translate a
      (v.prodMk (ContinuousMap.const _ c)) = w.prodMk clock) ∨ ∃ a, translate a (v.prodMk clock) =
        w.prodMk (ContinuousMap.const _ c)) := by
    have hne : ∀ c : I, ∃ b, c ≠ unitInterval.sigmoid b := fun c => by
      by_contra! hc
      exact absurd ((hc 0).symm.trans (hc 1)) (by simp)
    rintro v w c (⟨a, ha⟩ | ⟨a, ha⟩) <;> obtain ⟨b, hb⟩ := hne c
    · have h1 := congrArg Prod.snd (DFunLike.congr_fun ha (stripPoint (b, 0)))
      rw [translate_stripPoint] at h1
      exact hb (h1.trans (clock_stripPoint _))
    · have h1 := congrArg Prod.snd (DFunLike.congr_fun ha (stripPoint (b - a, 0)))
      rw [snd_translate_prodMk, sub_add_cancel] at h1
      exact hb h1.symm
  obtain ⟨a₀, h₀⟩ := h 0
  obtain ⟨a₁, h₁⟩ := h 1
  fin_cases k <;> fin_cases l
  · exact ⟨rfl, hfst 0, eq_of_translate_prodMk_clock h₁⟩
  · exact absurd (.inl ⟨a₀, h₀⟩) (hstill (v 0) (w 0) 0)
  · exact absurd (.inr ⟨a₀, h₀⟩) (hstill (v 0) (w 0) 0)
  · exact ⟨rfl, hfst 1, eq_of_translate_prodMk_clock h₀⟩

variable [MetricSpace X] {M : Set C(closedBall (0 : ℂ) 1, X)} {ι κ : Type*} [Finite ι] [Finite κ]

/-- **The parity of the ends.**  The member `k i` of the pair `v i` leaves, the other one stays. -/
theorem even_card_ends [SecondCountableTopology X]
    (hchart : ∀ w : M, ∃ Φ : OpenPartialHomeomorph M ℝ, w ∈ Φ.source)
    {k : ι → Fin 2} {v : ι → Fin 2 → C(closedBall (0 : ℂ) 1, X)}
    (hne : ∀ i, ∃ z z', v i (k i) z ≠ v i (k i) z')
    (hapart : ∀ i j, k i = k j → (∃ a, translate a (v i (k i)) = v j (k i)) →
      v i (1 - k i) = v j (1 - k i) → i = j)
    (hend : ∀ i, ∃ L, IsEnd (brokenNhd (timed M) ((v i 0).prodMk (heights (k i) 0))
      ((v i 1).prodMk (heights (k i) 1))) L)
    {w : κ → C(closedBall (0 : ℂ) 1, X)} (hw : Function.Injective w)
    (hendAt : ∀ j, ∃ N L, IsEndAt (M := timed M) ((w j).prodMk clock) N L)
    (hbreak : ∀ u : ℕ → M, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ p : M, Tendsto (fun n => (u (φ n)).1) atTop (𝓝 p.1)) ∨
      (∃ i, ∀ ε > 0, ∀ᶠ n in atTop, timedHomeomorph M (u (φ n)) ∈
        brokenNhd (timed M) ((v i 0).prodMk (heights (k i) 0))
          ((v i 1).prodMk (heights (k i) 1)) ε) ∨
      ∃ j, Tendsto (fun n => (u (φ n)).1) atTop (𝓝 (w j)))) :
    Even (Nat.card ι + Nat.card κ) := by
  choose L hL using hend
  choose N' L' hL' using hendAt
  have hclock : ∀ u : C(closedBall (0 : ℂ) 1, X), ∃ z z', u.prodMk clock z ≠ u.prodMk clock z' :=
    fun u => exists_ne_of_mem_timed (M := univ) _ ⟨0, u, mem_univ u, translate_zero _⟩
  have hpair : ∀ i m, ∃ z z', (v i m).prodMk (heights (k i) m) z ≠
      (v i m).prodMk (heights (k i) m) z' := fun i m => by
    rcases eq_or_ne m (k i) with rfl | hm
    · obtain ⟨z, z', hz⟩ := hne i
      exact ⟨z, z', fun h => hz (congrArg Prod.fst h)⟩
    · obtain rfl : m = 1 - k i := by omega
      rw [heights_sub]
      exact hclock _
  have hpairs : ∀ i j : ι ⊕ κ, i ≠ j → ∃ ε > 0, Disjoint
      (Sum.elim (fun i => brokenNhd (timed M) ((v i 0).prodMk (heights (k i) 0))
        ((v i 1).prodMk (heights (k i) 1))) N' i ε)
      (Sum.elim (fun i => brokenNhd (timed M) ((v i 0).prodMk (heights (k i) 0))
        ((v i 1).prodMk (heights (k i) 1))) N' j ε) := by
    have hmix : ∀ i j, ∃ ε > 0, Disjoint (brokenNhd (timed M) ((v i 0).prodMk (heights (k i) 0))
        ((v i 1).prodMk (heights (k i) 1)) ε) (N' j ε) := fun i j => by
      obtain ⟨ε, hε, U, hU, hd⟩ := exists_disjoint_brokenNhd_nhds (M := timed M) (hpair i 0)
        (hpair i 1) ((w j).prodMk clock)
      obtain ⟨ε', hε', hsub⟩ := (hL' j).near U hU
      exact ⟨min ε ε', lt_min hε hε', hd.mono ((hL i).mono (lt_min hε hε') (min_le_left _ _))
        (((hL' j).mono (lt_min hε hε') (min_le_right _ _)).trans hsub)⟩
    rintro (i | i) (j | j) hij
    · refine exists_disjoint_brokenNhd (hpair i 0) (hpair i 1) fun h => hij (congrArg Sum.inl ?_)
      obtain ⟨h₁, h₂, h₃⟩ := eq_of_translate_prodMk_heights (v := v j) (w := v i)
        (Fin.forall_fin_two.2 h)
      exact (hapart j i h₁ h₂ h₃).symm
    · exact hmix i j
    · obtain ⟨ε, hε, hd⟩ := hmix j i
      exact ⟨ε, hε, hd.symm⟩
    · refine (hL' i).exists_disjoint (hL' j) (hclock _) (hclock _) fun τ hτ => hij ?_
      rw [hw (eq_of_translate_prodMk_clock hτ)]
  have hseq : ∀ a : ℕ → Space (timed M),
      (∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (a ∘ φ) atTop (𝓝 p)) ∨
      ∃ i, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∀ᶠ n in atTop, a (φ n) ∈
        Sum.elim (fun i => brokenNhd (timed M) ((v i 0).prodMk (heights (k i) 0))
          ((v i 1).prodMk (heights (k i) 1))) N' i ε := by
    intro a
    obtain ⟨φ, hφ, h⟩ := hbreak fun n => (timedHomeomorph M).symm (a n)
    simp only [Homeomorph.apply_symm_apply] at h
    rcases h with ⟨p, hp⟩ | ⟨i, hi⟩ | ⟨j, hj⟩
    · refine .inl ⟨timedHomeomorph M p, φ, hφ, ?_⟩
      refine (((timedHomeomorph M).continuous.tendsto p).comp (tendsto_subtype_rng.2 hp)).congr
        fun n => ?_
      exact (timedHomeomorph M).apply_symm_apply _
    · exact .inr ⟨.inl i, φ, hφ, hi⟩
    · refine .inr ⟨.inr j, φ, hφ, fun ε hε => ?_⟩
      have h := (hL' j).eventually_mem translate_mem_timed (l := atTop) (τ := fun _ => 0)
        (w := fun n => withClock ((timedHomeomorph M).symm (a (φ n)))) (ε := ε) ?_ hε
      · filter_upwards [h] with n hn
        exact ((timedHomeomorph M).apply_symm_apply (a (φ n))) ▸ hn
      · simp only [translate_zero]
        exact (continuous_prodMk_clock.tendsto (w j)).comp hj
  obtain ⟨ε₀, hG⟩ := exists_gluedEnds (L := Sum.elim L L')
    (by rintro (i | j); exacts [(hL i).isOpen, (hL' j).isOpen])
    (by rintro (i | j); exacts [(hL i).mono, (hL' j).mono])
    (by rintro (i | j); exacts [(hL i).continuousOn, (hL' j).continuousOn])
    (by rintro (i | j); exacts [(hL i).large, (hL' j).large])
    (by rintro (i | j); exacts [(hL i).exists_glued, (hL' j).exists_glued])
    (by rintro (i | j); exacts [(hL i).unique, (hL' j).unique])
    (by rintro (i | j); exacts [(hL i).no_limit, (hL' j).no_limit]) hpairs hseq
  have := t2Space (M := timed M) translate_mem_timed exists_ne_of_mem_timed
  have := secondCountableTopology (M := timed M) translate_mem_timed
  have key := (ZMod.natCast_eq_zero_iff_even).1
    (hG.natCast_card_eq_zero (exists_chart_timed hchart))
  rwa [Nat.card_sum] at key

end FloerAnalysis.Orbits
