/-
The real line cut at finitely many points.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Arguments

/-!
# The cut line

The boundary of a disc of a link is cut at the punctures.  If an argument of a function along the
boundary is known on each arc, then the changes of these arguments add up.

## Main definitions

* `KnotContact.cutArc t i`: the arcs of the real line, cut at the points `t`.
* `KnotContact.arcStart t i`, `KnotContact.arcEnd t i`: their ends.

## Main results

* `KnotContact.exists_argument_arcs`: the argument of a function on the arcs.
-/

open Set Filter Topology Real

noncomputable section

namespace KnotContact

/-- The arc `i` of the real line, cut at the points `t`. -/
def cutArc {k : ℕ} (t : Fin k → ℝ) (i : Fin (k + 1)) : Set ℝ :=
  {s | ∀ j : Fin k, if j.castSucc < i then t j < s else s < t j}

variable {k : ℕ} {t : Fin k → ℝ}

theorem isPreconnected_cutArc (i : Fin (k + 1)) : IsPreconnected (cutArc t i) := by
  have h1 : cutArc t i = ⋂ j : Fin k, if j.castSucc < i then Ioi (t j) else Iio (t j) := by
    ext s
    simp only [cutArc, mem_ofPred_eq, mem_iInter]
    refine forall_congr' fun j => ?_
    split_ifs <;> rfl
  rw [h1]
  refine (ordConnected_iInter fun j => ?_).isPreconnected
  split_ifs
  exacts [ordConnected_Ioi, ordConnected_Iio]

theorem ne_of_mem_cutArc {i : Fin (k + 1)} {s : ℝ} (hs : s ∈ cutArc t i) (j : Fin k) : s ≠ t j := by
  have h1 := hs j
  split_ifs at h1
  exacts [h1.ne', h1.ne]

theorem exists_mem_cutArc (ht : StrictMono t) {s : ℝ} (hs : ∀ j, s ≠ t j) :
    ∃ i, s ∈ cutArc t i := by
  rcases (Finset.univ.filter fun j => t j < s).eq_empty_or_nonempty with h1 | h1
  · refine ⟨0, fun j => ?_⟩
    rw [if_neg (Fin.not_lt_zero _)]
    have h2 : j ∉ Finset.univ.filter fun j => t j < s := h1 ▸ Finset.notMem_empty j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at h2
    exact lt_of_le_of_ne h2 (hs j)
  · have h2 := Finset.max'_mem _ h1
    set m := Finset.max' _ h1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h2
    refine ⟨m.succ, fun j => ?_⟩
    split_ifs with h3
    · exact (ht.monotone (Fin.castSucc_lt_succ_iff.1 h3)).trans_lt h2
    · refine lt_of_le_of_ne (not_lt.1 fun h4 => h3 (Fin.castSucc_lt_succ_iff.2
        (Finset.le_max' _ j ?_))) (hs j)
      simpa using h4

/-- The beginning of the arc `i`. -/
def arcStart (t : Fin k → ℝ) : Fin (k + 1) → Filter ℝ :=
  Fin.cons atBot fun j => 𝓝[>] t j

/-- The end of the arc `i`. -/
def arcEnd (t : Fin k → ℝ) : Fin (k + 1) → Filter ℝ :=
  Fin.snoc (fun j => 𝓝[<] t j) atTop

theorem cutArc_mem_arcStart (ht : StrictMono t) (i : Fin (k + 1)) : cutArc t i ∈ arcStart t i := by
  refine eventually_all.2 fun j => ?_
  refine Fin.cases ?_ (fun l => ?_) i
  · simpa [arcStart] using eventually_lt_atBot (t j)
  · simp only [arcStart, Fin.cons_succ, Fin.castSucc_lt_succ_iff]
    split_ifs with h1
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ht.monotone h1).trans_lt hs
    · exact nhdsWithin_le_nhds (Iio_mem_nhds (ht (not_le.1 h1)))

theorem cutArc_mem_arcEnd (ht : StrictMono t) (i : Fin (k + 1)) : cutArc t i ∈ arcEnd t i := by
  refine eventually_all.2 fun j => ?_
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simpa [arcEnd, Fin.castSucc_lt_last] using eventually_gt_atTop (t j)
  · simp only [arcEnd, Fin.snoc_castSucc, Fin.castSucc_lt_castSucc_iff]
    split_ifs with h1
    · exact nhdsWithin_le_nhds (Ioi_mem_nhds (ht h1))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact hs.trans_le (ht.monotone (not_lt.1 h1))

theorem arcStart_neBot (i : Fin (k + 1)) : (arcStart t i).NeBot := by
  refine Fin.cases ?_ (fun l => ?_) i
  · exact atBot_neBot
  · exact nhdsGT_neBot _

theorem arcEnd_neBot (i : Fin (k + 1)) : (arcEnd t i).NeBot := by
  refine Fin.lastCases ?_ (fun l => ?_) i
  · simpa [arcEnd] using atTop_neBot
  · simpa [arcEnd] using nhdsLT_neBot (t l)

/-- The change of an argument up to the end of an arc is the sum of those along the arcs. -/
theorem exists_argument_arcs (ht : StrictMono t) {f : ℝ → ℂ} {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hf : ∀ s, HasArg (f s) (ψ s)) {G : Fin (k + 1) → ℝ → ℝ} {x y : Fin (k + 1) → ℝ}
    (hG : ∀ i, ContinuousOn (G i) (cutArc t i))
    (hGf : ∀ i, ∀ s ∈ cutArc t i, HasArg (f s) (G i s))
    (hx : ∀ i, Tendsto (G i) (arcStart t i) (𝓝 (x i)))
    (hy : ∀ i, Tendsto (G i) (arcEnd t i) (𝓝 (y i))) :
    ∃ n : Fin (k + 1) → ℤ, (∀ i, ∀ s ∈ cutArc t i, ψ s = G i s + 2 * π * n i) ∧
      (∀ i, Tendsto ψ (arcStart t i) (𝓝 (x i + 2 * π * n i))) ∧
      (∀ i, Tendsto ψ (arcEnd t i) (𝓝 (y i + 2 * π * n i))) ∧
      ∀ i, ∑ j ∈ Finset.Iic i, (y j - x j) = y i + 2 * π * n i - (x 0 + 2 * π * n 0) := by
  have key : ∀ i, ∃ n : ℤ, ∀ s ∈ cutArc t i, G i s + 2 * π * n = ψ s := fun i => by
    have := arcStart_neBot (t := t) i
    obtain ⟨s₀, hs₀⟩ := Filter.nonempty_of_mem (cutArc_mem_arcStart ht i)
    obtain ⟨n, hn⟩ := ((hf s₀).exists_eq_add (hGf i s₀ hs₀))
    refine ⟨n, fun s hs => ?_⟩
    have h1 := HasArg.sub_eq_sub (isPreconnected_cutArc i) hψ.continuousOn (hG i) (fun s _ => hf s)
      (hGf i) hs₀ hs
    linarith
  choose n hn using key
  have h1 : ∀ i, Tendsto ψ (arcStart t i) (𝓝 (x i + 2 * π * n i)) := fun i =>
    ((hx i).add_const _).congr' (mem_of_superset (cutArc_mem_arcStart ht i) (hn i))
  have h2 : ∀ i, Tendsto ψ (arcEnd t i) (𝓝 (y i + 2 * π * n i)) := fun i =>
    ((hy i).add_const _).congr' (mem_of_superset (cutArc_mem_arcEnd ht i) (hn i))
  refine ⟨n, fun i s hs => (hn i s hs).symm, h1, h2, fun i => ?_⟩
  induction i using Fin.induction with
  | zero =>
    rw [show Finset.Iic (0 : Fin (k + 1)) = {0} by ext; simp, Finset.sum_singleton]
    ring
  | succ j ih =>
    have h3 : y j.castSucc + 2 * π * n j.castSucc = x j.succ + 2 * π * n j.succ := by
      have := arcStart_neBot (t := t) j.succ
      have h4 : Tendsto ψ (𝓝[<] t j) (𝓝 (y j.castSucc + 2 * π * n j.castSucc)) := by
        simpa [arcEnd] using h2 j.castSucc
      exact (tendsto_nhds_unique h4 (hψ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)).trans
        (tendsto_nhds_unique (h1 j.succ) (hψ.continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds)).symm
    have h4 : Finset.Iic j.succ = insert j.succ (Finset.Iic j.castSucc) := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff,
        Fin.val_succ, Fin.val_castSucc]
      omega
    rw [h4, Finset.sum_insert (by simp), ih, h3]
    ring

end KnotContact
