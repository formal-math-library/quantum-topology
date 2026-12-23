/-
Lifts of paths of unordered pairs.
-/
import Canon.Lemmas.HandleCalculus.LineField.Proofs.Pairs
import Canon.Lemmas.HandleCalculus.LineField.Proofs.SheetChart
import Canon.Lemmas.Topology.LogChange

/-!
# Paths of pairs

A path of unordered pairs that lifts near each time lifts to two paths; round a small circle of a
sheet this reads the index of pushed pairs.

## Main results

* `HandleCalculus.LineField.exists_continuousOn_lift_sym2`: paths of pairs lift.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

open scoped Real

namespace HandleCalculus.LineField

/-- A path of unordered pairs that lifts locally to two continuous paths lifts to two continuous
paths. -/
theorem exists_continuousOn_lift_sym2 {F : Type*} [TopologicalSpace F] {P : ℝ → Sym2 F}
    {p q : ℝ} (hpq : p ≤ q)
    (h : ∀ t ∈ Icc p q, ∃ U ∈ 𝓝 t, ∃ A : ℝ → F × F,
      ContinuousOn A (U ∩ Icc p q) ∧ ∀ u ∈ U ∩ Icc p q, P u = s((A u).1, (A u).2)) :
    ∃ A : ℝ → F × F, ContinuousOn A (Icc p q) ∧ ∀ u ∈ Icc p q, P u = s((A u).1, (A u).2) := by
  choose U hU A hA hAP using h
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (c := fun t : Icc p q =>
    interior (U t t.2)) isCompact_Icc (fun _ => isOpen_interior)
    fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, mem_interior_iff_mem_nhds.2 (hU t ht)⟩
  let m : ℕ → ℝ := fun n => min q (p + n * (δ / 2))
  have hm : ∀ n, m n ∈ Icc p q := fun n =>
    ⟨le_min hpq (le_add_of_nonneg_right (by positivity)), min_le_left _ _⟩
  suffices H : ∀ n, ∃ B : ℝ → F × F, ContinuousOn B (Icc p (m n)) ∧
      ∀ u ∈ Icc p (m n), P u = s((B u).1, (B u).2) by
    obtain ⟨n, hn⟩ := exists_nat_ge ((q - p) / (δ / 2))
    obtain ⟨B, hB, hBP⟩ := H n
    have hq : m n = q := min_eq_left (by rw [div_le_iff₀ (half_pos hδ)] at hn; linarith)
    exact ⟨B, hq ▸ hB, hq ▸ hBP⟩
  intro n
  induction n with
  | zero =>
    have h0 : m 0 = p := by simp [m, hpq]
    rw [h0, Icc_self]
    refine ⟨fun _ => A p (left_mem_Icc.2 hpq) p, continuousOn_const, fun u hu => ?_⟩
    rw [mem_singleton_iff.1 hu]
    exact hAP p (left_mem_Icc.2 hpq) p ⟨mem_of_mem_nhds (hU _ _), left_mem_Icc.2 hpq⟩
  | succ n ih =>
    obtain ⟨B, hB, hBP⟩ := ih
    obtain ⟨i, hi⟩ := hball _ (hm n)
    have hle : m n ≤ m (n + 1) :=
      min_le_min le_rfl (by push_cast; linarith)
    have hstep : m (n + 1) - m n ≤ δ / 2 := by
      simp only [m, Nat.cast_add, Nat.cast_one]
      rcases le_total q (p + n * (δ / 2)) with h | h
      · rw [min_eq_left h]
        linarith [min_le_left q (p + (n + 1) * (δ / 2))]
      · rw [min_eq_right h]
        linarith [min_le_right q (p + (n + 1) * (δ / 2))]
    have hsub : Icc (m n) (m (n + 1)) ⊆ U i i.2 ∩ Icc p q := fun u hu =>
      ⟨interior_subset (hi (by
          rw [mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hu.1)]
          linarith [hu.2])),
        (hm n).1.trans hu.1, hu.2.trans (hm (n + 1)).2⟩
    obtain ⟨D, hD, hDP, hDm⟩ : ∃ D : ℝ → F × F, ContinuousOn D (Icc (m n) (m (n + 1))) ∧
        (∀ u ∈ Icc (m n) (m (n + 1)), P u = s((D u).1, (D u).2)) ∧ D (m n) = B (m n) := by
      have hmm := left_mem_Icc.2 hle
      have e := (hBP _ (right_mem_Icc.2 (hm n).1)).symm.trans (hAP i i.2 _ (hsub hmm))
      rcases Sym2.eq_iff.1 e with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨A i i.2, (hA i i.2).mono hsub, fun u hu => hAP i i.2 u (hsub hu),
          Prod.ext h1.symm h2.symm⟩
      · exact ⟨fun u => (A i i.2 u).swap, continuous_swap.comp_continuousOn ((hA i i.2).mono hsub),
          fun u hu => (hAP i i.2 u (hsub hu)).trans Sym2.eq_swap, Prod.ext h1.symm h2.symm⟩
    refine ⟨fun u => if u ≤ m n then B u else D u, ?_, fun u hu => ?_⟩
    · rw [← Icc_union_Icc_eq_Icc (hm n).1 hle]
      refine ContinuousOn.union_of_isClosed (hB.congr fun u hu => if_pos hu.2)
        (hD.congr fun u hu => ?_) isClosed_Icc isClosed_Icc
      rcases hu.1.eq_or_lt with rfl | hlt
      · rw [if_pos le_rfl, hDm]
      · exact if_neg hlt.not_ge
    · beta_reduce
      split_ifs with hun
      · exact hBP u ⟨hu.1, hun⟩
      · exact hDP u ⟨(not_le.1 hun).le, hu.2⟩

end HandleCalculus.LineField

end
