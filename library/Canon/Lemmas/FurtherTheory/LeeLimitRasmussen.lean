/-
Rasmussen's invariant read off the late pages of the Lee spectral sequence.
-/
import Canon.Khovanov.LeeSpectralSequence
import Canon.Lemmas.Homology.PageComputation
import Canon.Lemmas.Khovanov.LeePageHomology
import Canon.Lemmas.Khovanov.Rasmussen
import Canon.Lemmas.Lee.HomologicalGrading

/-!
# Rasmussen's invariant from the late pages

When the late pages of the Lee spectral sequence have nothing in quantum degrees above `1` and
something in the bidegree `(0, 1)`, the greatest grading of a class of Lee homology is `1`, so
Rasmussen's invariant is `0`.

* `FurtherTheory.rasmussenS_eq_zero_of_leePage`.
-/

namespace FurtherTheory

open KhovanovB Diagram FilteredComplex

variable {D : PD} {o : D.Orientation}

/-- A cycle of one height in the step `n` is a boundary when the graded pieces from `n` on
vanish. -/
theorem mem_range_of_grHomology {i m : ℤ}
    (hgr : ∀ j, m ≤ j → Subsingleton
      (grHomology (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o i) j))
    {n : ℤ} (hn : m ≤ n) {z : EnhancedState D → ℚ} (hz : z ∈ qFiltrationDegree D o i n)
    (hzk : z ∈ LinearMap.ker (leeDifferential D)) : z ∈ LinearMap.range (leeDifferential D) := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun x : EnhancedState D => x.qDegree
    + ((Finset.univ.filter fun c => D.sign o c = 1).card : ℤ)
    - 2 * ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ)).bddAbove
  suffices H : ∀ (t : ℕ) (n : ℤ), m ≤ n → b - n < t → ∀ z ∈ qFiltrationDegree D o i n,
      z ∈ LinearMap.ker (leeDifferential D) → z ∈ LinearMap.range (leeDifferential D) from
    H ((b - n).toNat + 1) n hn (by omega) z hz hzk
  intro t
  induction t with
  | zero =>
    intro n _ ht z hz _
    have h0 : z = 0 := funext fun x => by_contra fun hx => by
      have h1 := ((mem_qFiltrationDegree_iff o i n z).1 hz x hx).2
      have h2 := hb ⟨x, rfl⟩
      simp only at h2
      omega
    exact h0 ▸ Submodule.zero_mem _
  | succ t ih =>
    intro n hn ht z hz hzk
    have h := hgr n hn
    rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top] at h
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (h ⟨hz, hzk⟩)
    rw [← huv]
    exact Submodule.add_mem _ (ih (n + 1) (by omega) (by omega) u hu.1 hu.2) hv.2

/-- A cycle in the step `n` is a boundary when the graded pieces of all heights from `n` on
vanish. -/
theorem mem_range_of_mem_qFiltration {m : ℤ}
    (hgr : ∀ i j, m ≤ j → Subsingleton
      (grHomology (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o i) j))
    {n : ℤ} (hn : m ≤ n) {z : EnhancedState D → ℚ} (hz : z ∈ qFiltration D o n)
    (hzk : z ∈ LinearMap.ker (leeDifferential D)) : z ∈ LinearMap.range (leeDifferential D) := by
  rw [← sum_heightPart z]
  refine Submodule.sum_mem _ fun h _ => ?_
  refine mem_range_of_grHomology (i := h - ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ))
    (hgr _) hn ((mem_qFiltrationDegree_iff o _ n _).2 fun x hx => ?_) (heightPart_mem_ker h hzk)
  rw [heightPart_apply] at hx
  split_ifs at hx with hh
  · refine ⟨?_, (mem_qFiltration_iff _ _ _ _).1 hz x hx⟩
    unfold EnhancedState.homologicalDegree EnhancedState.height at *
    omega
  · exact absurd rfl hx

/-- **Rasmussen's invariant is `0`** when the late pages have nothing above the quantum degree `1`
and something in the bidegree `(0, 1)`. -/
theorem rasmussenS_eq_zero_of_leePage {k₀ : ℕ}
    (hzero : ∀ k, k₀ ≤ k → ∀ i j : ℤ, 2 ≤ j → Subsingleton (leePage D o k i j))
    (hone : ∀ k, k₀ ≤ k → Nontrivial (leePage D o k 0 1)) : rasmussenS D o = 0 := by
  have hgr : ∀ i j : ℤ, 2 ≤ j → Subsingleton
      (grHomology (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o i) j) := by
    intro i j hj
    obtain ⟨k₁, hk₁⟩ := exists_forall_nonempty_leePage_equiv_grHomology o i
    obtain ⟨e⟩ := hk₁ _ (le_max_right k₀ k₁) j
    have := hzero _ (le_max_left k₀ k₁) i j hj
    exact e.symm.injective.subsingleton
  have hgr1 : Nontrivial
      (grHomology (leeDifferential D) (leeDifferential D) (qFiltrationDegree D o 0) 1) := by
    obtain ⟨k₁, hk₁⟩ := exists_forall_nonempty_leePage_equiv_grHomology o 0
    obtain ⟨e⟩ := hk₁ _ (le_max_right k₀ k₁) 1
    have := hone _ (le_max_left k₀ k₁)
    exact e.injective.nontrivial
  have hanti : qFiltration D o 2 ≤ qFiltration D o 1 := fun f hf =>
    (mem_qFiltration_iff _ _ _ _).2 fun x hx => by
      have := (mem_qFiltration_iff _ _ _ _).1 hf x hx
      omega
  suffices h : IsGreatest {i | ∃ x : LeeHomology D,
      x ≠ 0 ∧ x ∈ leeFiltration D o i ∧ x ∉ leeFiltration D o (i + 1)} 1 by
    show sSup _ - 1 = 0
    rw [h.csSup_eq, sub_self]
  refine ⟨?_, fun i hi => ?_⟩
  · obtain ⟨y, hy⟩ := exists_ne (0 : grHomology (leeDifferential D) (leeDifferential D)
      (qFiltrationDegree D o 0) 1)
    obtain ⟨⟨z, hz, hzk⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    set x : LeeHomology D := Submodule.Quotient.mk ⟨z, hzk⟩ with hx
    have hx1 : x ∈ leeFiltration D o 1 :=
      (mem_inducedFiltration_iff (leeDifferential D) (qFiltration D o)).2
        ⟨⟨z, hzk⟩, (Submodule.mem_inf.1 hz).1, rfl⟩
    have hx2 : x ∉ leeFiltration D o (1 + 1) := by
      intro h
      obtain ⟨⟨z', hz'k⟩, hz', he⟩ :=
        (mem_inducedFiltration_iff (leeDifferential D) (qFiltration D o)).1 h
      have hsub := (Submodule.Quotient.eq _).1 he.symm
      obtain ⟨w, hw⟩ : z - z' ∈ LinearMap.range (leeDifferential D) := hsub
      refine hy ((Submodule.Quotient.mk_eq_zero _).2 ?_)
      set h₀ : ℤ := ((Finset.univ.filter fun c => D.sign o c = -1).card : ℤ) with hh₀
      have hzz : heightPart D h₀ z = z := heightPart_eq_self fun y hy => by
        have := ((mem_qFiltrationDegree_iff o 0 1 z).1 hz y hy).1
        unfold EnhancedState.homologicalDegree EnhancedState.height at *
        omega
      have hz'2 : heightPart D h₀ z' ∈ qFiltrationDegree D o 0 (1 + 1) :=
        (mem_qFiltrationDegree_iff o _ _ _).2 fun y hy => by
          rw [heightPart_apply] at hy
          split_ifs at hy with hh
          · refine ⟨?_, (mem_qFiltration_iff _ _ _ _).1 hz' y hy⟩
            unfold EnhancedState.homologicalDegree EnhancedState.height at *
            omega
          · exact absurd rfl hy
      have hsplit : z = heightPart D h₀ z' + heightPart D h₀ (leeDifferential D w) := by
        rw [hw, ← map_add, add_sub_cancel, hzz]
      rw [Submodule.submoduleOf, Submodule.mem_comap]
      show z ∈ qFiltrationDegree D o 0 (1 + 1) ⊓ LinearMap.ker (leeDifferential D) ⊔
        qFiltrationDegree D o 0 1 ⊓ LinearMap.range (leeDifferential D)
      rw [hsplit]
      refine Submodule.add_mem_sup ⟨hz'2, heightPart_mem_ker _ hz'k⟩ ⟨?_, ?_⟩
      · rw [show heightPart D h₀ (leeDifferential D w) = z - heightPart D h₀ z' from
          eq_sub_of_add_eq' hsplit.symm]
        exact Submodule.sub_mem _ hz (qFiltrationDegree_antitone o 0 (by norm_num) hz'2)
      · exact ⟨heightPart D (h₀ - 1) w, by rw [leeDifferential_heightPart, sub_add_cancel]⟩
    exact ⟨x, fun h0 => hx2 (h0 ▸ Submodule.zero_mem _), hx1, hx2⟩
  · obtain ⟨x, hx0, hxi, -⟩ := hi
    by_contra hlt
    obtain ⟨⟨z, hzk⟩, hz, rfl⟩ :=
      (mem_inducedFiltration_iff (leeDifferential D) (qFiltration D o)).1 hxi
    refine hx0 ((Submodule.Quotient.mk_eq_zero _).2 ?_)
    exact mem_range_of_mem_qFiltration hgr (by omega) hz hzk

end FurtherTheory
