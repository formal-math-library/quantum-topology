/-
Diagrams modulo those with a black strand on the right of the last red strand.
-/
import Canon.Lemmas.KLR.RedStrandHom
import Mathlib.RingTheory.TwoSidedIdeal.Operations

/-!
# The last red strand on the right

In `T^λ` the idempotents of the triples with a black strand on the right of the last red strand
span a two-sided ideal, and adding the last red strand on the right maps `T^{λ⁻}` onto the
quotient by this ideal.

## Main results

* `FloerLinks.Webster.exists_hom_sub_mem`: every diagram is one with the last red strand
  added on the right, up to the ideal.
-/

universe u v

namespace FloerLinks.Webster

open KLR KLR.TensorProductAlgebra

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin (l + 1) → I → ℕ) {ν : Multiset I}

/-- The idempotents of the triples with a black strand on the right of the last red strand. -/
def notRightIdems : Set (TensorProductAlgebra Q lam ν) :=
  {x | ∃ s : StendhalTriple lam ν, s.kappa (Fin.last l) ≠ Fin.last (Multiset.card ν) ∧
    idem Q lam s = x}

/-- A diagram that starts or ends at a triple with a black strand on the right of the last red
strand, times anything, lies in the ideal of these triples. -/
theorem mul_idem_mul_mem {s : StendhalTriple lam ν}
    (hs : s.kappa (Fin.last l) ≠ Fin.last (Multiset.card ν))
    (x y : TensorProductAlgebra Q lam ν) :
    x * idem Q lam s * y ∈ TwoSidedIdeal.span (notRightIdems Q lam (ν := ν)) :=
  TwoSidedIdeal.mul_mem_right _ _ _
    (TwoSidedIdeal.mul_mem_left _ _ _ (TwoSidedIdeal.subset_span ⟨s, hs, rfl⟩))

/-- A step leaves the last red strand with a black strand on its right, or is a step of the
triples without the last red strand. -/
theorem step_cases {m : Fin (l + 1)} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    s.kappa (Fin.last l) ≠ Fin.last (Multiset.card ν) ∨
      ∃ (m' : Fin l) (s' t' : StendhalTriple (Fin.init lam) ν),
        s'.Step m' t' ∧ m'.castSucc = m ∧ s'.addRed lam = s ∧ t'.addRed lam = t := by
  by_cases hs : s.kappa (Fin.last l) = Fin.last (Multiset.card ν)
  · have hm : m ≠ Fin.last l := by
      rintro rfl
      have h1 := (t.kappa (Fin.last l)).isLt
      have h2 := h.kappa_eq
      rw [hs, Fin.val_last] at h2
      omega
    obtain ⟨m', rfl⟩ := Fin.exists_castSucc_eq.2 hm
    obtain ⟨s', rfl⟩ := StendhalTriple.exists_addRed_eq lam hs
    obtain ⟨t', rfl⟩ := StendhalTriple.exists_addRed_eq lam (t := t)
      ((h.kappa_eq_of_ne hm.symm).trans hs)
    refine Or.inr ⟨m', s', t', ⟨h.seq_eq, ?_, fun m'' hm'' => ?_⟩, rfl, rfl, rfl⟩
    · simpa using h.kappa_eq
    · simpa using h.kappa_eq_of_ne
        (fun e => hm'' (Fin.castSucc_injective l e) : m''.castSucc ≠ m'.castSucc)
  · exact Or.inl hs

/-- A generator of the diagrams is a generator with the last red strand added on the right, or
lies in the ideal. -/
theorem gen_cases (g : StendhalAlgebra.Gen lam ν) :
    (∃ g' : StendhalAlgebra.Gen (Fin.init lam) ν, redStrandFunctors.hom Q lam ν
        (mk Q (Fin.init lam) (StendhalAlgebra.mk Q (Fin.init lam) (FreeAlgebra.ι k g'))) =
          mk Q lam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g))) ∨
      mk Q lam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)) ∈
        TwoSidedIdeal.span (notRightIdems Q lam (ν := ν)) := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · by_cases hs : s.kappa (Fin.last l) = Fin.last (Multiset.card ν)
    · obtain ⟨s', rfl⟩ := StendhalTriple.exists_addRed_eq lam hs
      exact Or.inl ⟨Sum.inl s', redStrandFunctors.hom_idem Q lam ν s'⟩
    · exact Or.inr (TwoSidedIdeal.subset_span ⟨s, hs, rfl⟩)
  · by_cases hs : s.kappa (Fin.last l) = Fin.last (Multiset.card ν)
    · obtain ⟨s', rfl⟩ := StendhalTriple.exists_addRed_eq lam hs
      exact Or.inl ⟨Sum.inr (Sum.inl (a, s')), (redStrandFunctors.hom_mk Q lam ν _).trans
        (congrArg _ (StendhalAlgebra.addRed_dot Q lam a s'))⟩
    · refine Or.inr ?_
      change mk Q lam (StendhalAlgebra.dot Q lam a s) ∈ _
      rw [← StendhalAlgebra.dot_mul_idem, map_mul]
      simpa [idem] using mul_idem_mul_mem Q lam hs (mk Q lam (StendhalAlgebra.dot Q lam a s)) 1
  · by_cases hs : s.kappa (Fin.last l) = Fin.last (Multiset.card ν)
    · obtain ⟨s', rfl⟩ := StendhalTriple.exists_addRed_eq lam hs
      have hadj : s'.Adjacent a := fun m' => by simpa using h m'.castSucc
      exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inl ⟨(a, s'), hadj⟩)),
        (redStrandFunctors.hom_mk Q lam ν _).trans
          (congrArg _ (StendhalAlgebra.addRed_cross Q lam a s' hadj))⟩
    · refine Or.inr ?_
      change mk Q lam (StendhalAlgebra.cross Q lam a s h) ∈ _
      rw [← StendhalAlgebra.cross_mul_idem, map_mul]
      simpa [idem] using
        mul_idem_mul_mem Q lam hs (mk Q lam (StendhalAlgebra.cross Q lam a s h)) 1
  · rcases step_cases lam h with hs | ⟨m', s', t', h', rfl, rfl, rfl⟩
    · refine Or.inr ?_
      change mk Q lam (StendhalAlgebra.up Q lam h) ∈ _
      rw [← StendhalAlgebra.up_mul_idem, map_mul]
      simpa [idem] using mul_idem_mul_mem Q lam hs (mk Q lam (StendhalAlgebra.up Q lam h)) 1
    · exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inl ⟨(m', s', t'), h'⟩))),
        (redStrandFunctors.hom_mk Q lam ν _).trans
          (congrArg _ (StendhalAlgebra.addRed_up Q lam h'))⟩
  · rcases step_cases lam h with hs | ⟨m', s', t', h', rfl, rfl, rfl⟩
    · refine Or.inr ?_
      change mk Q lam (StendhalAlgebra.down Q lam h) ∈ _
      rw [← StendhalAlgebra.idem_mul_down, map_mul]
      simpa [idem] using mul_idem_mul_mem Q lam hs 1 (mk Q lam (StendhalAlgebra.down Q lam h))
    · exact Or.inl ⟨Sum.inr (Sum.inr (Sum.inr (Sum.inr ⟨(m', s', t'), h'⟩))),
        (redStrandFunctors.hom_mk Q lam ν _).trans
          (congrArg _ (StendhalAlgebra.addRed_down Q lam h'))⟩

/-- The unit is the image of the unit under adding the last red strand, up to the ideal. -/
theorem hom_one_sub_one_mem :
    redStrandFunctors.hom Q lam ν 1 - 1 ∈ TwoSidedIdeal.span (notRightIdems Q lam (ν := ν)) := by
  classical
  have h1 : redStrandFunctors.hom Q lam ν 1 =
      ∑ t ∈ Finset.univ.filter fun t : StendhalTriple lam ν =>
        t.kappa (Fin.last l) = Fin.last (Multiset.card ν), idem Q lam t := by
    rw [← map_one (mk Q (Fin.init lam)), redStrandFunctors.hom_mk, StendhalAlgebra.addRed_one,
      StendhalAlgebra.lastRedIdem_eq_sum_filter, map_sum]
    rfl
  rw [h1, ← sum_idem Q lam, ← Finset.sum_filter_add_sum_filter_not (Finset.univ)
    (fun t : StendhalTriple lam ν => t.kappa (Fin.last l) = Fin.last (Multiset.card ν)),
    sub_add_eq_sub_sub, sub_self, zero_sub]
  refine TwoSidedIdeal.neg_mem _ (sum_mem fun t ht => ?_)
  exact TwoSidedIdeal.subset_span ⟨t, (Finset.mem_filter.1 ht).2, rfl⟩

/-- Adding the last red strand on the right is onto modulo the ideal of the triples with a black
strand on its right. -/
theorem exists_hom_sub_mem (x : TensorProductAlgebra Q lam ν) :
    ∃ y : TensorProductAlgebra Q (Fin.init lam) ν,
      redStrandFunctors.hom Q lam ν y - x ∈ TwoSidedIdeal.span (notRightIdems Q lam (ν := ν)) := by
  obtain ⟨x, rfl⟩ := mk_surjective Q lam x
  obtain ⟨p, rfl⟩ := StendhalAlgebra.mk_surjective Q lam x
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    refine ⟨r • 1, ?_⟩
    simp only [AlgHom.commutes, map_smul, Algebra.algebraMap_eq_smul_one, map_one, ← smul_sub]
    rw [Algebra.smul_def]
    exact TwoSidedIdeal.mul_mem_left _ _ _ (hom_one_sub_one_mem Q lam)
  | grade1 g =>
    rcases gen_cases Q lam g with ⟨g', hg⟩ | hg
    · exact ⟨_, by rw [hg, sub_self]; exact TwoSidedIdeal.zero_mem _⟩
    · exact ⟨0, by rw [map_zero, zero_sub]; exact TwoSidedIdeal.neg_mem _ hg⟩
  | mul p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a * b, ?_⟩
    rw [map_mul, map_mul, map_mul]
    have h2 : ∀ X Y A B : TensorProductAlgebra Q lam ν,
        A * B - X * Y = A * (B - Y) + (A - X) * Y := fun X Y A B => by
      rw [mul_sub, sub_mul]; abel
    rw [h2]
    exact TwoSidedIdeal.add_mem _ (TwoSidedIdeal.mul_mem_left _ _ _ hb)
      (TwoSidedIdeal.mul_mem_right _ _ _ ha)
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b, ?_⟩
    rw [map_add, map_add, map_add]
    convert TwoSidedIdeal.add_mem _ ha hb using 1
    abel

end FloerLinks.Webster
