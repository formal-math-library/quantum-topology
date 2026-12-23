/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Triangulation.BoundarySigns
import Canon.Lemmas.Triangulation.CofaceBound
import Canon.Lemmas.Triangulation.Purity

/-!
# The two sides of a simplex of codimension one

In a triangulated oriented closed manifold a simplex of codimension one is a face of two top
simplices, which induce opposite signs on it.  So each of its sides belongs to one top simplex.

## Main results

* `TriangulationB.IsOfClass.exists_orientation_sign_eq`: the signs orient the triangulation.
* `TriangulationB.IsOfClass.existsUnique_face_eq`: the top simplex on a side.
-/

open Module Finset
open scoped Manifold

namespace TriangulationB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M] {T : TriangulationB M} {d : ℕ}

/-- The signs of a fundamental cycle orient the triangulation. -/
theorem IsOfClass.exists_orientation_sign_eq (hT : T.IsOfClass I 1) {o : Manifold.Orientation I M}
    {ε : T.Simplex (d + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε)) :
    ∃ oT : T.Orientation (d + 1), oT.sign = ε := by
  have : T2Space M := T.toHomeomorph.t2Space
  obtain ⟨oT, hoT⟩ := hT.exists_orientation_isFundamental o hε.1
  exact ⟨oT, (hT.signs_unique (oT.isFundamentalCycle_singularChain_iff.2 hoT) hε).symm⟩

/-- **Each side of a simplex of codimension one** belongs to one top simplex. -/
theorem IsOfClass.existsUnique_face_eq (hT : T.IsOfClass I 1) {o : Manifold.Orientation I M}
    {ε : T.Simplex (d + 1) → ℤˣ} (hε : Manifold.IsFundamentalCycle o (T.signedChain ε))
    (t : T.Simplex d) (u : ℤˣ) :
    ∃! a : T.Simplex (d + 1) × Fin (d + 2), a.1.face a.2 = t ∧ (-1) ^ (a.2 : ℕ) * ε a.1 = u := by
  classical
  have : T2Space M := T.toHomeomorph.t2Space
  obtain ⟨oT, rfl⟩ := hT.exists_orientation_sign_eq hε
  let A : Finset (T.Simplex (d + 1) × Fin (d + 2)) := univ.filter fun a => a.1.face a.2 = t
  have hmem : ∀ {a}, a ∈ A ↔ a.1.face a.2 = t := fun {a} => by simp [A]
  have hA : A.card ≤ 2 := by
    refine (card_le_card_of_injOn (t := univ.filter fun s : T.Simplex (d + 1) => t.1 ⊆ s.1) Prod.fst
      (fun a ha => ?_) fun a ha b hb h => ?_).trans ?_
    · rw [coe_filter, Set.mem_ofPred_eq, ← hmem.1 ha]
      exact ⟨mem_univ _, erase_subset _ _⟩
    · obtain ⟨s, i⟩ := a
      obtain ⟨s', j⟩ := b
      obtain rfl : s = s' := h
      exact congrArg _ (s.face_injective ((hmem.1 ha).trans (hmem.1 hb).symm))
    · rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
      exact oT.natCard_cofaces_le_two hε t
  let f (a : T.Simplex (d + 1) × Fin (d + 2)) : ℤˣ := (-1) ^ (a.2 : ℕ) * oT.sign a.1
  have hsum : ∑ a ∈ A, ((f a : ℤˣ) : ℤ) = 0 := by
    have h := oT.boundary_eq_zero t.1 t.2.1
    rw [finsum_eq_sum_of_fintype, ← Fintype.sum_prod_type'] at h
    rw [sum_filter]
    refine (sum_congr rfl fun a _ => if_congr ?_ ?_ rfl).trans h
    · rw [Subtype.ext_iff]
      rfl
    · simp [f]
  have hne : A.Nonempty := by
    obtain ⟨s, hs, hcard, hts⟩ := hT.exists_top_containing t.2.1
    rw [hε.1] at hcard
    obtain ⟨i, hi⟩ := Simplex.exists_face_eq (t := t) (s := ⟨s, hs, hcard⟩) hts
    exact ⟨(_, i), hmem.2 hi⟩
  obtain ⟨a, ha, hau⟩ : ∃ a ∈ A, f a = u := by
    by_contra! h
    rw [sum_congr rfl fun a ha => congrArg Units.val (Int.units_ne_iff_eq_neg.1 (h a ha)),
      sum_const, smul_eq_zero] at hsum
    exact hsum.elim (card_ne_zero.2 hne) (Units.ne_zero _)
  refine ⟨a, ⟨hmem.1 ha, hau⟩, fun b hb => ?_⟩
  by_contra hba
  have h : A = {b, a} := (eq_of_subset_of_card_le (insert_subset (hmem.2 hb.1)
    (singleton_subset_iff.2 ha)) (hA.trans (card_pair hba).ge)).symm
  rw [h, sum_pair hba, show f b = u from hb.2, hau, ← two_mul] at hsum
  exact mul_ne_zero two_ne_zero (Units.ne_zero u) hsum

end TriangulationB
