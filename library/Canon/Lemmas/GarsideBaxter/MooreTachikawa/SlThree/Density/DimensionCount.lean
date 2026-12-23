/-
Two points of the trinion of SL₃ glued along a moment without three distinct eigenvalues.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.CellGenerators
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Density.CellFibre
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Density.OrbitBound
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlThree.Density.RegularFibre
import Mathlib.Algebra.CharP.Algebra

/-!
# Glued points without three distinct eigenvalues

Two points of the trinion over a field, in the cell and glued along the third moment, depend on at
most thirty-five parameters if the glued moment has a multiple eigenvalue: `5 + 15 + 15` where it
has no cyclic vector, `7 + 14 + 14` where it has one.  As the components of the glued locus have
dimension at least thirty-six, three distinct eigenvalues are dense there.

## Main definitions

* `GarsideBaxter.MooreTachikawa.SlThree.Triple.coordSet`: the set of all coordinates of a triple.

## Main results

* `GarsideBaxter.MooreTachikawa.SlThree.Triple.eRk_coordSet_union_le`: the count.
-/

open AlgebraicIndependent Matrix Function

namespace GarsideBaxter.MooreTachikawa.SlThree

variable {L : Type*} [Field L] [Algebra ℂ L]

open Density

namespace Triple

/-- All coordinates of a triple. -/
def coordSet (x : Triple L) : Set L :=
  (⋃ l, Set.range (uncurry (x.moment l))) ∪
    (⋃ i, Set.range (uncurry (x.tensor i))) ∪ ⋃ i, Set.range (uncurry (x.cotensor i))

variable {x y : Triple L}

/-- All coordinates lie in a subfield if each does. -/
theorem coordSet_subset {K : IntermediateField ℂ L}
    (h : (∀ l i j, x.moment l i j ∈ K) ∧ (∀ i j l, x.tensor i j l ∈ K) ∧
      ∀ i j l, x.cotensor i j l ∈ K) : x.coordSet ⊆ K := by
  simp only [coordSet, Set.union_subset_iff, Set.iUnion_subset_iff, Set.range_subset_iff,
    Prod.forall, uncurry_apply_pair, SetLike.mem_coe]
  exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩

omit [Field L] [Algebra ℂ L] in
/-- The coordinates are among those of the triple with the legs moved. -/
theorem coordSet_subset_rotLast (x : Triple L) : x.coordSet ⊆ x.rotLast.coordSet := by
  rintro a ((h | h) | h) <;> obtain ⟨i, ⟨j, l⟩, hp⟩ := Set.mem_iUnion.1 h
  · refine Or.inl (Or.inl (Set.mem_iUnion.2 ⟨i + 2, (j, l), ?_⟩))
    rw [← hp]
    fin_cases i <;> rfl
  · exact Or.inl (Or.inr (Set.mem_iUnion.2 ⟨j, (l, i), hp⟩))
  · exact Or.inr (Set.mem_iUnion.2 ⟨j, (l, i), hp⟩)

/-- Fifteen elements over the third moment give all coordinates of a point of the cell. -/
theorem exists_cellFibre_params (hx : x.Relations) (hx' : x.rotLast.Relations)
    (hx'' : x.rotLast.rotLast.Relations) (ht : x.tensor 0 0 0 ≠ 0) :
    ∃ s : Set L, s.encard ≤ 15 ∧
      x.coordSet ⊆ algebraicSpan ℂ (Set.range (uncurry (x.moment 2)) ∪ s) := by
  obtain ⟨s, hs, hQ, hrow, hz⟩ := exists_fifteen_params (k := ℂ) hx ht fun i j hi hj ↦ by
    have h := hx'.sum_tensor_mul_cotensor 0 j 0 i
    simp only [hi.symm, hj.symm, and_self, if_false, zero_add, add_zero, zero_sub] at h
    change 2 * ∑ l, x.tensor 0 0 l * x.cotensor i j l =
      -(2 * (x.moment 0 0 i * x.moment 1 0 j)) at h
    have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
    exact mul_left_cancel₀ (two_ne_zero (α := L)) (by rw [h]; ring)
  refine ⟨s, hs, ?_⟩
  set K := algebraicSpan ℂ (Set.range (uncurry (x.moment 2)) ∪ s)
  refine coordSet_subset (IsCellData.mem (S := K.toSubalgebra) hx hx' hx''
    (inv_mul_cancel₀ ht) (K.inv_mem (hQ 0).1) ⟨(hQ 0).1, fun i ↦ (hQ _).1, fun i ↦ (hQ _).2.1,
      fun i ↦ (hQ _).2.2, hrow, fun i j l ↦
        hz _ _ _ (Fin.succ_ne_zero i) (Fin.succ_ne_zero j) (Fin.succ_ne_zero l)⟩)

/-- Fourteen elements over a cyclic third moment give all coordinates. -/
theorem exists_regularFibre_coordSet (hx : x.Relations) {v : Fin 3 → ℂ}
    (h : (cyclicFrame (x.moment 2)ᵀ (algebraMap ℂ L ∘ v)).det ≠ 0) :
    ∃ s : Set L, s.encard ≤ 14 ∧
      x.coordSet ⊆ algebraicSpan ℂ (Set.range (uncurry (x.moment 2)) ∪ s) := by
  have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  obtain ⟨s, hs, h₀⟩ := exists_six_params (k := ℂ) (hx.trace_moment 0)
  set D := Set.range (uncurry (x.moment 2))
  have h₂ : ∀ i j, x.moment 2 i j ∈ algebraicSpan ℂ D := fun i j ↦
    subset_algebraicSpan _ ⟨(i, j), rfl⟩
  have hpair : ({(x.moment 0 * x.moment 0).trace, (x.moment 0).det} ∪ s : Set L) ⊆
      algebraicSpan ℂ (D ∪ s) := by
    refine Set.union_subset ?_ (Set.subset_union_right.trans (subset_algebraicSpan _))
    rw [← hx.trace_sq_moment 2, ← hx.det_moment 2]
    refine Set.Subset.trans (Set.insert_subset ?_ (Set.singleton_subset_iff.2 (det_mem h₂)))
      (algebraicSpan_mono Set.subset_union_left)
    exact sum_mem fun i _ ↦ mul_mem_entries h₂ h₂ i i
  obtain ⟨t, ht, hmem⟩ := exists_regularFibre_params hx h (s := s)
    fun i j ↦ algebraicSpan_le hpair (h₀ i j)
  exact ⟨t, ht.trans ((add_le_add hs le_rfl).trans_eq (by norm_num)), coordSet_subset hmem⟩

/-- **The count**: glued points whose glued moment has a multiple eigenvalue depend on at most
thirty-five parameters, if fifteen give each over that moment. -/
theorem eRk_coordSet_union_le (hx : x.Relations) (hy : y.Relations)
    (hsx : ∃ s : Set L, s.encard ≤ 15 ∧
      x.coordSet ⊆ algebraicSpan ℂ (Set.range (uncurry (x.moment 2)) ∪ s))
    (hsy : ∃ s : Set L, s.encard ≤ 15 ∧
      y.coordSet ⊆ algebraicSpan ℂ (Set.range (uncurry (y.moment 2)) ∪ s))
    (hglue : y.moment 2 = (x.moment 2)ᵀ)
    (hd : (x.moment 2 * x.moment 2).trace ^ 3 - 54 * (x.moment 2).det ^ 2 = 0) :
    (matroid ℂ L).eRk (x.coordSet ∪ y.coordSet) ≤ 35 := by
  set ν := x.moment 2
  have := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  set D := Set.range (uncurry ν)
  have hD : Set.range (uncurry (y.moment 2)) = D := by
    rw [hglue]
    exact (Equiv.prodComm (Fin 3) (Fin 3)).surjective.range_comp (uncurry ν)
  obtain ⟨a, b, s, t, ha, hs, ht, hxs, hyt, hab⟩ : ∃ (a b : ℕ) (s t : Set L),
      (matroid ℂ L).eRk D ≤ a ∧ s.encard ≤ b ∧ t.encard ≤ b ∧
      x.coordSet ⊆ algebraicSpan ℂ (D ∪ s) ∧ y.coordSet ⊆ algebraicSpan ℂ (D ∪ t) ∧
      a + b + b ≤ 35 := by
    by_cases h : (∀ v : Fin 3 → ℂ, (cyclicFrame νᵀ (algebraMap ℂ L ∘ v)).det = 0) ∨
        ∀ v : Fin 3 → ℂ, (cyclicFrame ν (algebraMap ℂ L ∘ v)).det = 0
    · obtain ⟨u, hu, hν⟩ : ∃ u : Set L, u.encard ≤ 5 ∧ ∀ i j, ν i j ∈ algebraicSpan ℂ u := by
        rcases h with h | h
        · obtain ⟨u, hu, hν⟩ := exists_five_params_of_forall
            (by rw [trace_transpose]; exact hx.trace_moment 2) h
          exact ⟨u, hu, fun i j ↦ hν j i⟩
        · exact exists_five_params_of_forall (hx.trace_moment 2) h
      obtain ⟨s, hs, hxs⟩ := hsx
      obtain ⟨t, ht, hyt⟩ := hsy
      refine ⟨5, 15, s, t, ?_, hs, ht, hxs, hD ▸ hyt, le_rfl⟩
      refine (eRk_le_add (s := ∅) (u := u) (Set.range_subset_iff.2 fun p ↦ ?_)).trans ?_
      · rw [Set.empty_union]
        exact hν p.1 p.2
      · simpa using hu
    · push Not at h
      obtain ⟨⟨v, hv⟩, w, hw⟩ := h
      obtain ⟨s, hs, hxs⟩ := exists_regularFibre_coordSet hx hv
      obtain ⟨t, ht, hyt⟩ := exists_regularFibre_coordSet hy (v := w)
        (by rwa [hglue, transpose_transpose])
      obtain ⟨u, hu, hν⟩ := exists_seven_params (k := ℂ) (hx.trace_moment 2) (sub_eq_zero.1 hd)
      refine ⟨7, 14, s, t, ?_, hs, ht, hxs, hD ▸ hyt, le_rfl⟩
      refine (eRk_le_add (s := ∅) (u := u) (Set.range_subset_iff.2 fun p ↦ ?_)).trans ?_
      · rw [Set.empty_union]
        exact hν p.1 p.2
      · simpa using hu
  refine (eRk_le_add (s := D) (u := s ∪ t) (Set.union_subset
    (hxs.trans (algebraicSpan_mono (Set.union_subset_union_right _ Set.subset_union_left)))
    (hyt.trans (algebraicSpan_mono
      (Set.union_subset_union_right _ Set.subset_union_right))))).trans ?_
  calc (matroid ℂ L).eRk D + (s ∪ t).encard ≤ (a : ℕ∞) + ((b : ℕ∞) + b) :=
        add_le_add ha ((Set.encard_union_le s t).trans (add_le_add hs ht))
    _ ≤ 35 := by exact_mod_cast (add_assoc a b b).symm.trans_le hab

end Triple

end GarsideBaxter.MooreTachikawa.SlThree
