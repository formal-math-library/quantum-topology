import Canon.Lemmas.Hecke.Seminormal.Specht
import Canon.Lemmas.Links.Hecke.SeminormalQInt
import Canon.Lemmas.Links.Proofs.Hecke.JucysMurphy
import Canon.Lemmas.Links.Proofs.Young.TableauOfSize
import Canon.Published.Hecke.SeminormalIdempotent
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# The idempotents of standard tableaux in the Hecke algebras

For a generic parameter each standard Young tableau has a seminormal idempotent in the Hecke
algebra, a product of Lagrange factors in the Jucys–Murphy elements. In
`HeckeAlgebraB.Seminormal.tabIdem` there is one factor for each of the other standard tableaux with
the same number of cells, at a strand where the two tableaux have different contents. In
`Published.Hecke.seminormalIdempotent` there are factors for all strands and all possible contents.
The two products are equal, because they act in the same way on all seminormal representations.

## Main results

* `Published.Links.TableauIdempotent.tabIdem_eq`: the two idempotents agree.
-/

open HeckeAlgebraB HeckeAlgebraB.Seminormal
open Published.Hecke (contentProjection quantumInteger seminormalIdempotent)

namespace Published.Links.TableauIdempotent

variable {k : Type*} [Field k] {q : k} {m : ℕ}

/-- The cell with the number `i` of a standard Young tableau has distance at most `i` from the
corner. -/
theorem add_le (t : Tab m) (i : Fin m) : (t.2.1 i).1 + (t.2.1 i).2 ≤ i := by
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    have hi : t.2.1 i ∈ t.1.1.cells := (t.2.2.mem_iff _).2 ⟨i, rfl⟩
    have key (c : ℕ × ℕ) (hc : c ≤ t.2.1 i) (h : c.1 + c.2 + 1 = (t.2.1 i).1 + (t.2.1 i).2) :
        (t.2.1 i).1 + (t.2.1 i).2 ≤ i := by
      obtain ⟨j, rfl⟩ := (t.2.2.mem_iff c).1 (t.1.1.isLowerSet hc hi)
      have hj : j < i := (t.2.2.mono j i hc).lt_of_ne fun e => by subst e; omega
      have := ih j hj
      have : (j : ℕ) < i := hj
      omega
    rcases h : t.2.1 i with ⟨_ | a, _ | b⟩
    · exact Nat.zero_le _
    · have := key (0, b) (by rw [h]; exact ⟨le_rfl, Nat.le_succ b⟩) (by rw [h]; simp)
      rwa [h] at this
    · have := key (a, 0) (by rw [h]; exact ⟨Nat.le_succ a, le_rfl⟩) (by rw [h]; simp)
      rwa [h] at this
    · have := key (a, b + 1) (by rw [h]; exact ⟨Nat.le_succ a, le_rfl⟩) (by rw [h]; simp; omega)
      rwa [h] at this

/-- The content of the cell with the number `i` of a standard Young tableau is at most `i` in
absolute value. -/
theorem content_mem_Icc (t : Tab m) (i : Fin m) :
    content (t.2.1 i) ∈ Finset.Icc (-i : ℤ) i := by
  have := add_le t i
  rw [Finset.mem_Icc, content]
  omega

open scoped Classical in
/-- The projection of a strand to the content of a cell of one standard tableau multiplies every
standard tableau by `1` or by `0`. -/
theorem yrep_contentProjection_single [Invertible q] (hq : IsGeneric q) (t u : Tab m) (i : Fin m) :
    yrep hq u.1 (contentProjection q i (content (t.2.1 i))) (Finsupp.single u.2 1) =
      (if content (u.2.1 i) = content (t.2.1 i) then 1 else 0 : k) • Finsupp.single u.2 1 := by
  have hinj : Set.InjOn (quantumInteger q) (Finset.Icc (-i : ℤ) i : Finset ℤ) :=
    fun a _ b _ h => hq.qInt_injective (by simpa only [SeminormalQInt.qInt_eq_quantumInteger])
  have hu : Module.End.HasEigenvector (yrep hq u.1 (jm q m i))
      (quantumInteger q (content (u.2.1 i))) (Finsupp.single u.2 1) := by
    refine ⟨Module.End.mem_eigenspace_iff.2 ?_, by simp⟩
    rw [yrep_jm_single hq u i i.2, wtAt, dif_pos i.2, wt, SeminormalQInt.qInt_eq_quantumInteger]
  rw [contentProjection, ← JucysMurphy.jm_eq_jucysMurphy, ← Polynomial.aeval_algHom_apply,
    Module.End.aeval_apply_of_hasEigenvector hu]
  congr 1
  split_ifs with h
  · rw [h, Lagrange.eval_basis_self hinj (content_mem_Icc t i)]
  · exact Lagrange.eval_basis_of_ne (Ne.symm h) (content_mem_Icc u i)

/-- An element of the Hecke algebra at a generic parameter is determined by its action on the
standard tableaux of all shapes. -/
theorem eq_of_yrep_single (hq : IsGeneric q) {x y : HeckeAlgebraB k (q - 1) q m}
    (h : ∀ u : Tab m, yrep hq u.1 x (Finsupp.single u.2 1) =
      yrep hq u.1 y (Finsupp.single u.2 1)) : x = y :=
  (Specht.action_bijective hq m).1 <| funext fun μ =>
    hom_ext_single (A := yrep hq μ x) (B := yrep hq μ y) fun u => h ⟨μ, u⟩

/-- **The two idempotents of a standard tableau agree**: for a generic parameter,
`HeckeAlgebraB.Seminormal.tabIdem` is `Published.Hecke.seminormalIdempotent`. -/
theorem tabIdem_eq [Invertible q] (hq : IsGeneric q) (t : Young.TableauOfSize m) :
    tabIdem hq (TableauOfSize.tabEquiv m t) = seminormalIdempotent q t := by
  classical
  refine eq_of_yrep_single hq fun u => ?_
  have key := map_list_prod_apply (yrep hq u.1) (Finsupp.single u.2 (1 : k)) _ _
    (List.finRange m) fun i _ => yrep_contentProjection_single hq (TableauOfSize.tabEquiv m t) u i
  rw [← List.ofFn_eq_map, ← List.ofFn_eq_map] at key
  rw [yrep_tabIdem_single]
  refine Eq.trans ?_ key.symm
  split_ifs with h
  · subst h
    simp
  · obtain ⟨j, hj, hne⟩ := exists_wtAt_ne hq h
    rw [List.prod_eq_zero, zero_smul]
    refine List.mem_ofFn.2 ⟨⟨j, hj⟩, if_neg fun e => hne ?_⟩
    rw [wtAt, wtAt, dif_pos hj, dif_pos hj, wt, wt, e]

end Published.Links.TableauIdempotent
