/-
Cup-i products modulo two, by the vertices left out and by the cut vertices.
-/
import Canon.AlgebraicTopology.CochainCupI
import Canon.Lemmas.Links2.Proofs.SingularCohomology.ModTwo
import Canon.Other.Proofs.LinkHomology.Spectrum.CupProduct

/-!
# Two formulas for Steenrod's cup-`i` products modulo two

The proofs about the Khovanov spectrum define the cup-`i` product of two singular cochains modulo
two by a sum over the sets of vertices left out of a simplex.  The official product,
`AlgebraicTopology.cochainCupI`, is a sum over the sets of cut vertices.  The sets of the first sum
are the complements of those of the second, and the summands agree.

## Main results

* `Published2.Links.SingularCohomology.cochainEquiv_cupProductModTwo`: the two products agree, for
  all degrees and all `i ≥ 0`.
* `Published2.Links.SingularCohomology.cupProductModTwo_of_neg`: for `i < 0`, where the official
  product is not defined, the product of the proofs is zero.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology Canon Canon.LinkHomology Finset

namespace Published2.Links.SingularCohomology

variable {X : Type} [TopologicalSpace X] {n p q : ℕ}

/-- The values on a face agree: the face that leaves out `A` is spanned by the complement. -/
theorem valueOnFace_eq (f : SingularSimplex X p → ZMod 2)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) (A : Finset (Fin (n + 1))) :
    valueOnFace f ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ) A =
      cochainOnFace (cochainEquiv X p f) Aᶜ σ := by
  unfold valueOnFace cochainOnFace
  split_ifs
  · rfl
  · rfl

/-- The elements of a set below `u` and those of its complement are `u` in number. -/
theorem card_lt_add_card_compl_lt (U : Finset (Fin (n + 1))) (u : Fin (n + 1)) :
    (U.filter (· < u)).card + (Uᶜ.filter (· < u)).card = u := by
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
    union_compl, show univ.filter (· < u) = Iio u by ext; simp, Fin.card_Iio]

/-- The parity that sorts the vertices left out is that of the cut vertices below. -/
theorem bodd_add_card_lt (U : Finset (Fin (n + 1))) (u : Fin (n + 1)) :
    ((u : ℕ) + (U.filter (· < u)).card).bodd = decide (Odd (Uᶜ.filter (· < u)).card) := by
  rw [← card_lt_add_card_compl_lt U u, Nat.bodd_add, Nat.bodd_add, Bool.xor_right_comm,
    Bool.xor_self, Bool.false_xor]
  generalize (Uᶜ.filter (· < u)).card = m
  have h := Nat.mod_two_of_bodd m
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Nat.odd_iff, h]
  cases m.bodd <;> simp

/-- The first factor leaves out the complement of the first set of the cut vertices. -/
theorem compl_part_false (U : Finset (Fin (n + 1))) :
    (CupI.part U false)ᶜ = cupIFront univ Uᶜ := by
  ext u
  simp only [CupI.part, cupIFront, mem_compl, mem_filter, mem_univ, true_and, bodd_add_card_lt]
  by_cases hu : u ∈ U <;> simp [hu]

/-- The second factor leaves out the complement of the second set of the cut vertices. -/
theorem compl_part_true (U : Finset (Fin (n + 1))) :
    (CupI.part U true)ᶜ = cupIBack univ Uᶜ := by
  ext u
  simp only [CupI.part, cupIBack, mem_compl, mem_filter, mem_univ, true_and, bodd_add_card_lt]
  by_cases hu : u ∈ U <;> simp [hu]

/-- **The cup-`i` products agree**, for all cochains modulo two, all degrees and all `i ≥ 0`. -/
theorem cochainEquiv_cupProductModTwo (i : ℕ) (f : SingularSimplex X p → ZMod 2)
    (g : SingularSimplex X q → ZMod 2) :
    cochainEquiv X n (cupProductModTwo i f g n) =
      cochainCupI i p q n (cochainEquiv X p f) (cochainEquiv X q g) := by
  funext σ
  have h1 : ∀ k : ℕ, (-1 : ZMod 2) ^ k = 1 := fun k => by
    rw [ZMod.neg_eq_self_mod_two, one_pow]
  show cupProductModTwo i f g n ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) σ) =
    ∑ J ∈ (univ : Finset (Fin (n + 1))).powersetCard (i + 1), (-1 : ZMod 2) ^ _ * _
  simp only [h1, one_mul]
  by_cases hi : i ≤ n
  · rw [cupProductModTwo_eq_cupOmitting (k := n - i) (by omega)]
    show ∑ U ∈ powersetCard (n - i) (univ : Finset (Fin (n + 1))), _ = _
    refine sum_nbij' compl compl (fun U hU => ?_) (fun J hJ => ?_) (fun U _ => compl_compl U)
      (fun J _ => compl_compl J) (fun U _ => ?_)
    · rw [mem_powersetCard_univ] at hU ⊢
      rw [card_compl, Fintype.card_fin, hU]
      omega
    · rw [mem_powersetCard_univ] at hJ ⊢
      rw [card_compl, Fintype.card_fin, hJ]
      omega
    · rw [valueOnFace_eq, valueOnFace_eq, compl_part_false, compl_part_true]
  · rw [cupProductModTwo, if_neg (by omega), Finset.powersetCard_eq_empty.2, sum_empty]
    · rfl
    · rw [card_univ, Fintype.card_fin]; omega

/-- For negative `i` the product is zero. -/
theorem cupProductModTwo_of_neg {i : ℤ} (hi : i < 0) (f : SingularSimplex X p → ZMod 2)
    (g : SingularSimplex X q → ZMod 2) : cupProductModTwo i f g n = 0 := by
  funext σ
  rw [cupProductModTwo, if_pos (by omega), cupOmitting, CupI.pairSum, Pi.zero_apply]
  refine sum_eq_zero fun U hU => ?_
  obtain rfl : U = univ := by
    have h := (mem_powersetCard_univ.1 hU).symm.trans_le (card_le_univ U)
    rw [Fintype.card_fin] at h
    rw [← card_eq_iff_eq_univ, mem_powersetCard_univ.1 hU, Fintype.card_fin]
    omega
  have h : (CupI.part (univ : Finset (Fin (n + 1))) true)ᶜ = ∅ := by
    rw [compl_part_true]; ext; simp [cupIBack]
  rw [show valueOnFace g σ (CupI.part univ true) = 0 from dif_neg (by rw [h]; simp), mul_zero]

end Published2.Links.SingularCohomology
