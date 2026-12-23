import Canon.Bridge.Proofs.LMO.Forest
import Canon.Lemmas.Jacobi.EpsilonWeight
import Canon.Lemmas.Jacobi.VogelLadder

/-!
# The forests `T_m^n` and the cyclic orders at their vertices

`LMO.forest` and `Canon.FiniteType.LMO.forest` are both the element `T_m^n` of Le, Murakami and
Ohtsuki, the sum over the divisions of `m` ordered points into `n` blocks of the unions of the trees
on the blocks. The trees of the two definitions have opposite cyclic orders at every trivalent
vertex. So reversing all cyclic orders, which is an automorphism of the space of graphs, takes one
element to the other. It multiplies a graph with `m` legs by `(-1) ^ m`: for even `m` the two
elements are equal, and for odd `m` they are opposite.

## Main results

* `Published.Links.LMOForest.reversal`: the automorphism that reverses all cyclic orders.
* `Published.Links.LMOForest.forest_eq`: it takes one forest to the other.
* `Published.Links.LMOForest.forest_eq_iff`: when the forests are equal.
* `Published.Links.LMOForest.forest_one_three_ne`: they differ for one tree with three legs.
-/

noncomputable section

open Jacobi Jacobi.Diagram

namespace Published.Links.LMOForest

section Reversal

variable {V L : Type}

/-- The graph with the opposite cyclic order at every trivalent vertex. -/
def reverse (D : Diagram V L) : Diagram V L :=
  D.conj (slotsPerm L fun _ => Equiv.swap 1 2)

variable [Fintype V] [Fintype L] [DecidableEq V] [DecidableEq L]

/-- The number of trivalent vertices of a graph has the parity of the number of its legs. -/
theorem even_card_iff (D : Diagram V L) : Even (Fintype.card V) ↔ Even (Fintype.card L) := by
  have h : 2 ∣ D.pair.support.card :=
    Equiv.Perm.two_dvd_card_support (Equiv.ext fun x => D.pair_pair x)
  rw [Finset.eq_univ_of_forall fun x => Equiv.Perm.mem_support.2 (D.pair_ne x), Finset.card_univ,
    show Fintype.card (HalfEdge V L) = Fintype.card V * 3 + Fintype.card L by simp [HalfEdge]] at h
  rw [Nat.even_iff, Nat.even_iff]
  omega

variable (R : Type*) [CommRing R]

/-- Reversal of the cyclic orders at all trivalent vertices, as an automorphism of the space of
graphs with legs `L`. -/
def reversal (L : Type) [Fintype L] [DecidableEq L] : Space R L ≃ₗ[R] Space R L :=
  LinearEquiv.smulOfUnit ((-1 : Rˣ) ^ Fintype.card L)

/-- The reversal is the multiplication by `(-1) ^ m` on graphs with `m` legs. -/
theorem reversal_apply (x : Space R L) : reversal R L x = (-1 : R) ^ Fintype.card L • x := by
  show ((-1 : Rˣ) ^ Fintype.card L) • x = _
  rw [Units.smul_def]
  simp

/-- The reversal takes every graph to the graph with the opposite cyclic orders. -/
theorem reversal_cls (D : Diagram V L) : reversal R L (D.cls R) = (reverse D).cls R := by
  have h : ∏ _v : V, Equiv.Perm.sign (Equiv.swap (1 : Fin 3) 2) = (-1) ^ Fintype.card L := by
    rw [Equiv.Perm.sign_swap (by decide), Finset.prod_const, Finset.card_univ,
      neg_one_pow_congr (even_card_iff D)]
  rw [reverse, cls_conj_slotsPerm, h, reversal_apply, ← Int.cast_smul_eq_zsmul R]
  simp

end Reversal

variable (R : Type) [CommRing R] [Algebra ℚ R]

/-- **The forests `Canon.FiniteType.LMO.forest` and `LMO.forest` agree up to the choice of cyclic
orders.** Reversing the cyclic orders at all trivalent vertices takes the element `T_m^n` of one
definition to that of the other. -/
theorem forest_eq (n m : ℕ) :
    Canon.FiniteType.LMO.forest R n m =
      Space.legged R (Fin m) (reversal R (Fin m) (LMO.forest R n (Fin m))) := by
  rw [LMO.forest_other, reversal_apply, Fintype.card_fin, map_smul]

/-- The two elements `T_m^n` are equal exactly when the number `m` of legs is even or `T_m^n` is
zero. -/
theorem forest_eq_iff (n m : ℕ) :
    Canon.FiniteType.LMO.forest R n m = Space.legged R (Fin m) (LMO.forest R n (Fin m)) ↔
      Even m ∨ LMO.forest R n (Fin m) = 0 := by
  rw [LMO.forest_other, ← map_smul, (Space.legged R (Fin m)).injective.eq_iff]
  rcases Nat.even_or_odd m with hm | hm
  · simp [hm]
  · have h : ¬Even m := Nat.not_even_iff_odd.2 hm
    simp only [hm.neg_one_pow, neg_smul, one_smul, h, false_or]
    refine ⟨fun e => ?_, fun e => by rw [e, neg_zero]⟩
    have h₂ : (2 : R) • LMO.forest R n (Fin m) = 0 := by
      rw [two_smul, ← eq_neg_iff_add_eq_zero, e]
    have h₃ : algebraMap ℚ R (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num
    rw [← one_smul R (LMO.forest R n (Fin m)), ← h₃, mul_smul, h₂, smul_zero]

/-- The two elements `T_3^1` are not equal: one is half a vertex with three legs, and the other is
half the same graph with the opposite cyclic order. -/
theorem forest_one_three_ne [Nontrivial R] :
    Canon.FiniteType.LMO.forest R 1 3 ≠ Space.legged R (Fin 3) (LMO.forest R 1 (Fin 3)) := by
  rw [Ne, forest_eq_iff, LMO.forest_one, LMO.treeOn_fin]
  rintro (h | h)
  · exact absurd h (by decide)
  · have hc : LMO.tree.comb (1 : Equiv.Perm (Fin 1)) = tripod := Diagram.ext (by decide)
    have hd : LMO.tree.descents (1 : Equiv.Perm (Fin 1)) = 0 := by decide
    rw [LMO.tree, Fintype.sum_unique, Subsingleton.elim default (1 : Equiv.Perm (Fin 1)), hc,
      hd] at h
    have h₂ := congrArg (algebraMap ℚ R 2 • ·) h
    have hq : (2 : ℚ) * ((-1) ^ 0 / (((1 : ℕ) + 1) * (Nat.choose 1 0 : ℕ))) = 1 := by norm_num
    simp only [smul_smul, ← map_mul, smul_zero, hq, map_one, one_smul] at h₂
    exact cls_tripod_ne_zero R h₂

end Published.Links.LMOForest
