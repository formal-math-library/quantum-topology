import Canon.Lemmas.LMO.IotaFormula
import Canon.Lemmas.Jacobi.Kirchhoff
import Canon.Lemmas.ChordDiagram.Product

/-!
# The formula for `ι_1` on the words with two chords on one circle

A circle with four feet is replaced by `T_4`, one third of the tree `T_τ` of the identity minus
one sixth of the tree of the transposition, and the four legs are glued in pairs. Each of the
trees closes up to the theta graph, to its opposite, or to a graph with a loop, which vanishes.
So the formula sends the word of two crossing chords to `-1/3` times the theta graph, and both
words of two chords side by side to `1/6` times the theta graph. These are values of the formula
on words, before the four-term relations: the file does not use the map `ι_n` itself.
-/

noncomputable section

namespace LMO

open Jacobi ChordDiagram

open tree forest

variable (R : Type*) [CommRing R]

/-- The closure of a tree with two trivalent vertices along a matching of its four legs. -/
theorem contract_comb (δ : R) (τ : Equiv.Perm (Fin 2)) (m : Fin 4 → Fin 4)
    (hm : ∀ l, m (m l) = l) (hne : ∀ l, m l ≠ l) :
    Space.relabelLegs R (noLegs m hne) (Space.contract R δ m hm ((comb τ).cls R)) =
      δ ^ (comb τ).glueLoops m •
        (((comb τ).glue m (Diagram.glueValid_of_involutive _ hm)).relabelLegs
          (noLegs m hne)).cls R := by
  rw [Space.contract_cls, map_smul, Space.relabelLegs_cls]

variable [Algebra ℚ R]

/-- Over a ring that contains the rational numbers the class of a graph with a loop vanishes. -/
theorem cls_eq_zero_of_loop {V L : Type*} [Fintype V] [DecidableEq V] [DecidableEq L]
    (D : Diagram V L) {v : V} {i j : Fin 3} (h : D.pair (Sum.inl (v, i)) = Sum.inl (v, j)) :
    D.cls R = 0 := by
  have h2 := Diagram.two_smul_cls_eq_zero_of_loop (R := R) D h
  have h3 : algebraMap ℚ R (1 / 2) • ((2 : R) • D.cls R) = D.cls R := by
    rw [smul_smul, ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    norm_num
  rw [← h3, h2, smul_zero]

/-- The element `T` on the legs `0, …, k + 1` is `T_{k+2}`. -/
theorem treeOn_fin (k : ℕ) : treeOn R (Fin (k + 2)) = tree R k := by
  rw [treeOn_eq R (Fin (k + 2)) k (Fintype.card_fin _)]
  have he : Fintype.orderIsoFinOfCardEq (Fin (k + 2)) (Fintype.card_fin _) = OrderIso.refl _ :=
    Subsingleton.elim _ _
  rw [he]
  exact relabelLegs_refl R _

/-- The closure of `T_4` along a matching of its four legs, in terms of the closures of the two
trees. -/
theorem contract_tree_two (δ : R) (m₀ : Fin 4 → Fin 4) (hm₀ : ∀ l, m₀ (m₀ l) = l)
    (hne : ∀ l, m₀ l ≠ l) (m : Fin 4 → Fin 4) (hm : ∀ l, m (m l) = l)
    (e : {l // m l = l} ≃ Empty) (x : Space R (Fin 4)) (hmm : m = m₀) (hx : x = tree R 2) :
    Space.relabelLegs R e (Space.contract R δ m hm x) =
      algebraMap ℚ R (1 / 3) • Space.relabelLegs R (noLegs m₀ hne)
          (Space.contract R δ m₀ hm₀ ((comb (1 : Equiv.Perm (Fin 2))).cls R)) -
        algebraMap ℚ R (1 / 6) • Space.relabelLegs R (noLegs m₀ hne)
          (Space.contract R δ m₀ hm₀ ((comb (Equiv.swap (0 : Fin 2) 1)).cls R)) := by
  subst hmm hx
  have he : e = noLegs m hne := Subsingleton.elim _ _
  subst he
  rw [tree_two, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul]

omit [Algebra ℚ R] in
/-- For two crossing chords the tree of the identity closes up to minus the theta graph. -/
theorem contract_comb_one_cross (δ : R) :
    Space.relabelLegs R (noLegs ![2, 3, 0, 1] (by decide))
        (Space.contract R δ ![2, 3, 0, 1] (by decide)
          ((comb (1 : Equiv.Perm (Fin 2))).cls R)) = -Diagram.theta.cls R := by
  rw [contract_comb,
    show (comb (1 : Equiv.Perm (Fin 2))).glueLoops ![2, 3, 0, 1] = 0 by decide, pow_zero,
    one_smul,
    show ((comb (1 : Equiv.Perm (Fin 2))).glue ![2, 3, 0, 1]
        (Diagram.glueValid_of_involutive _ (by decide))).relabelLegs
          (noLegs ![2, 3, 0, 1] (by decide)) =
      Diagram.theta.conj (Diagram.slotPerm Empty 1 (Equiv.swap 0 1)) from
      Diagram.ext (by decide),
    Diagram.cls_conj_slotPerm, Equiv.Perm.sign_swap (by decide)]
  simp

/-- For two crossing chords the tree of the transposition closes up to a graph with a loop. -/
theorem contract_comb_swap_cross (δ : R) :
    Space.relabelLegs R (noLegs ![2, 3, 0, 1] (by decide))
        (Space.contract R δ ![2, 3, 0, 1] (by decide)
          ((comb (Equiv.swap (0 : Fin 2) 1)).cls R)) = 0 := by
  rw [contract_comb,
    cls_eq_zero_of_loop R _ (v := 0) (i := 0) (j := 1) (by decide), smul_zero]

/-- For two chords side by side, read `0 0 2 2`, the tree of the identity closes up to a graph
with a loop. -/
theorem contract_comb_one_side (δ : R) :
    Space.relabelLegs R (noLegs ![1, 0, 3, 2] (by decide))
        (Space.contract R δ ![1, 0, 3, 2] (by decide)
          ((comb (1 : Equiv.Perm (Fin 2))).cls R)) = 0 := by
  rw [contract_comb,
    cls_eq_zero_of_loop R _ (v := 0) (i := 0) (j := 1) (by decide), smul_zero]

omit [Algebra ℚ R] in
/-- For two chords side by side, read `0 0 2 2`, the tree of the transposition closes up to
minus the theta graph. -/
theorem contract_comb_swap_side (δ : R) :
    Space.relabelLegs R (noLegs ![1, 0, 3, 2] (by decide))
        (Space.contract R δ ![1, 0, 3, 2] (by decide)
          ((comb (Equiv.swap (0 : Fin 2) 1)).cls R)) = -Diagram.theta.cls R := by
  rw [contract_comb,
    show (comb (Equiv.swap (0 : Fin 2) 1)).glueLoops ![1, 0, 3, 2] = 0 by decide, pow_zero,
    one_smul,
    show ((comb (Equiv.swap (0 : Fin 2) 1)).glue ![1, 0, 3, 2]
        (Diagram.glueValid_of_involutive _ (by decide))).relabelLegs
          (noLegs ![1, 0, 3, 2] (by decide)) =
      Diagram.theta.conj (Diagram.slotPerm Empty 1 (Equiv.swap 0 1)) from
      Diagram.ext (by decide),
    Diagram.cls_conj_slotPerm, Equiv.Perm.sign_swap (by decide)]
  simp

omit [Algebra ℚ R] in
/-- For two chords side by side, read `0 1 1 0`, the tree of the identity closes up to the theta
graph. -/
theorem contract_comb_one_nest (δ : R) :
    Space.relabelLegs R (noLegs ![3, 2, 1, 0] (by decide))
        (Space.contract R δ ![3, 2, 1, 0] (by decide)
          ((comb (1 : Equiv.Perm (Fin 2))).cls R)) = Diagram.theta.cls R := by
  rw [contract_comb,
    show (comb (1 : Equiv.Perm (Fin 2))).glueLoops ![3, 2, 1, 0] = 0 by decide, pow_zero,
    one_smul,
    show ((comb (1 : Equiv.Perm (Fin 2))).glue ![3, 2, 1, 0]
        (Diagram.glueValid_of_involutive _ (by decide))).relabelLegs
          (noLegs ![3, 2, 1, 0] (by decide)) =
      Diagram.theta.conj (Diagram.slotPerm Empty 1 (finRotate 3 * finRotate 3)) from
      Diagram.ext (by decide),
    Diagram.cls_conj_slotPerm_of_sign _ _ (by decide)]

omit [Algebra ℚ R] in
/-- For two chords side by side, read `0 1 1 0`, the tree of the transposition closes up to the
theta graph. -/
theorem contract_comb_swap_nest (δ : R) :
    Space.relabelLegs R (noLegs ![3, 2, 1, 0] (by decide))
        (Space.contract R δ ![3, 2, 1, 0] (by decide)
          ((comb (Equiv.swap (0 : Fin 2) 1)).cls R)) = Diagram.theta.cls R := by
  rw [contract_comb,
    show (comb (Equiv.swap (0 : Fin 2) 1)).glueLoops ![3, 2, 1, 0] = 0 by decide, pow_zero,
    one_smul,
    show ((comb (Equiv.swap (0 : Fin 2) 1)).glue ![3, 2, 1, 0]
        (Diagram.glueValid_of_involutive _ (by decide))).relabelLegs
          (noLegs ![3, 2, 1, 0] (by decide)) =
      Diagram.theta.conj (Diagram.slotPerm Empty 1 (finRotate 3 * finRotate 3)) from
      Diagram.ext (by decide),
    Diagram.cls_conj_slotPerm_of_sign _ _ (by decide)]

/-- For one circle with four feet and `n = 1` the element glued to the feet is `T_4`. -/
theorem iota.forestCircles_one_four : iota.forestCircles R 1 [4] = tree R 2 := by
  rw [iota.forestCircles_single, forest_one, treeOn_fin]

/-- For `n = 1` the formula sends the word `0 1 0 1` of two crossing chords to `-1/3` times the
theta graph. -/
theorem iota.code_cross (δ : R) :
    iota.code R δ 1 ![[0, 1, 0, 1]] = algebraMap ℚ R (-1 / 3) • Diagram.theta.cls R := by
  rw [iota.code_eq R δ 1 _ [[0, 1, 0, 1]] rfl, dif_pos (by decide)]
  refine (contract_tree_two R _ ![2, 3, 0, 1] (by decide) (by decide) _ _ _ _
    (funext (show ∀ x : Fin 4, (partner (letters [[0, 1, 0, 1]]) x : Fin 4) =
      (![2, 3, 0, 1] : Fin 4 → Fin 4) x by decide)) (iota.forestCircles_one_four R)).trans ?_
  rw [contract_comb_one_cross, contract_comb_swap_cross, smul_zero, sub_zero, smul_neg,
    ← neg_smul, ← map_neg]
  norm_num

/-- For `n = 1` the formula sends the word `0 0 2 2` of two chords side by side to `1/6` times
the theta graph. -/
theorem iota.code_side (δ : R) :
    iota.code R δ 1 ![[0, 0, 2, 2]] = algebraMap ℚ R (1 / 6) • Diagram.theta.cls R := by
  rw [iota.code_eq R δ 1 _ [[0, 0, 2, 2]] rfl, dif_pos (by decide)]
  refine (contract_tree_two R _ ![1, 0, 3, 2] (by decide) (by decide) _ _ _ _
    (funext (show ∀ x : Fin 4, (partner (letters [[0, 0, 2, 2]]) x : Fin 4) =
      (![1, 0, 3, 2] : Fin 4 → Fin 4) x by decide)) (iota.forestCircles_one_four R)).trans ?_
  rw [contract_comb_one_side, contract_comb_swap_side, smul_zero, zero_sub, smul_neg, neg_neg]

/-- For `n = 1` the formula sends the word `0 1 1 0` of two chords side by side to `1/6` times
the theta graph. -/
theorem iota.code_nest (δ : R) :
    iota.code R δ 1 ![[0, 1, 1, 0]] = algebraMap ℚ R (1 / 6) • Diagram.theta.cls R := by
  rw [iota.code_eq R δ 1 _ [[0, 1, 1, 0]] rfl, dif_pos (by decide)]
  refine (contract_tree_two R _ ![3, 2, 1, 0] (by decide) (by decide) _ _ _ _
    (funext (show ∀ x : Fin 4, (partner (letters [[0, 1, 1, 0]]) x : Fin 4) =
      (![3, 2, 1, 0] : Fin 4 → Fin 4) x by decide)) (iota.forestCircles_one_four R)).trans ?_
  rw [contract_comb_one_nest, contract_comb_swap_nest, ← sub_smul, ← map_sub]
  norm_num

end LMO

end
