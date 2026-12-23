import Canon.Braid.Plat
import Canon.JonesRep.PathModel
import Canon.LinkPoly.Jones
import Canon.Lemmas.JonesApproximation.Values
import Canon.Lemmas.JonesRep.PathModel
import Canon.Lemmas.JonesRep.Rep
import Canon.Lemmas.LinkPoly.JonesExactValues
import Canon.Lemmas.LinkPoly.NormalisedBracket

/-!
# The Jones polynomial of a plat closure as a sum over states of the path model

The Jones polynomial of the plat closure of a braid word, at the root of unity of the path
model of Aharonov, Jones and Landau, is a sum over the states of the diagram. A state smooths
every crossing; at a letter of the word the smoothing is either the identity on the two strands
or the cup over the cap, which is a generator of the Temperley–Lieb algebra. A state therefore
has a word in these generators, `JonesApproximation.stateWord`, and the matrices of the path
model expand over the states in the same way.

## Main definitions

* `JonesApproximation.zigzag k n hk`: the walk `1, 2, 1, 2, …, 1` of `2n` steps.
* `JonesApproximation.stateWord w s`: the word in the Temperley–Lieb generators of a state `s`
  of a word `w`.
* `JonesApproximation.tlWordMatrix`: the product of the matrices of the generators along a word.
* `JonesApproximation.platWordMatrix`: the product along a braid word of the matrices
  `A + A⁻¹ E_i` for a generator and `A E_i + A⁻¹` for an inverse of a generator.

## Main results

* `JonesApproximation.platWordMatrix_eq_sum`: the expansion of `platWordMatrix` over the states.
* `JonesApproximation.platWordMatrix_eq_map_star`: `platWordMatrix` is the entrywise conjugate of
  the unitary matrix of the braid of the word in the path model.
* `JonesApproximation.eval₂_jones_eq_zpow_mul_normBracket`: the Jones polynomial of a diagram at
  `A⁻²` is `(-A³) ^ (-w)` times its bracket.
* `JonesApproximation.eval₂_jones_platClosure_of_circles`: if the circles of every state are
  counted by the entry of the matrix of its word at the zigzag walk, then the Jones polynomial
  of the plat closure is `(-A³) ^ (-w) d ^ (n - 1)` times the entry of `platWordMatrix` at the
  zigzag walk.
-/

namespace JonesApproximation

open JonesRep Diagram LinkPoly LaurentPolynomial

/-- The vertex of the zigzag walk after `j` steps: `1` after an even number of steps and `2`
after an odd number. -/
def zigzagVertex (j : ℕ) : ℕ :=
  if j % 2 = 0 then 1 else 2

/-- The zigzag walk `1, 2, 1, 2, …, 1` of `2n` steps on the line graph with vertices
`1, …, k - 1`, for `k ≥ 3`: the walk of the path model that the caps and the cups of a plat
closure select. -/
def zigzag (k n : ℕ) (hk : 3 ≤ k) : Path k (2 * n) 1 :=
  ⟨fun j => ⟨zigzagVertex j, by unfold zigzagVertex; split_ifs <;> omega⟩, by
    refine ⟨rfl, ?_, ?_, ?_⟩
    · change zigzagVertex (2 * n) = 1
      unfold zigzagVertex
      rw [if_pos (by omega)]
    · intro j
      change zigzagVertex j ≠ 0
      unfold zigzagVertex
      split_ifs <;> omega
    · intro j
      change zigzagVertex j + 1 = zigzagVertex (j + 1) ∨ zigzagVertex (j + 1) + 1 = zigzagVertex j
      unfold zigzagVertex
      split_ifs <;> omega⟩

/-- The vertices of the zigzag walk. -/
theorem zigzag_vertex (k n : ℕ) (hk : 3 ≤ k) {j : ℕ} (hj : j < 2 * n + 1) :
    (zigzag k n hk).vertex j = zigzagVertex j :=
  (zigzag k n hk).vertex_eq hj

/-- The word in the Temperley–Lieb generators of a state of a braid word. The state `s` gives
one bit to every letter of the word `w`. A letter whose bit agrees with its flag is smoothed to
the cup over the cap at its two strands, the generator of its index; a letter whose bit differs
from its flag is smoothed to two vertical strands. The word lists the generators of the letters
of the first kind, in the order of `w`. -/
def stateWord {m : ℕ} (w : List (Fin m × Bool)) (s : Fin w.length → Bool) : List (Fin m) :=
  ((List.finRange w.length).filter fun l => s l = (w.get l).2).map fun l => (w.get l).1

/-- The product of the matrices of the Temperley–Lieb generators of the path model along a word
in the generators, on the walks of `n` steps from `1` to `ℓ`. -/
noncomputable def tlWordMatrix (k n ℓ : ℕ) (T : List (Fin (n - 1))) :
    Matrix (Path k n ℓ) (Path k n ℓ) ℝ :=
  (T.map (tl k n ℓ)).prod

/-- The product along a braid word of the matrices of the path model that the Kauffman bracket
gives to the crossings of its plat closure: the letter `(i, true)` has the matrix
`A + A⁻¹ E_i`, the conjugate transpose of the braid matrix, and the letter `(i, false)` has the
braid matrix `A E_i + A⁻¹`. -/
noncomputable def platWordMatrix (k n ℓ : ℕ) (w : List (Fin (n - 1) × Bool)) :
    Matrix (Path k n ℓ) (Path k n ℓ) ℂ :=
  (w.map fun x => if x.2 then star (braidMatrix k n ℓ x.1) else braidMatrix k n ℓ x.1).prod

/-- The word of the state of the empty word is empty. -/
theorem stateWord_nil {m : ℕ} (s : Fin ([] : List (Fin m × Bool)).length → Bool) :
    stateWord [] s = [] :=
  rfl

/-- The word of a state of a word with a first letter `x`: the generator of `x` if the first
bit of the state agrees with the flag of `x`, followed by the word of the rest of the state on
the rest of the word. -/
theorem stateWord_cons {m : ℕ} (x : Fin m × Bool) (w : List (Fin m × Bool))
    (s : Fin (w.length + 1) → Bool) :
    stateWord (x :: w) s =
      (if s 0 = x.2 then [x.1] else []) ++ stateWord w fun l => s l.succ := by
  unfold stateWord
  have h : List.finRange (x :: w).length = 0 :: (List.finRange w.length).map Fin.succ :=
    List.finRange_succ
  rw [h, List.filter_cons]
  by_cases hb : s 0 = x.2
  · simp [hb, List.filter_map, Function.comp_def]
  · simp [hb, List.filter_map, Function.comp_def]

/-- The word of the state with first bit `b` and remaining bits `g`, on a word with first
letter `x`. -/
theorem stateWord_cons_cons {m : ℕ} (x : Fin m × Bool) (w : List (Fin m × Bool)) (b : Bool)
    (g : Fin w.length → Bool) :
    stateWord (x :: w) (Fin.cons b g : Fin (w.length + 1) → Bool) =
      (if b = x.2 then [x.1] else []) ++ stateWord w g :=
  stateWord_cons x w _

/-- The matrix of a word with a first generator is the matrix of the generator times the matrix
of the rest. -/
theorem tlWordMatrix_cons (k n ℓ : ℕ) (i : Fin (n - 1)) (T : List (Fin (n - 1))) :
    tlWordMatrix k n ℓ (i :: T) = tl k n ℓ i * tlWordMatrix k n ℓ T := by
  unfold tlWordMatrix
  rw [List.map_cons, List.prod_cons]

/-- The number of indices at which a sequence with a first term `b` takes the value `c` is the
number for the rest of the sequence, plus one if `b = c`. -/
theorem card_filter_cons_eq {m : ℕ} (b c : Bool) (g : Fin m → Bool) :
    (Finset.univ.filter fun l : Fin (m + 1) => (Fin.cons b g : Fin (m + 1) → Bool) l = c).card =
      (if b = c then 1 else 0) + (Finset.univ.filter fun l : Fin m => g l = c).card := by
  rw [Fin.card_filter_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  split_ifs <;> omega

/-- **Expansion over the states.** The matrix of a braid word for the plat closure is the sum
over the states `s` of the word of `A ^ a * A⁻¹ ^ b` times the matrix of the word of `s` in
the Temperley–Lieb generators, where `a` is the number of letters with bit `false` and `b` the
number of letters with bit `true`. -/
theorem platWordMatrix_eq_sum (k n ℓ : ℕ) (w : List (Fin (n - 1) × Bool)) :
    platWordMatrix k n ℓ w =
      ∑ s : Fin w.length → Bool,
        (kauffmanA k ^ (Finset.univ.filter fun l => s l = false).card *
          (kauffmanA k)⁻¹ ^ (Finset.univ.filter fun l => s l = true).card) •
          (tlWordMatrix k n ℓ (stateWord w s)).map Complex.ofReal := by
  induction w with
  | nil =>
    change (1 : Matrix (Path k n ℓ) (Path k n ℓ) ℂ) = ∑ s : Fin 0 → Bool, _
    rw [Fintype.sum_unique]
    simp [tlWordMatrix, stateWord]
  | cons x w ih =>
    have hX : platWordMatrix k n ℓ (x :: w) =
        (if x.2 then star (braidMatrix k n ℓ x.1) else braidMatrix k n ℓ x.1) *
          platWordMatrix k n ℓ w := by
      unfold platWordMatrix
      rw [List.map_cons, List.prod_cons]
    rw [hX, ih]
    have hsum : ∀ F : (Fin (w.length + 1) → Bool) → Matrix (Path k n ℓ) (Path k n ℓ) ℂ,
        ∑ s : Fin (w.length + 1) → Bool, F s =
          ∑ g : Fin w.length → Bool, (F (Fin.cons false g) + F (Fin.cons true g)) := by
      intro F
      rw [← (Fin.consEquiv fun _ : Fin (w.length + 1) => Bool).sum_comp F,
        Fintype.sum_prod_type, Fintype.sum_bool, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [add_comm]
      rfl
    have hgoal : (∑ s : Fin (x :: w).length → Bool,
        (kauffmanA k ^ (Finset.univ.filter fun l => s l = false).card *
          (kauffmanA k)⁻¹ ^ (Finset.univ.filter fun l => s l = true).card) •
          (tlWordMatrix k n ℓ (stateWord (x :: w) s)).map Complex.ofReal) =
        ∑ g : Fin w.length → Bool,
          ((kauffmanA k ^ (Finset.univ.filter fun l : Fin (w.length + 1) =>
              (Fin.cons false g : Fin (w.length + 1) → Bool) l = false).card *
            (kauffmanA k)⁻¹ ^ (Finset.univ.filter fun l : Fin (w.length + 1) =>
              (Fin.cons false g : Fin (w.length + 1) → Bool) l = true).card) •
            (tlWordMatrix k n ℓ (stateWord (x :: w) (Fin.cons false g))).map Complex.ofReal +
          (kauffmanA k ^ (Finset.univ.filter fun l : Fin (w.length + 1) =>
              (Fin.cons true g : Fin (w.length + 1) → Bool) l = false).card *
            (kauffmanA k)⁻¹ ^ (Finset.univ.filter fun l : Fin (w.length + 1) =>
              (Fin.cons true g : Fin (w.length + 1) → Bool) l = true).card) •
            (tlWordMatrix k n ℓ (stateWord (x :: w) (Fin.cons true g))).map Complex.ofReal) :=
      hsum _
    rw [hgoal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [card_filter_cons_eq, card_filter_cons_eq, card_filter_cons_eq, card_filter_cons_eq,
      stateWord_cons_cons, stateWord_cons_cons]
    rcases x with ⟨i, f⟩
    cases f
    · simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, List.singleton_append,
        List.nil_append, tlWordMatrix_cons, map_ofReal_mul, pow_add, pow_one, pow_zero]
      unfold braidMatrix
      simp only [add_mul, smul_mul_assoc, one_mul, mul_smul_comm]
      module
    · simp only [Bool.false_eq_true, Bool.true_eq_false, if_false, if_true, List.singleton_append,
        List.nil_append, tlWordMatrix_cons, map_ofReal_mul, pow_add, pow_one, pow_zero]
      rw [star_braidMatrix]
      simp only [add_mul, smul_mul_assoc, one_mul, mul_smul_comm]
      module

/-- The braid matrices of the path model are symmetric. -/
theorem transpose_braidMatrix (k n ℓ : ℕ) (i : Fin (n - 1)) :
    (braidMatrix k n ℓ i).transpose = braidMatrix k n ℓ i := by
  unfold braidMatrix
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one,
    ← Matrix.transpose_map, tl_transpose]

/-- The entrywise conjugate of a braid matrix is its conjugate transpose. -/
theorem braidMatrix_map_star (k n ℓ : ℕ) (i : Fin (n - 1)) :
    (braidMatrix k n ℓ i).map star = star (braidMatrix k n ℓ i) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose, transpose_braidMatrix]

/-- The entrywise conjugate of the conjugate transpose of a braid matrix is the braid matrix. -/
theorem star_braidMatrix_map_star (k n ℓ : ℕ) (i : Fin (n - 1)) :
    (star (braidMatrix k n ℓ i)).map star = braidMatrix k n ℓ i := by
  rw [← braidMatrix_map_star, Matrix.map_map]
  ext p q
  simp

/-- **The matrix of a word for the plat closure and the path model.** The matrix
`platWordMatrix k n ℓ w` is the entrywise complex conjugate of the unitary matrix by which the
braid of the word `w` acts on the walks from `1` to `ℓ` in the path model. -/
theorem platWordMatrix_eq_map_star (k n ℓ : ℕ) (w : List (Fin (n - 1) × Bool)) :
    platWordMatrix k n ℓ w =
      (sectorHom k n ℓ (Braid.BraidGroup.mk n (FreeGroup.mk w)) :
        Matrix (Path k n ℓ) (Path k n ℓ) ℂ).map star := by
  induction w with
  | nil =>
    have h : (FreeGroup.mk ([] : List (Fin (n - 1) × Bool))) = 1 := rfl
    rw [h, map_one, map_one]
    change (1 : Matrix (Path k n ℓ) (Path k n ℓ) ℂ) =
      (1 : Matrix (Path k n ℓ) (Path k n ℓ) ℂ).map star
    rw [Matrix.map_one star (star_zero ℂ) (star_one ℂ)]
  | cons x w ih =>
    have hX : platWordMatrix k n ℓ (x :: w) =
        (if x.2 then star (braidMatrix k n ℓ x.1) else braidMatrix k n ℓ x.1) *
          platWordMatrix k n ℓ w := by
      unfold platWordMatrix
      rw [List.map_cons, List.prod_cons]
    have hmk : Braid.BraidGroup.mk n (FreeGroup.mk (x :: w)) =
        Braid.BraidGroup.mk n (FreeGroup.mk [x]) * Braid.BraidGroup.mk n (FreeGroup.mk w) := by
      rw [← map_mul, FreeGroup.mul_mk]
      rfl
    have hmul : ∀ M N : Matrix (Path k n ℓ) (Path k n ℓ) ℂ,
        (M * N).map star = M.map star * N.map star :=
      fun M N => Matrix.map_mul (f := starRingEnd ℂ)
    rw [hX, hmk, map_mul, Matrix.UnitaryGroup.mul_val, hmul, ← ih]
    congr 1
    rcases x with ⟨i, f⟩
    cases f
    · have h1 : Braid.BraidGroup.mk n (FreeGroup.mk [(i, false)]) = (Braid.BraidGroup.σ i)⁻¹ := by
        have h : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
        rw [h, map_inv]
        rfl
      rw [h1, map_inv, Matrix.UnitaryGroup.inv_val, sectorHom_σ, star_braidMatrix_map_star]
      rfl
    · have h1 : Braid.BraidGroup.mk n (FreeGroup.mk [(i, true)]) = Braid.BraidGroup.σ i := rfl
      rw [h1, sectorHom_σ, braidMatrix_map_star]
      rfl

/-- **The Jones polynomial at `A⁻²` and the normalised Kauffman state sum.** For a unit `A` of
the complex numbers, the Jones polynomial of an oriented diagram with `A⁻²` substituted for its
variable `t ^ (1 / 2)` is `(-A³) ^ (-w)` times the normalised Kauffman state sum at `A`, the sum
over the states of `A ^ a * A⁻¹ ^ b * (-A² - A⁻²) ^ (c - 1)`; here `w` is the writhe. -/
theorem eval₂_jones_eq_zpow_mul_normBracket (A : ℂˣ) (D : PD) (o : D.Orientation) :
    eval₂ (Int.castRingHom ℂ) (A⁻¹ ^ 2) (jones D o) =
      (((-A ^ 3) ^ (-D.writhe o) : ℂˣ) : ℂ) * normBracket A D := by
  rw [eval₂_jones_eq_jonesAt, jonesAt_eq_zpow_mul_normBracket]

/-- The plat closure of a word on `2n` strands with `n ≥ 1` has a crossing or a component
without crossings. -/
theorem platClosure_numCrossings_pos_or_loops_pos {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (2 * n - 1) × Bool)) :
    0 < (Braid.platClosure n w).numCrossings ∨ 0 < (Braid.platClosure n w).loops := by
  rcases w with _ | ⟨x, w⟩
  · right
    change 0 < ((List.range n).filter fun k =>
      ([] : List (Fin (2 * n - 1) × Bool)).all fun x =>
        x.1.val + 1 != 2 * k && x.1.val != 2 * k && x.1.val != 2 * k + 1).length
    simp only [List.all_nil, List.filter_true, List.length_range]
    exact hn
  · left
    exact Nat.succ_pos _

/-- **The Jones polynomial of a plat closure from the circles of its states.** Let `k ≥ 3`,
`A = kauffmanA k` and `d = 2 cos(π/k)`, and let `w` be a braid word on `2n` strands, `n ≥ 1`.
Suppose that for every state `s` of the plat closure of `w`, `d` to the number of circles of `s`
is `d ^ n` times the entry at the zigzag walk of the matrix of the word of `s` in the
Temperley–Lieb generators. Then the Jones polynomial of the plat closure with any orientation,
with `A⁻²` substituted for `t ^ (1 / 2)`, is `(-A³) ^ (-w) * d ^ (n - 1)` times the entry at the
zigzag walk of `platWordMatrix k (2 * n) 1 w`, where `w` in the exponent is the writhe. -/
theorem eval₂_jones_platClosure_of_circles (k n : ℕ) (hk : 3 ≤ k) (hn : 1 ≤ n)
    (w : List (Fin (2 * n - 1) × Bool)) (o : (Braid.platClosure n w).Orientation)
    (hC : ∀ s : Fin w.length → Bool,
      (2 * Real.cos (Real.pi / k)) ^ (Braid.platClosure n w).numCircles s =
        (2 * Real.cos (Real.pi / k)) ^ n *
          tlWordMatrix k (2 * n) 1 (stateWord w s) (zigzag k n hk) (zigzag k n hk)) :
    eval₂ (Int.castRingHom ℂ) ((Units.mk0 (kauffmanA k) (kauffmanA_ne_zero k))⁻¹ ^ 2)
        (jones (Braid.platClosure n w) o) =
      (((-(Units.mk0 (kauffmanA k) (kauffmanA_ne_zero k)) ^ 3) ^
          (-(Braid.platClosure n w).writhe o) : ℂˣ) : ℂ) *
        ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^ (n - 1) *
        platWordMatrix k (2 * n) 1 w (zigzag k n hk) (zigzag k n hk) := by
  rw [eval₂_jones_eq_zpow_mul_normBracket, mul_assoc]
  congr 1
  have hd : 0 < 2 * Real.cos (Real.pi / k) := two_mul_cos_pos hk
  have hδ : -(((Units.mk0 (kauffmanA k) (kauffmanA_ne_zero k) : ℂˣ) : ℂ)) ^ 2 -
      ((((Units.mk0 (kauffmanA k) (kauffmanA_ne_zero k))⁻¹ : ℂˣ) : ℂ)) ^ 2 =
      ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) := by
    rw [Units.val_inv_eq_inv_val, Units.val_mk0]
    linear_combination -kauffmanA_sq_add_inv_sq k
  have hkey : ∀ s : Fin w.length → Bool,
      (2 * Real.cos (Real.pi / k)) ^ ((Braid.platClosure n w).numCircles s - 1) =
        (2 * Real.cos (Real.pi / k)) ^ (n - 1) *
          tlWordMatrix k (2 * n) 1 (stateWord w s) (zigzag k n hk) (zigzag k n hk) := by
    intro s
    have hc : 1 ≤ (Braid.platClosure n w).numCircles s :=
      one_le_numCircles _ (platClosure_numCrossings_pos_or_loops_pos hn w) s
    have e1 : (2 * Real.cos (Real.pi / k)) ^ (Braid.platClosure n w).numCircles s =
        (2 * Real.cos (Real.pi / k)) ^ ((Braid.platClosure n w).numCircles s - 1) *
          (2 * Real.cos (Real.pi / k)) := by
      rw [← pow_succ, Nat.sub_add_cancel hc]
    have e2 : (2 * Real.cos (Real.pi / k)) ^ n =
        (2 * Real.cos (Real.pi / k)) ^ (n - 1) * (2 * Real.cos (Real.pi / k)) := by
      rw [← pow_succ, Nat.sub_add_cancel hn]
    have h1 := hC s
    rw [e1, e2] at h1
    refine mul_right_cancel₀ hd.ne' (h1.trans ?_)
    ring
  have hsum : normBracket (Units.mk0 (kauffmanA k) (kauffmanA_ne_zero k))
      (Braid.platClosure n w) =
      ∑ s : Fin w.length → Bool,
        kauffmanA k ^ (Finset.univ.filter fun l => s l = false).card *
          (kauffmanA k)⁻¹ ^ (Finset.univ.filter fun l => s l = true).card *
          ((2 * Real.cos (Real.pi / k) : ℝ) : ℂ) ^
            ((Braid.platClosure n w).numCircles s - 1) := by
    unfold normBracket
    rw [hδ, Units.val_inv_eq_inv_val, Units.val_mk0]
    rfl
  rw [hsum, platWordMatrix_eq_sum, Matrix.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, ← Complex.ofReal_pow, hkey s]
  push_cast
  ring

end JonesApproximation
