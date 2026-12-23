/-
Milnor's numbers with two indices: the Heisenberg group, commutators and conjugate meridians.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Heisenberg
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.GroupTheory.LowerCentralGeneration
import Canon.Lemmas.Knot.MeridianConj
import Canon.Lemmas.Knot.MilnorFirstOrder
import Canon.Lemmas.Knot.TubeChange

/-!
# Milnor's numbers with two indices

The coefficients of degree at most two of the Magnus expansion of a word `w` of a free group are
the coordinates of the image of `w` in the integral Heisenberg group, the group of the triples
of integers with the multiplication `(a, b, c) (a', b', c') = (a + a', b + b', c + c' + a b')`:
the homomorphism that sends the letter `x_i` to `(1, 0, 0)`, the letter `x_j` to `(0, 1, 0)`
and the other letters to the unit sends `w` to the triple of the coefficients of `X_i`, of `X_j`
and of `X_i X_j`.  The Heisenberg group is nilpotent of class two, so this image only depends on
`w` modulo the third term of the lower central series: this is what makes Milnor's numbers with
two indices computable.

## Main results

* `HeisenbergInt.commutatorElement_eq`, `HeisenbergInt.conj_eq_self`,
  `HeisenbergInt.map_eq_one_of_mem_lowerCentralSeries`: commutators, central elements, and the
  vanishing of homomorphisms to the Heisenberg group on the third term of the lower central
  series.
* `FreeGroup.lift_heisenberg`: the image of a word in the Heisenberg group consists of its
  Magnus coefficients of degree at most two.
* `FreeGroup.wordCoeff_pair_magnus_eq_of_lift`: the coefficient of `X_i X_j` read from any
  homomorphism to the Heisenberg group that sends `x_i` to `(1, 0, *)` and `x_j` to `(0, 1, *)`.
* `FreeGroup.two_mul_wordCoeff_pair_magnus_self`: twice the coefficient of `X_i X_i` is
  `e (e - 1)`, where `e` is the coefficient of `X_i`.
* `FreeGroup.wordCoeff_pair_magnus_commutator`: the commutator of `x_i` and `x_j` has the
  coefficients `1` of `X_i X_j` and `-1` of `X_j X_i`.
* `FreeGroup.wordCoeff_pair_magnus_add_swap`: the coefficients of `X_i X_j` and of `X_j X_i`
  add up to the product of the coefficients of `X_i` and of `X_j`.
* `Knot.Link.exists_lift_inv_mul_mem_lowerCentralSeries`: meridians of the components generate
  the group of a link modulo each term of its lower central series.
-/

open scoped Manifold commutatorElement
open Metric unitInterval GradedCompletion FreeAlgebra FundamentalGroup

namespace HeisenbergInt

/-- Conjugation in the integral Heisenberg group does not change the first coordinate. -/
theorem conj_a (g h : HeisenbergInt) : (g * h * g⁻¹).a = h.a := by
  simp only [mul_a, inv_a]
  ring

/-- Conjugation in the integral Heisenberg group does not change the second coordinate. -/
theorem conj_b (g h : HeisenbergInt) : (g * h * g⁻¹).b = h.b := by
  simp only [mul_b, inv_b]
  ring

/-- The central coordinate of a conjugate: `(p, q, r) (a, b, c) (p, q, r)⁻¹` has the central
coordinate `c + p b - a q`. -/
theorem conj_c (g h : HeisenbergInt) : (g * h * g⁻¹).c = h.c + g.a * h.b - h.a * g.b := by
  simp only [mul_a, mul_c, inv_b, inv_c]
  ring

/-- An element of the integral Heisenberg group whose first two coordinates vanish is central:
it is equal to each of its conjugates. -/
theorem conj_eq_self {z : HeisenbergInt} (ha : z.a = 0) (hb : z.b = 0) (g : HeisenbergInt) :
    g * z * g⁻¹ = z := by
  ext
  · rw [conj_a]
  · rw [conj_b]
  · rw [conj_c, ha, hb]
    ring

/-- The commutator of `(a, b, c)` and `(a', b', c')` in the integral Heisenberg group is
`(0, 0, a b' - a' b)`. -/
theorem commutatorElement_eq (g h : HeisenbergInt) :
    ⁅g, h⁆ = ⟨0, 0, g.a * h.b - h.a * g.b⟩ := by
  rw [commutatorElement_def]
  ext <;> simp only [mul_a, mul_b, mul_c, inv_a, inv_b, inv_c] <;> ring

/-- The powers of an element of the integral Heisenberg group whose first two coordinates
vanish: `(0, 0, c) ^ n = (0, 0, n c)`. -/
theorem zpow_eq {z : HeisenbergInt} (ha : z.a = 0) (hb : z.b = 0) (n : ℤ) :
    z ^ n = ⟨0, 0, n * z.c⟩ := by
  induction n using Int.induction_on with
  | zero =>
    rw [zpow_zero]
    ext <;> simp [one_a, one_b, one_c]
  | succ n ih =>
    rw [zpow_add_one, ih]
    ext
    · show (0 : ℤ) + z.a = 0
      rw [ha, add_zero]
    · show (0 : ℤ) + z.b = 0
      rw [hb, add_zero]
    · show (n : ℤ) * z.c + z.c + 0 * z.b = ((n : ℤ) + 1) * z.c
      ring
  | pred n ih =>
    rw [zpow_sub_one, ih]
    ext
    · show (0 : ℤ) + -z.a = 0
      rw [ha, neg_zero, add_zero]
    · show (0 : ℤ) + -z.b = 0
      rw [hb, neg_zero, add_zero]
    · show -(n : ℤ) * z.c + (-z.c + z.a * z.b) + 0 * -z.b = (-(n : ℤ) - 1) * z.c
      rw [ha]
      ring

/-- The integral Heisenberg group is nilpotent of class two: a homomorphism to it is trivial on
the terms of the lower central series after the second one. -/
theorem map_eq_one_of_mem_lowerCentralSeries {G : Type*} [Group G] (Θ : G →* HeisenbergInt)
    {r : ℕ} (hr : 2 ≤ r) {g : G} (hg : g ∈ (⊤ : Subgroup G).lowerCentralSeries r) : Θ g = 1 := by
  -- the first two coordinates form a homomorphism to a commutative group
  let α : HeisenbergInt →* Multiplicative (ℤ × ℤ) :=
    { toFun := fun g => Multiplicative.ofAdd (g.a, g.b)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h1 : ∀ u ∈ (⊤ : Subgroup G).lowerCentralSeries 1, (Θ u).a = 0 ∧ (Θ u).b = 0 := by
    intro u hu
    have h := Subgroup.map_eq_one_of_mem_lowerCentralSeries (α.comp Θ) le_rfl hu
    have h' : ((Θ u).a, (Θ u).b) = ((0 : ℤ), (0 : ℤ)) := congrArg Multiplicative.toAdd h
    exact ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩
  have h2 : (⊤ : Subgroup G).lowerCentralSeries 2 ≤ Θ.ker := by
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro u hu v _
    rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq, (h1 u hu).1, (h1 u hu).2]
    ext <;> simp [one_a, one_b, one_c]
  exact MonoidHom.mem_ker.1 (h2 ((⊤ : Subgroup G).lowerCentralSeries_antitone hr hg))

end HeisenbergInt

namespace FreeGroup

variable {X : Type*} [DecidableEq X]

/-- **The Magnus expansion in degree two and the Heisenberg group.**  Let `i` and `j` be two
letters, which may coincide.  The homomorphism from the free group to the integral Heisenberg
group that sends a letter `x` to `(a, b, 0)`, with `a = 1` for `x = x_i` and `b = 1` for
`x = x_j` and zeros otherwise (so `x_i` goes to `(1, 0, 0)` and `x_j` to `(0, 1, 0)` if the two
letters are different), sends a word `w` to the triple of the coefficients of `X_i`, of `X_j`
and of `X_i X_j` in the Magnus expansion of `w`. -/
theorem lift_heisenberg (i j : X) (h : X → HeisenbergInt)
    (ha : ∀ x, (h x).a = if x = i then 1 else 0) (hb : ∀ x, (h x).b = if x = j then 1 else 0)
    (hc : ∀ x, (h x).c = 0) (w : FreeGroup X) :
    lift h w = ⟨wordCoeff ℤ [i] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)),
      wordCoeff ℤ [j] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)),
      wordCoeff ℤ [i, j] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X))⟩ := by
  set T : FreeGroup X → HeisenbergInt := fun v =>
    ⟨wordCoeff ℤ [i] (magnus ℤ X v : GradedCompletion (gradedPart ℤ X)),
      wordCoeff ℤ [j] (magnus ℤ X v : GradedCompletion (gradedPart ℤ X)),
      wordCoeff ℤ [i, j] (magnus ℤ X v : GradedCompletion (gradedPart ℤ X))⟩ with hT
  -- multiplying a word by a letter on the left multiplies the triple by the image of the letter
  have hof : ∀ (x : X) (v : FreeGroup X), T (of x * v) = h x * T v := by
    intro x v
    have hN : wordCoeff ℤ [] (magnus ℤ X v : GradedCompletion (gradedPart ℤ X)) = 1 :=
      wordCoeff_nil_magnus v
    ext
    · show wordCoeff ℤ [i] (magnus ℤ X (of x * v) : GradedCompletion (gradedPart ℤ X)) =
        (h x).a + wordCoeff ℤ [i] (magnus ℤ X v : GradedCompletion (gradedPart ℤ X))
      rw [_root_.map_mul, Units.val_mul, ha]
      by_cases hx : x = i
      · subst hx
        rw [wordCoeff_magnus_of_mul_cons, hN, if_pos rfl, add_comm]
      · rw [wordCoeff_magnus_of_mul_of_ne x [i] fun u hu => hx (List.cons.inj hu).1.symm,
          if_neg hx, zero_add]
    · show wordCoeff ℤ [j] (magnus ℤ X (of x * v) : GradedCompletion (gradedPart ℤ X)) =
        (h x).b + wordCoeff ℤ [j] (magnus ℤ X v : GradedCompletion (gradedPart ℤ X))
      rw [_root_.map_mul, Units.val_mul, hb]
      by_cases hx : x = j
      · subst hx
        rw [wordCoeff_magnus_of_mul_cons, hN, if_pos rfl, add_comm]
      · rw [wordCoeff_magnus_of_mul_of_ne x [j] fun u hu => hx (List.cons.inj hu).1.symm,
          if_neg hx, zero_add]
    · show wordCoeff ℤ [i, j] (magnus ℤ X (of x * v) : GradedCompletion (gradedPart ℤ X)) =
        (h x).c + wordCoeff ℤ [i, j] (magnus ℤ X v : GradedCompletion (gradedPart ℤ X)) +
          (h x).a * wordCoeff ℤ [j] (magnus ℤ X v : GradedCompletion (gradedPart ℤ X))
      rw [_root_.map_mul, Units.val_mul, ha, hc]
      by_cases hx : x = i
      · subst hx
        rw [wordCoeff_magnus_of_mul_cons, if_pos rfl, zero_add, one_mul]
      · rw [wordCoeff_magnus_of_mul_of_ne x [i, j] fun u hu => hx (List.cons.inj hu).1.symm,
          if_neg hx, zero_add, zero_mul, add_zero]
  have key : ∀ u v : FreeGroup X, T (u * v) = lift h u * T v := by
    intro u
    induction u using FreeGroup.induction_on with
    | C1 =>
      intro v
      rw [one_mul, _root_.map_one, one_mul]
    | of x =>
      intro v
      rw [lift_apply_of]
      exact hof x v
    | inv_of x _ =>
      intro v
      rw [_root_.map_inv, lift_apply_of, eq_inv_mul_iff_mul_eq, ← hof, mul_inv_cancel_left]
    | mul a b iha ihb =>
      intro v
      rw [mul_assoc, iha, ihb, _root_.map_mul, mul_assoc]
  have h1 : T 1 = 1 := by
    ext
    · exact wordCoeff_singleton_magnus_one i
    · exact wordCoeff_singleton_magnus_one j
    · show wordCoeff ℤ [i, j] (magnus ℤ X 1 : GradedCompletion (gradedPart ℤ X)) = 0
      rw [_root_.map_one, Units.val_one, wordCoeff, component_one, if_neg (by simp), map_zero,
        Finsupp.zero_apply]
  have h2 := key w 1
  rw [mul_one, h1, mul_one] at h2
  exact h2.symm

/-- **The coefficient of `X_i X_j` from a homomorphism to the Heisenberg group.**  Let `i` and
`j` be two different letters and `h` a family of elements of the integral Heisenberg group with
`h i = (1, 0, *)`, `h j = (0, 1, *)` and `h x = 1` for the other letters.  If the image of a
word `w` under the homomorphism `x ↦ h x` has its first two coordinates zero, then its central
coordinate is the coefficient of `X_i X_j` in the Magnus expansion of `w`. -/
theorem wordCoeff_pair_magnus_eq_of_lift {i j : X} (hij : i ≠ j) (h : X → HeisenbergInt)
    (hi : (h i).a = 1 ∧ (h i).b = 0) (hj : (h j).a = 0 ∧ (h j).b = 1)
    (hk : ∀ x, x ≠ i → x ≠ j → h x = 1) (w : FreeGroup X)
    (hwa : (lift h w).a = 0) (hwb : (lift h w).b = 0) :
    wordCoeff ℤ [i, j] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) = (lift h w).c := by
  -- the standard images of the letters, to which `h` is conjugate
  let h₀ : X → HeisenbergInt := fun x => ⟨if x = i then 1 else 0, if x = j then 1 else 0, 0⟩
  let g : HeisenbergInt := ⟨(h j).c, -(h i).c, 0⟩
  have hconj : ∀ x, h x = g * h₀ x * g⁻¹ := by
    intro x
    by_cases hxi : x = i
    · rw [hxi]
      ext
      · rw [HeisenbergInt.conj_a, hi.1]
        simp [h₀]
      · rw [HeisenbergInt.conj_b, hi.2]
        simp [h₀, hij]
      · rw [HeisenbergInt.conj_c]
        simp [h₀, hij, g]
    · by_cases hxj : x = j
      · rw [hxj]
        ext
        · rw [HeisenbergInt.conj_a, hj.1]
          simp [h₀, Ne.symm hij]
        · rw [HeisenbergInt.conj_b, hj.2]
          simp [h₀]
        · rw [HeisenbergInt.conj_c]
          simp [h₀, Ne.symm hij, g]
      · have h0 : h₀ x = 1 := by
          ext <;> simp [h₀, hxi, hxj, HeisenbergInt.one_a, HeisenbergInt.one_b,
            HeisenbergInt.one_c]
        rw [hk x hxi hxj, h0, mul_one, mul_inv_cancel]
  have hlift : lift h = (MulAut.conj g).toMonoidHom.comp (lift h₀) := by
    refine ext_hom _ _ fun x => ?_
    rw [lift_apply_of, MonoidHom.comp_apply, lift_apply_of, hconj x]
    rfl
  have h3 := lift_heisenberg i j h₀ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) w
  have h4 : lift h₀ w = lift h w := by
    have h5 : lift h₀ w = g⁻¹ * lift h w * g⁻¹⁻¹ := by
      rw [hlift]
      show lift h₀ w = g⁻¹ * (g * lift h₀ w * g⁻¹) * g⁻¹⁻¹
      group
    rw [h5, HeisenbergInt.conj_eq_self hwa hwb]
  rw [← h4, h3]

/-- **A repeated letter.**  Twice the coefficient of `X_i X_i` in the Magnus expansion of a word
`w` is `e (e - 1)`, where `e` is the coefficient of `X_i`, the exponent sum of the letter `x_i`
in `w`: the coefficient is the binomial coefficient `e (e - 1) / 2`, as in the binomial series
`(1 + X_i) ^ e`. -/
theorem two_mul_wordCoeff_pair_magnus_self (i : X) (w : FreeGroup X) :
    2 * wordCoeff ℤ [i, i] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) =
      wordCoeff ℤ [i] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) *
        (wordCoeff ℤ [i] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) - 1) := by
  -- the letter `x_i` goes to `(1, 1, 0)`, the other letters to the unit
  let h : X → HeisenbergInt := fun x => ⟨if x = i then 1 else 0, if x = i then 1 else 0, 0⟩
  have key : ∀ v : FreeGroup X, (lift h v).a = (lift h v).b ∧
      2 * (lift h v).c = (lift h v).a * ((lift h v).a - 1) := by
    intro v
    induction v using FreeGroup.induction_on with
    | C1 =>
      rw [_root_.map_one]
      simp [HeisenbergInt.one_a, HeisenbergInt.one_b, HeisenbergInt.one_c]
    | of x =>
      rw [lift_apply_of]
      by_cases hx : x = i <;> simp [h, hx]
    | inv_of x _ =>
      rw [_root_.map_inv, lift_apply_of]
      by_cases hx : x = i <;>
        simp [h, hx, HeisenbergInt.inv_a, HeisenbergInt.inv_b, HeisenbergInt.inv_c]
    | mul a b iha ihb =>
      rw [_root_.map_mul]
      simp only [HeisenbergInt.mul_a, HeisenbergInt.mul_b, HeisenbergInt.mul_c]
      refine ⟨by rw [iha.1, ihb.1], ?_⟩
      rw [← ihb.1]
      linear_combination iha.2 + ihb.2
  have h3 := lift_heisenberg i i h (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) w
  have h4 := (key w).2
  rw [h3] at h4
  exact h4

/-- **The commutator of two letters.**  For two different letters `x_i` and `x_j`, the Magnus
expansion of the commutator `x_i x_j x_i⁻¹ x_j⁻¹` begins with `1 + X_i X_j - X_j X_i`: the
coefficient of `X_i X_j` is `1` and that of `X_j X_i` is `-1`. -/
theorem wordCoeff_pair_magnus_commutator {i j : X} (hij : i ≠ j) :
    wordCoeff ℤ [i, j] (magnus ℤ X (of i * of j * (of i)⁻¹ * (of j)⁻¹) :
        GradedCompletion (gradedPart ℤ X)) = 1 ∧
      wordCoeff ℤ [j, i] (magnus ℤ X (of i * of j * (of i)⁻¹ * (of j)⁻¹) :
        GradedCompletion (gradedPart ℤ X)) = -1 := by
  constructor
  · have h := lift_heisenberg i j
      (fun x => ⟨if x = i then 1 else 0, if x = j then 1 else 0, 0⟩)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (of i * of j * (of i)⁻¹ * (of j)⁻¹)
    rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_inv,
      lift_apply_of, lift_apply_of, ← commutatorElement_def,
      HeisenbergInt.commutatorElement_eq] at h
    have h' := congrArg HeisenbergInt.c h
    simp only [if_true, if_neg hij, if_neg (Ne.symm hij)] at h'
    rw [← h']
    norm_num
  · have h := lift_heisenberg j i
      (fun x => ⟨if x = j then 1 else 0, if x = i then 1 else 0, 0⟩)
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (of i * of j * (of i)⁻¹ * (of j)⁻¹)
    rw [_root_.map_mul, _root_.map_mul, _root_.map_mul, _root_.map_inv, _root_.map_inv,
      lift_apply_of, lift_apply_of, ← commutatorElement_def,
      HeisenbergInt.commutatorElement_eq] at h
    have h' := congrArg HeisenbergInt.c h
    simp only [if_true, if_neg hij, if_neg (Ne.symm hij)] at h'
    rw [← h']
    norm_num

/-- **The two orders of two letters.**  For two different letters `x_i` and `x_j`, the
coefficients of `X_i X_j` and of `X_j X_i` in the Magnus expansion of a word add up to the
product of the coefficients of `X_i` and of `X_j`. -/
theorem wordCoeff_pair_magnus_add_swap {i j : X} (hij : i ≠ j) (w : FreeGroup X) :
    wordCoeff ℤ [i, j] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) +
        wordCoeff ℤ [j, i] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) =
      wordCoeff ℤ [i] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) *
        wordCoeff ℤ [j] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) := by
  -- the automorphism `(a, b, c) ↦ (b, a, a b - c)` of the Heisenberg group
  let sw : HeisenbergInt →* HeisenbergInt :=
    { toFun := fun g => ⟨g.b, g.a, g.a * g.b - g.c⟩
      map_one' := by
        ext <;> simp [HeisenbergInt.one_a, HeisenbergInt.one_b, HeisenbergInt.one_c]
      map_mul' := fun g h => by
        ext
        · rfl
        · rfl
        · show (g.a + h.a) * (g.b + h.b) - (g.c + h.c + g.a * h.b) =
            g.a * g.b - g.c + (h.a * h.b - h.c) + g.b * h.a
          ring }
  have h1 := lift_heisenberg i j
    (fun x => ⟨if x = i then 1 else 0, if x = j then 1 else 0, 0⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) w
  have h2 := lift_heisenberg j i
    (fun x => ⟨if x = j then 1 else 0, if x = i then 1 else 0, 0⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) w
  have h3 : sw.comp (lift fun x => (⟨if x = i then 1 else 0, if x = j then 1 else 0, 0⟩ :
      HeisenbergInt)) =
      lift fun x => (⟨if x = j then 1 else 0, if x = i then 1 else 0, 0⟩ : HeisenbergInt) := by
    refine ext_hom _ _ fun x => ?_
    rw [MonoidHom.comp_apply, lift_apply_of, lift_apply_of]
    ext
    · rfl
    · rfl
    · show (if x = i then (1 : ℤ) else 0) * (if x = j then 1 else 0) - 0 = 0
      by_cases hx : x = i
      · rw [if_neg fun h => hij (hx.symm.trans h), mul_zero, sub_zero]
      · rw [if_neg hx, zero_mul, sub_zero]
  have h4 := DFunLike.congr_fun h3 w
  rw [MonoidHom.comp_apply, h1, h2] at h4
  have h5 := congrArg HeisenbergInt.c h4
  have h6 : wordCoeff ℤ [i] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) *
      wordCoeff ℤ [j] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) -
      wordCoeff ℤ [i, j] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) =
      wordCoeff ℤ [j, i] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) := h5
  rw [← h6]
  ring

/-- Multiplying a word on the right by the `n`-th power of the commutator of two different
letters `x_i` and `x_j` adds `n` to the coefficient of `X_i X_j` in its Magnus expansion. -/
theorem wordCoeff_pair_magnus_mul_commutator_zpow {i j : X} (hij : i ≠ j) (w : FreeGroup X)
    (n : ℤ) :
    wordCoeff ℤ [i, j] (magnus ℤ X (w * (of i * of j * (of i)⁻¹ * (of j)⁻¹) ^ n) :
        GradedCompletion (gradedPart ℤ X)) =
      wordCoeff ℤ [i, j] (magnus ℤ X w : GradedCompletion (gradedPart ℤ X)) + n := by
  have h := fun v => lift_heisenberg i j
    (fun x => ⟨if x = i then 1 else 0, if x = j then 1 else 0, 0⟩)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) v
  have h1 := h (w * (of i * of j * (of i)⁻¹ * (of j)⁻¹) ^ n)
  rw [_root_.map_mul, _root_.map_zpow, _root_.map_mul, _root_.map_mul, _root_.map_mul,
    _root_.map_inv, _root_.map_inv, lift_apply_of, lift_apply_of, ← commutatorElement_def,
    HeisenbergInt.commutatorElement_eq, HeisenbergInt.zpow_eq rfl rfl, h w] at h1
  have h' := congrArg HeisenbergInt.c h1
  simp only [HeisenbergInt.mul_c, if_true, if_neg hij, if_neg (Ne.symm hij)] at h'
  rw [← h']
  ring

end FreeGroup

namespace Knot.Link

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- **The meridians generate the group modulo the lower central series.**  Let `mer` be a family
of meridians of the components of a link of the 3-sphere, one for each component.  Every element
of the group of the link is, modulo each term of the lower central series, the image of a word
in these meridians. -/
theorem exists_lift_inv_mul_mem_lowerCentralSeries {x : L.complement}
    (mer : Fin n → FundamentalGroup L.complement x) (hmer : ∀ i, L.IsMeridian i (mer i))
    (g : FundamentalGroup L.complement x) (r : ℕ) :
    ∃ w : FreeGroup (Fin n), (FreeGroup.lift mer w)⁻¹ * g ∈
      (⊤ : Subgroup (FundamentalGroup L.complement x)).lowerCentralSeries r := by
  obtain ⟨ψ, -, hker, hψ⟩ := L.exists_monoidHom_meridian x
  -- the words in the meridians and the commutators generate the group
  have h : (FreeGroup.lift mer).range ⊔ commutator (FundamentalGroup L.complement x) = ⊤ := by
    rw [eq_top_iff]
    intro u _
    have hu : ψ (FreeGroup.lift mer (List.ofFn fun j : Fin n =>
        (FreeGroup.of j : FreeGroup (Fin n)) ^ Multiplicative.toAdd (ψ u) j).prod) = ψ u := by
      rw [FreeGroup.map_lift_eq_lift_single mer ψ fun j => hψ j _ (hmer j),
        FreeGroup.lift_prod_zpow_single, ofAdd_toAdd]
    rw [← mul_inv_cancel_left (FreeGroup.lift mer (List.ofFn fun j : Fin n =>
      (FreeGroup.of j : FreeGroup (Fin n)) ^ Multiplicative.toAdd (ψ u) j).prod) u]
    refine Subgroup.mul_mem_sup (MonoidHom.mem_range.2 ⟨_, rfl⟩) ?_
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, hu, inv_mul_cancel]
  have hg : g ∈ (FreeGroup.lift mer).range ⊔
      (⊤ : Subgroup (FundamentalGroup L.complement x)).lowerCentralSeries r := by
    rw [Subgroup.sup_lowerCentralSeries_eq_top _ h r]
    exact Subgroup.mem_top g
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.1 hg
  obtain ⟨w, rfl⟩ := MonoidHom.mem_range.1 hy
  exact ⟨w, by rwa [inv_mul_cancel_left]⟩

end Knot.Link
