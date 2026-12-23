/-
The Hennings bead sum in the double of the group of order two.
-/
import Canon.Lemmas.Hennings.Examples
import Canon.Lemmas.Hennings.OverUnder
import Canon.Hennings.Bead

/-!
# The Hennings bead sum in the double of the group of order two

The double of the group of order two is the group algebra of `ℤˣ × ℤˣ` with generators
`a = (-1, 1)`, `b = (1, -1)` and the R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)`; its integral
reads the coefficient of the unit, which is the mean of the four characters.  Since a character
is multiplicative, the bead sum of a code factors over the crossings, and each crossing
contributes the sign `-1` or `1` of the two characters on the components of its branches.

* `Hennings.toricChar`: the four characters; `Hennings.coeffOne_eq_sum_toricChar`: the
  integral is their mean.
* `Hennings.bracket_toric`: the bead sum of a code in which every crossing has one overpassage
  and one underpassage.
* `Hennings.IsRotationalGaussCode.bracket_toric`: the bead sum of a reading of the vertical
  projection of a link is `4⁻ⁿ ∑ (-1) ^ (∑ Aᵢⱼ)`, the sum over the pairs `e`, `d` of sets of
  components and the exponent over `i` in `e` and `j` in `d`, where `A` has the self-writhes
  of the diagram on the diagonal and the linking numbers of the link elsewhere.
-/

open TensorProduct HopfAlgebra Hopf.KleinFour

open scoped Manifold

namespace Hennings

section Lists

variable {α M : Type*} [CommMonoid M] {m : ℕ}

/-- A product over a list, sorted by a key with values in `Fin m`. -/
theorem prod_map_eq_prod_filter (key : α → Fin m) (φ : α → M) (l : List α) :
    (l.map φ).prod = ∏ c, ((l.filter fun p => key p = c).map φ).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, ih]
    have h : ∀ c, (((a :: l).filter fun p => key p = c).map φ).prod =
        (if key a = c then φ a else 1) * ((l.filter fun p => key p = c).map φ).prod := by
      intro c
      by_cases hc : key a = c
      · rw [List.filter_cons_of_pos (by simpa using hc), List.map_cons, List.prod_cons, if_pos hc]
      · rw [List.filter_cons_of_neg (by simpa using hc), if_neg hc, one_mul]
    rw [Finset.prod_congr rfl fun c _ => h c, Finset.prod_mul_distrib, Finset.prod_ite_eq,
      if_pos (Finset.mem_univ _)]

/-- A product over the entries of a list with a given key, of a function with two values. -/
theorem prod_map_filter_ite (key : α → Fin m) (b : α → Bool) (x y : M) (c : Fin m) (l : List α) :
    ((l.filter fun p => key p = c).map fun p => if b p then x else y).prod =
      x ^ l.countP (fun p => key p = c ∧ b p = true) *
        y ^ l.countP (fun p => key p = c ∧ b p = false) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases hc : key a = c
    · rw [List.filter_cons_of_pos (by simpa using hc), List.map_cons, List.prod_cons, ih]
      cases hb : b a
      · rw [List.countP_cons_of_neg (by simp [hb]), List.countP_cons_of_pos (by simp [hc, hb]),
          if_neg (by simp), pow_succ]
        rw [mul_comm y, mul_assoc]
      · rw [List.countP_cons_of_pos (by simp [hc, hb]), List.countP_cons_of_neg (by simp [hb]),
          if_pos rfl, pow_succ]
        rw [mul_comm _ x, mul_assoc]
    · rw [List.filter_cons_of_neg (by simpa using hc), ih, List.countP_cons_of_neg (by simp [hc]),
        List.countP_cons_of_neg (by simp [hc])]

end Lists

section ToricCharacters

variable (𝕜 : Type*) [Field 𝕜]

/-- The sign of a unit of `ℤ`, in the field `𝕜`, as a homomorphism of monoids. -/
def toricSign : ℤˣ →* 𝕜 :=
  ((Int.castRingHom 𝕜 : ℤ →+* 𝕜) : ℤ →* 𝕜).comp (Units.coeHom ℤ)

/-- The character `χ` of the group algebra of `ℤˣ × ℤˣ` with `χ(a) = -1` exactly if `e` and
`χ(b) = -1` exactly if `d`, for the generators `a = (-1, 1)` and `b = (1, -1)`. -/
noncomputable def toricChar (e d : Bool) : MonoidAlgebra 𝕜 (ℤˣ × ℤˣ) →ₐ[𝕜] 𝕜 :=
  MonoidAlgebra.lift 𝕜 𝕜 (ℤˣ × ℤˣ)
    (MonoidHom.coprod (if e then toricSign 𝕜 else 1) (if d then toricSign 𝕜 else 1))

/-- The character `toricChar 𝕜 e d` takes the value `-1` at the generator `a` if `e` is `true` and
the value `1` otherwise. -/
theorem toricChar_genA (e d : Bool) : toricChar 𝕜 e d (genA 𝕜) = if e then -1 else 1 := by
  cases e <;> cases d <;> simp [toricChar, genA, toricSign]

/-- The character `toricChar 𝕜 e d` takes the value `-1` at the generator `b` if `d` is `true` and
the value `1` otherwise. -/
theorem toricChar_genB (e d : Bool) : toricChar 𝕜 e d (genB 𝕜) = if d then -1 else 1 := by
  cases e <;> cases d <;> simp [toricChar, genB, toricSign]

/-- The antipode of the group algebra of `ℤˣ × ℤˣ` is the identity. -/
theorem antipode_toric (x : MonoidAlgebra 𝕜 (ℤˣ × ℤˣ)) : antipode 𝕜 x = x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single]
    obtain ⟨x, y⟩ := g
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
      simp
  | add x y hx hy => rw [map_add, hx, hy]
  | smul r x hx => rw [map_smul, hx]

variable [Invertible (2 : 𝕜)]

/-- The coefficient of the unit is the mean of the four characters. -/
theorem coeffOne_eq_sum_toricChar (x : MonoidAlgebra 𝕜 (ℤˣ × ℤˣ)) :
    Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ) x = ⅟2 * ⅟2 * ∑ e : Bool, ∑ d : Bool, toricChar 𝕜 e d x := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [MonoidAlgebra.of_apply, Hopf.coeffOne_single]
    obtain ⟨x, y⟩ := g
    have h0 : (2 : 𝕜) ≠ 0 := (isUnit_of_invertible (2 : 𝕜)).ne_zero
    rcases Int.units_eq_one_or x with rfl | rfl <;> rcases Int.units_eq_one_or y with rfl | rfl <;>
      simp [toricChar, toricSign, invOf_eq_inv]
    field_simp
  | add x y hx hy =>
    simp only [map_add, hx, hy, Finset.sum_add_distrib, mul_add]
  | smul r x hx =>
    simp only [map_smul, hx, smul_eq_mul, ← Finset.mul_sum]
    ring

/-- The two legs of the R-matrix of the double of the group of order two under two characters,
summed over the index: the value is `-1` if the first character is `-1` on `a` and the second
one is `-1` on `b`, and `1` otherwise. -/
theorem sum_toricChar_toricLeft_mul_toricRight (e d e' d' : Bool) :
    ∑ j, toricChar 𝕜 e d (toricLeft 𝕜 j) * toricChar 𝕜 e' d' (toricRight 𝕜 j) =
      if e ∧ d' then -1 else 1 := by
  have h0 : (2 : 𝕜) ≠ 0 := (isUnit_of_invertible (2 : 𝕜)).ne_zero
  simp only [Fin.sum_univ_four, toricLeft, toricRight, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, map_smul,
    map_neg, map_one, toricChar_genA, toricChar_genB, smul_eq_mul, invOf_eq_inv]
  cases e <;> cases d' <;> simp <;> field_simp <;> norm_num

end ToricCharacters

section ToricBracket

variable {𝕜 : Type*} [Field 𝕜] {n m : ℕ}

/-- In the group algebra of `ℤˣ × ℤˣ`, with `G = 1`, the bead of a passage is a leg of the
R-matrix: the second leg on an overpassage and the first one on an underpassage. -/
theorem bead_toric [Invertible (2 : 𝕜)] (pos : Fin m → Bool) (f : Fin m → Fin 4)
    (p : Fin m × Bool × ℤ) :
    bead 𝕜 (1 : (MonoidAlgebra 𝕜 (ℤˣ × ℤˣ))ˣ) (toricLeft 𝕜) (toricRight 𝕜) pos f p =
      if p.2.1 then toricRight 𝕜 (f p.1) else toricLeft 𝕜 (f p.1) := by
  unfold bead antipodePow
  simp only [one_zpow, Units.val_one, one_mul, mul_one, antipode_toric, ite_self]

/-- A character of the group algebra of `ℤˣ × ℤˣ` on the word of a component. -/
theorem toricChar_word [Invertible (2 : 𝕜)] (e d : Bool) (pos : Fin m → Bool)
    (f : Fin m → Fin 4) (l : List (Fin m × Bool × ℤ)) :
    toricChar 𝕜 e d
        (word 𝕜 (1 : (MonoidAlgebra 𝕜 (ℤˣ × ℤˣ))ˣ) (toricLeft 𝕜) (toricRight 𝕜) pos f l) =
      (l.map fun p => if p.2.1 then toricChar 𝕜 e d (toricRight 𝕜 (f p.1))
        else toricChar 𝕜 e d (toricLeft 𝕜 (f p.1))).prod := by
  rw [word, List.map_reverse, List.prod_reverse, map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun p _ => ?_)
  rw [Function.comp_apply, bead_toric, apply_ite (toricChar 𝕜 e d)]

/-- **The Hennings bead sum in the double of the group of order two.**  Let a code with `n`
components and `m` crossings be such that every crossing `c` has one overpassage, on the
component `o c`, and one underpassage, on the component `u c`.  In the group algebra of
`ℤˣ × ℤˣ` with the R-matrix `½ (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)`, with `G = 1` and the integral
that reads the coefficient of the unit, the bead sum of the code is `4⁻ⁿ` times the sum, over
all pairs `e`, `d` of sets of components, of the product over the crossings of the signs `-1`
for the crossings whose under component is in `e` and whose over component is in `d`. -/
theorem bracket_toric [Invertible (2 : 𝕜)] (pos : Fin m → Bool) (W : Fin n → ℤ)
    (code : Fin n → List (Fin m × Bool × ℤ)) (o u : Fin m → Fin n)
    (hO : ∀ c i, (code i).countP (fun p => p.1 = c ∧ p.2.1 = true) = if i = o c then 1 else 0)
    (hU : ∀ c i, (code i).countP (fun p => p.1 = c ∧ p.2.1 = false) = if i = u c then 1 else 0) :
    bracket (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1 (toricLeft 𝕜) (toricRight 𝕜) pos W code =
      (⅟2 * ⅟2 : 𝕜) ^ n * ∑ e : Fin n → Bool, ∑ d : Fin n → Bool,
        ∏ c, if e (u c) ∧ d (o c) then (-1 : 𝕜) else 1 := by
  classical
  -- the scalar of a component, by characters
  set F : (Fin m → Fin 4) → Fin n → Bool → Bool → 𝕜 := fun f i e d =>
    ((code i).map fun p => if p.2.1 then toricChar 𝕜 e d (toricRight 𝕜 (f p.1))
      else toricChar 𝕜 e d (toricLeft 𝕜 (f p.1))).prod with hF
  have hcomp : ∀ (f : Fin m → Fin 4) (i : Fin n),
      Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ) (↑((1 : (MonoidAlgebra 𝕜 (ℤˣ × ℤˣ))ˣ) ^ (1 - W i)) *
        word 𝕜 1 (toricLeft 𝕜) (toricRight 𝕜) pos f (code i)) =
      ⅟2 * ⅟2 * ∑ e : Bool, ∑ d : Bool, F f i e d := by
    intro f i
    rw [one_zpow, Units.val_one, one_mul, coeffOne_eq_sum_toricChar]
    simp only [toricChar_word, hF]
  -- the product over the components of the sums over the characters
  have hdist : ∀ f : Fin m → Fin 4, ∏ i : Fin n, (⅟2 * ⅟2 * ∑ e : Bool, ∑ d : Bool, F f i e d) =
      (⅟2 * ⅟2 : 𝕜) ^ n * ∑ e : Fin n → Bool, ∑ d : Fin n → Bool, ∏ i, F f i (e i) (d i) := by
    intro f
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_univ_sum, Fintype.piFinset_univ]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  -- the beads of a component, sorted by their crossings
  have hsort : ∀ (e d : Fin n → Bool) (f : Fin m → Fin 4) (i : Fin n), F f i (e i) (d i) =
      ∏ c, (if i = o c then toricChar 𝕜 (e i) (d i) (toricRight 𝕜 (f c)) else 1) *
        (if i = u c then toricChar 𝕜 (e i) (d i) (toricLeft 𝕜 (f c)) else 1) := by
    intro e d f i
    rw [hF]
    simp only
    rw [prod_map_eq_prod_filter (fun p : Fin m × Bool × ℤ => p.1)]
    refine Finset.prod_congr rfl fun c _ => ?_
    have h1 : ((code i).filter fun p => p.1 = c).map (fun p =>
        if p.2.1 then toricChar 𝕜 (e i) (d i) (toricRight 𝕜 (f p.1))
        else toricChar 𝕜 (e i) (d i) (toricLeft 𝕜 (f p.1))) =
        ((code i).filter fun p => p.1 = c).map (fun p =>
        if p.2.1 then toricChar 𝕜 (e i) (d i) (toricRight 𝕜 (f c))
        else toricChar 𝕜 (e i) (d i) (toricLeft 𝕜 (f c))) := by
      refine List.map_congr_left fun p hp => ?_
      have hpc : p.1 = c := by simpa using (List.mem_filter.1 hp).2
      rw [hpc]
    rw [h1, prod_map_filter_ite (fun p : Fin m × Bool × ℤ => p.1) (fun p => p.2.1), hO c i,
      hU c i]
    by_cases h2 : i = o c <;> by_cases h3 : i = u c <;> simp [h2, h3]
  unfold bracket
  simp only [hcomp, hdist]
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [hsort e d]
  have hswap : ∀ f : Fin m → Fin 4,
      ∏ i, ∏ c, (if i = o c then toricChar 𝕜 (e i) (d i) (toricRight 𝕜 (f c)) else 1) *
        (if i = u c then toricChar 𝕜 (e i) (d i) (toricLeft 𝕜 (f c)) else 1) =
      ∏ c, toricChar 𝕜 (e (u c)) (d (u c)) (toricLeft 𝕜 (f c)) *
        toricChar 𝕜 (e (o c)) (d (o c)) (toricRight 𝕜 (f c)) := by
    intro f
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun c _ => ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq',
      if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _), mul_comm]
  simp only [hswap]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum
    (f := fun c j => toricChar 𝕜 (e (u c)) (d (u c)) (toricLeft 𝕜 j) *
      toricChar 𝕜 (e (o c)) (d (o c)) (toricRight 𝕜 j))]
  refine Finset.prod_congr rfl fun c _ => ?_
  rw [sum_toricChar_toricLeft_mul_toricRight]

/-- A product over the crossings of a code of a quantity that depends on the components of the
two branches only: it is the product over the pairs of components of its powers. -/
theorem prod_over_under {M : Type*} [CommMonoid M] (o u : Fin m → Fin n) (g : Fin n → Fin n → M) :
    ∏ c, g (u c) (o c) =
      ∏ i, ∏ j, g i j ^ (Finset.univ.filter fun c => u c = i ∧ o c = j).card := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ u]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_fiberwise _ o]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Finset.filter_filter, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun c hc => ?_
  obtain ⟨hu, ho⟩ := (Finset.mem_filter.1 hc).2
  rw [hu, ho]

/-- A power of `-1` whose exponent has the parity of an integer `a`. -/
theorem neg_one_pow_of_modEq {R : Type*} [Ring R] {k : ℕ} {a : ℤ} (h : (k : ℤ) ≡ a [ZMOD 2]) :
    (-1 : R) ^ k = if Odd a then -1 else 1 := by
  have hiff : Odd a ↔ Odd k := by
    rw [← Int.odd_coe_nat, Int.odd_iff, Int.odd_iff, ← h.eq]
  by_cases hk : Odd k
  · rw [if_pos (hiff.2 hk), hk.neg_one_pow]
  · rw [if_neg fun h' => hk (hiff.1 h'), (Nat.not_odd_iff_even.1 hk).neg_one_pow]

/-- **The Hennings bead sum of a link diagram in the double of the group of order two.**  Let
`pos`, `W`, `code` be a rotational Gauss code of a plane diagram `D` with `n` components which is
the vertical projection of a link `K`, and let `A` be the matrix with the self-writhes of `D` on
the diagonal and the linking numbers of `K` elsewhere.  The bead sum of the code is
`4⁻ⁿ ∑ (-1) ^ (∑ Aᵢⱼ)`: the outer sum is over all pairs `e`, `d` of sets of components, the
exponent is the sum of the `Aᵢⱼ` over `i` in `e` and `j` in `d`.  It depends only on the
parities of the entries of `A`, and not on the diagram or on the base points. -/
theorem IsRotationalGaussCode.bracket_toric [Invertible (2 : 𝕜)] {D : Diagram.PlaneDiagram n}
    {b : Fin n → ℝ} {pos : Fin m → Bool} {W : Fin n → ℤ}
    {code : Fin n → List (Fin m × Bool × ℤ)} (hread : IsRotationalGaussCode D b pos W code)
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (hK : D.IsProjectionOf K) :
    bracket (Hopf.coeffOne 𝕜 (ℤˣ × ℤˣ)) 1 (toricLeft 𝕜) (toricRight 𝕜) pos W code =
      (⅟2 * ⅟2 : 𝕜) ^ n * ∑ e : Fin n → Bool, ∑ d : Fin n → Bool, ∏ i, ∏ j,
        if e i ∧ d j ∧ Odd (if i = j then D.selfWrithe i else K.linkingNumber i j) then (-1 : 𝕜)
        else 1 := by
  classical
  obtain ⟨o, u, hO, hU, hself, hmixed⟩ := hread.exists_over_under
  rw [Hennings.bracket_toric pos W code o u hO hU]
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  rw [prod_over_under o u fun i j => if e i ∧ d j then (-1 : 𝕜) else 1]
  refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
  have hmod : ((Finset.univ.filter fun c => u c = i ∧ o c = j).card : ℤ) ≡
      (if i = j then D.selfWrithe i else K.linkingNumber i j) [ZMOD 2] := by
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      exact hself i
    · rw [if_neg hij]
      exact hmixed K hK i j hij
  by_cases hed : e i ∧ d j
  · rw [if_pos hed, neg_one_pow_of_modEq hmod]
    by_cases hodd : Odd (if i = j then D.selfWrithe i else K.linkingNumber i j)
    · rw [if_pos hodd, if_pos ⟨hed.1, hed.2, hodd⟩]
    · rw [if_neg hodd, if_neg fun h => hodd h.2.2]
  · rw [if_neg hed, one_pow, if_neg fun h => hed ⟨h.1, h.2.1⟩]

end ToricBracket

end Hennings
