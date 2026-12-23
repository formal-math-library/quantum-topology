/-
The Jones polynomial at a primitive twelfth root of unity from the Gauss sum of the signed
Laplacian of the checkerboard graph modulo three.
-/
import Canon.Lemmas.JonesCounting.TaitColouring
import Canon.Lemmas.LinkPoly.TaitLaplacian

/-!
# The Jones polynomial at `t = e ^ (± π i / 3)` as a Gauss sum modulo `3`

At a primitive twelfth root of unity `x`, standing for `t ^ (1 / 2)`, the number
`δ = -x - x⁻¹` has `δ ^ 2 = 3`, and the Jones state sum of a code is a Potts sum with three
colours on its checkerboard graph (`LinkPoly.pow_mul_jonesAt_eq_sum_colouring`).  Since the colours
`a`, `b` modulo `3` are equal exactly when `(a - b) ^ 2 = 0` and `(a - b) ^ 2 = 1` otherwise,
the Potts sum is a Gauss sum of the signed Laplacian of the graph at the cube root of unity
`-x⁻²`.

* `LinkPoly.jonesAt_of_twelfth_root`: if the Gauss sum is `± (1 + 2 (-x⁻²)) ^ m`, then the value
  of the Jones polynomial is a sign times a power of `x` times a power of `δ`, whose exponent
  is a natural number because the value is integral over `ℤ`.
-/

open Finset Matrix

namespace JonesCounting

/-- The Potts weight of an edge whose ends have the colours `a`, `b` modulo `3`, through the
square of the difference of the colours: for `ζ * ζ' = 1` and `ζ' ^ 3 = 1` the weight, `ζ` or
`ζ'` according to the sign `τ` of the edge if `a = b` and `1` otherwise, is the weight for equal
colours times `ζ' ^ (± (a - b) ^ 2)`. -/
theorem ite_eq_mul_pow_val_three {R : Type*} [CommRing R] {ζ ζ' : R} (h : ζ * ζ' = 1)
    (h3 : ζ' ^ 3 = 1) (τ : Bool) (a b : ZMod 3) :
    (if a = b then (if τ then ζ else ζ') else 1) =
      (if τ then ζ else ζ') * ζ' ^ ((if τ then 1 else -1) * (a - b) ^ 2 : ZMod 3).val := by
  have key : ∀ c : ZMod 3, c ≠ 0 → c ^ 2 = 1 := by decide
  by_cases hab : a = b
  · subst hab
    simp
  · rw [if_neg hab, key (a - b) (sub_ne_zero.mpr hab)]
    cases τ
    · have e : ((if false = true then 1 else -1) * 1 : ZMod 3).val = 2 := by decide
      rw [e]
      simp only [Bool.false_eq_true, if_false]
      linear_combination -h3
    · have e : ((if true = true then 1 else -1) * 1 : ZMod 3).val = 1 := by decide
      rw [e]
      simp only [if_true]
      linear_combination -h

/-- **The Potts weight of a colouring modulo `3` as a value of a quadratic character.**  For a
list of `n` edges with the ends `u c`, `w c` among `N` vertices and the signs `τ c`, and
`ζ * ζ' = 1`, `ζ' ^ 3 = 1`: the product over the edges of the weights of a colouring `y` modulo
`3` (`ζ` or `ζ'` according to the sign at an edge whose ends have the same colour, `1` at the
others) is `ζ ^ a * ζ' ^ b * ζ' ^ (yᵀ L y)`, with `a` and `b` the numbers of edges of sign `true`
and `false` and `L` the signed Laplacian. -/
theorem prod_ite_eq_pow_val_three {R : Type*} [CommRing R] {ζ ζ' : R} (h : ζ * ζ' = 1)
    (h3 : ζ' ^ 3 = 1) {N n : ℕ} (u w : Fin n → Fin N) (τ : Fin n → Bool) (y : Fin N → ZMod 3) :
    ∏ c, (if y (u c) = y (w c) then (if τ c then ζ else ζ') else 1) =
      ζ ^ (univ.filter fun c => τ c = true).card * ζ' ^ (univ.filter fun c => τ c = false).card *
        ζ' ^ (y ⬝ᵥ ((Matrix.of fun i j : Fin N =>
          lapEntry (List.ofFn fun c => ((u c : ℕ), (w c : ℕ), τ c)) i j).map
            (Int.cast : ℤ → ZMod 3)) *ᵥ y).val := by
  rw [dotProduct_map_lapEntry_mulVec, pow_val_sum h3,
    prod_congr rfl fun c _ => ite_eq_mul_pow_val_three h h3 (τ c) (y (u c)) (y (w c)),
    prod_mul_distrib, prod_ite, prod_const, prod_const]
  simp only [Bool.not_eq_true]

end JonesCounting

namespace LinkPoly

open Diagram JonesCounting

variable {K : Type*} [Field K] [CharZero K]

/-- **The Jones polynomial at a primitive twelfth root of unity.**  Let `x` be a primitive
twelfth root of unity of a field of characteristic zero, standing for `t ^ (1 / 2)`, so that
`t = x ^ 2 = e ^ (± π i / 3)` and `δ = -x - x⁻¹` has `δ ^ 2 = 3`.  If the Gauss sum of the signed
Laplacian of the checkerboard graph of a code modulo `3` at the cube root of unity `-x⁻²` is
`± (1 + 2 (-x⁻²)) ^ m`, then `2 N + 1 ≤ l + m + v`, with `N` the number of darts, `l` the number
of components without crossings and `v` the number of circles of the checkerboard state, and
the value at `x` of the Jones polynomial is the same sign times
`(-1) ^ m * x ^ (p + 10 m' + 11 a + 2 b + 3 m) * δ ^ (l + m + v - (2 N + 1))`: here `p` and `m'`
count the positive and the negative crossings, `a` and `b` the crossings where the checkerboard
state has the `B`-smoothing and the `A`-smoothing. -/
theorem jonesAt_of_twelfth_root (x : Kˣ) (hx : (x : K) ^ 4 - (x : K) ^ 2 + 1 = 0) (D : PD)
    (o : D.Orientation) (hD : 0 < D.numComponentsB) (sgn : Bool) (m : ℕ)
    (hG : ∑ y : Fin (4 * D.numCrossings) → ZMod 3,
        (-((x⁻¹ : Kˣ) : K) ^ 2) ^ (y ⬝ᵥ ((taitLaplacian D).map (Int.cast : ℤ → ZMod 3)) *ᵥ y).val =
      (if sgn then -1 else 1) * (1 + 2 * (-((x⁻¹ : Kˣ) : K) ^ 2)) ^ m) :
    2 * (4 * D.numCrossings) + 1 ≤ D.loops + m + numVerts (edgeTableOf D) ∧
    jonesAt x D o = (if sgn then -1 else 1) * (-1) ^ m *
      (x : K) ^ ((Finset.univ.filter fun c => D.sign o c = 1).card +
        10 * (Finset.univ.filter fun c => D.sign o c = -1).card +
        11 * (Finset.univ.filter fun c => D.checkerState (checker D) c = true).card +
        2 * (Finset.univ.filter fun c => D.checkerState (checker D) c = false).card + 3 * m) *
      (-(x : K) - ((x⁻¹ : Kˣ) : K)) ^
        (D.loops + m + numVerts (edgeTableOf D) - (2 * (4 * D.numCrossings) + 1)) := by
  set X : K := (x : K) with hX
  set X' : K := ((x⁻¹ : Kˣ) : K) with hX'
  have hXX' : X * X' = 1 := x.mul_inv
  set d : K := -X - X' with hd
  set n := D.numCrossings with hn
  set v := numVerts (edgeTableOf D) with hv
  set p := (Finset.univ.filter fun c => D.sign o c = 1).card with hp
  set m' := (Finset.univ.filter fun c => D.sign o c = -1).card with hm'
  set a := (Finset.univ.filter fun c => D.checkerState (checker D) c = true).card with ha
  set b := (Finset.univ.filter fun c => D.checkerState (checker D) c = false).card with hb
  have hab : a + b = n := by
    rw [ha, hb, ← Finset.card_union_of_disjoint, ← Finset.filter_or]
    · rw [Finset.filter_true_of_mem fun c _ => by cases D.checkerState (checker D) c <;> simp]
      simp [hn]
    · rw [Finset.disjoint_filter]
      intro c _ h1 h2
      rw [h1] at h2
      exact Bool.noConfusion h2
  -- the relations of a primitive twelfth root of unity
  have h6 : X ^ 6 = -1 := by linear_combination (X ^ 2 + 1) * hx
  have h12 : X ^ 12 = 1 := by linear_combination (X ^ 6 - 1) * h6
  have hX'2 : X' ^ 2 = 1 - X ^ 2 := by
    linear_combination X' ^ 2 * hx + (X * X' + 1) * (1 - X ^ 2) * hXX'
  have hX'10 : X' ^ 2 = X ^ 10 := by linear_combination hX'2 - X ^ 4 * h6 + hx
  have hd2 : d ^ 2 = ((3 : ℕ) : K) := by
    rw [hd]
    push_cast
    linear_combination hX'2 + 2 * hXX'
  have hone : 1 + 2 * (-X' ^ 2) = -X ^ 3 * d := by
    rw [hd]
    linear_combination (-2) * hX'2 - hx - X ^ 2 * hXX'
  have hζ : -X ^ 2 * -X' ^ 2 = 1 := by linear_combination (X * X' + 1) * hXX'
  have hζ3 : (-X' ^ 2) ^ 3 = 1 := by
    linear_combination (-(X' ^ 4 + X' ^ 2 * X ^ 10 + X ^ 20)) * hX'10 -
      X ^ 6 * (X ^ 12 + 1) * h12 - h6
  -- the state sum as a Potts sum with three colours on the numbers of the darts
  have hvN : v ≤ 4 * n := by
    have h := (isCircleLabel_circleLabel D).numCircles_le_card
    rwa [Fintype.card_fin, ← numVerts_eq] at h
  have h0 : ((3 : ℕ) : K) ^ (4 * n - v) * d ^ (v + 1) * jonesAt x D o =
      (-1) ^ n * X ^ p * X' ^ (2 * m') * (d ^ D.loops * (X ^ a *
        ∑ y : Fin (4 * n) → Fin 3, ∏ c : D.Crossing,
          if y (circleLabel D (c, 0)) = y (circleLabel D (c, 2)) then
            (if D.checkerState (checker D) c = true then -X' ^ 2 else -X ^ 2)
          else 1)) := by
    have h := pow_mul_jonesAt_eq_sum_colouring D o hD (checker_rot_edge D) (checker_edge D) x
      (C := Fin 3) (by rw [Fintype.card_fin]; exact hd2) (isCircleLabel_circleLabel D)
    rwa [Fintype.card_fin, Fintype.card_fin, ← numVerts_eq] at h
  -- the Potts sum as the Gauss sum of the signed Laplacian
  have hL : taitLaplacian D = Matrix.of fun i j : Fin (4 * n) =>
      lapEntry (List.ofFn fun c : Fin n =>
        ((circleLabel D (c, 0) : ℕ), (circleLabel D (c, 2) : ℕ),
          !D.checkerState (checker D) c)) i j := by
    rw [taitLaplacian, taitEdges_eq]
  have hbt : (Finset.univ.filter fun c => (!D.checkerState (checker D) c) = true).card =
      (Finset.univ.filter fun c => D.checkerState (checker D) c = false).card :=
    congrArg Finset.card (Finset.filter_congr fun c _ => by
      cases D.checkerState (checker D) c <;> simp)
  have hbf : (Finset.univ.filter fun c => (!D.checkerState (checker D) c) = false).card =
      (Finset.univ.filter fun c => D.checkerState (checker D) c = true).card :=
    congrArg Finset.card (Finset.filter_congr fun c _ => by
      cases D.checkerState (checker D) c <;> simp)
  have hS : (∑ y : Fin (4 * n) → Fin 3, ∏ c : D.Crossing,
      if y (circleLabel D (c, 0)) = y (circleLabel D (c, 2)) then
        (if D.checkerState (checker D) c = true then -X' ^ 2 else -X ^ 2)
      else 1) =
      (-X ^ 2) ^ b * (-X' ^ 2) ^ a * ((if sgn then -1 else 1) * (1 + 2 * -X' ^ 2) ^ m) := by
    rw [← hG, Finset.mul_sum, hL, hb, ha, ← hbt, ← hbf]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← prod_ite_eq_pow_val_three hζ hζ3 (fun c : Fin n => circleLabel D (c, 0))
      (fun c => circleLabel D (c, 2)) (fun c => !D.checkerState (checker D) c) y]
    refine Finset.prod_congr rfl fun c _ => ?_
    cases D.checkerState (checker D) c <;> rfl
  -- the state sum times a power of `d` is a unit times a power of `d`
  have hsign : (-1 : K) ^ n * (-1) ^ a * (-1) ^ b = 1 := by
    rw [← hab, ← pow_add, ← pow_add]
    exact Even.neg_one_pow ⟨a + b, by ring⟩
  set sg : K := if sgn then -1 else 1 with hsg
  set e := p + 10 * m' + 11 * a + 2 * b + 3 * m with he
  clear_value d
  have hmain : d ^ (2 * (4 * n - v) + v + 1) * jonesAt x D o =
      sg * (-1) ^ m * X ^ e * d ^ (D.loops + m) := by
    have e1 : d ^ (2 * (4 * n - v) + v + 1) = ((3 : ℕ) : K) ^ (4 * n - v) * d ^ (v + 1) := by
      rw [← hd2, ← pow_mul, ← pow_add, add_assoc]
    rw [e1, h0, hS, hone, pow_mul X' 2 m', hX'10, he]
    linear_combination (sg * (-1) ^ m * X ^ (p + 10 * m' + 11 * a + 2 * b + 3 * m) *
      d ^ (D.loops + m)) * hsign
  -- integrality bounds the exponent
  have hXint : IsIntegral ℤ X := IsIntegral.of_pow (n := 12) (by norm_num) (h12 ▸ isIntegral_one)
  have hX'int : IsIntegral ℤ X' := by
    have h11 : X' = X ^ 11 := by linear_combination X ^ 11 * hXX' - X' * h12
    rw [h11]
    exact hXint.pow 11
  have hV : IsIntegral ℤ (jonesAt x D o) := isIntegral_jonesAt x hXint hX'int D o
  have hsg2 : sg * sg = 1 := by
    rw [hsg]
    split_ifs <;> ring
  have hsgint : IsIntegral ℤ sg := by
    rw [hsg]
    split_ifs
    · exact isIntegral_one.neg
    · exact isIntegral_one
  have hu : sg * (-1) ^ m * X ^ e * (sg * (-1) ^ m * X' ^ e) = 1 := by
    have h1 : (-1 : K) ^ m * (-1) ^ m = 1 := by
      rw [← mul_pow]
      norm_num
    have h2 : X ^ e * X' ^ e = 1 := by rw [← mul_pow, hXX', one_pow]
    linear_combination (X ^ e * X' ^ e * ((-1) ^ m * (-1) ^ m)) * hsg2 +
      (X ^ e * X' ^ e) * h1 + h2
  have hle : 2 * (4 * n - v) + v + 1 ≤ D.loops + m :=
    le_of_pow_mul_eq_of_isIntegral (q := 3) (by norm_num) hd2 hV hu
      ((hsgint.mul (isIntegral_one.neg.pow m)).mul (hX'int.pow e)) hmain
  refine ⟨by omega, ?_⟩
  have hd0 : d ≠ 0 := fun h0' => by
    rw [h0', zero_pow two_ne_zero] at hd2
    norm_num at hd2
  have hexp : D.loops + m =
      (2 * (4 * n - v) + v + 1) + (D.loops + m + v - (2 * (4 * n) + 1)) := by omega
  rw [hexp, pow_add (n := D.loops + m + v - (2 * (4 * n) + 1))] at hmain
  exact mul_left_cancel₀ (pow_ne_zero (2 * (4 * n - v) + v + 1) hd0)
    (by linear_combination hmain)

end LinkPoly
