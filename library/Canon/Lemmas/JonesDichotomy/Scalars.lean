/-
The scalar factors of the generic side of the Jones dichotomy: programs, field maps, non-vanishing.
-/
import Canon.Lemmas.Complexity.NumberField.Computable
import Canon.Lemmas.Complexity.PolyTime.NatDiv
import Canon.Lemmas.JonesDichotomy.NetworkPolynomial
import Canon.Lemmas.JonesDichotomy.SiteWordProgram

/-!
# The factors of the reduction on the generic side

The reduction of a counting problem to the values of the Jones polynomial away from the roots of
unity multiplies the answers of the oracle by monomials: the factor of the plat formula in the
normal form (`JonesRep.Generic.platScalar`), the factor of the inner interpolation
(`JonesDichotomy.innerScalar`) and the monomial of the network of a formula
(`JonesDichotomy.netScalar`).  This file shows that they are computed in polynomial time in a
number field, that maps of fields carry them to the factors of the image, and that the first and
the last do not vanish.

## Main statements

* `JonesDichotomy.fieldPolyTime_platScalar`, `JonesDichotomy.fieldPolyTime_innerScalar`,
  `JonesDichotomy.fieldPolyTime_netScalar`: the factors are computed in polynomial time, the
  numbers of strands and of variables and the point of the grid being given in unary.
* `JonesDichotomy.map_platScalar`, `JonesDichotomy.map_innerScalar`,
  `JonesDichotomy.map_netScalar`: a map of fields carries the factors at a point to the factors
  at its image.
* `JonesDichotomy.platScalar_ne_zero`, `JonesDichotomy.netScalar_ne_zero`: the factors do not
  vanish.
-/

namespace JonesDichotomy

open Complexity JonesApproximation JonesCounting JonesRep.Generic

variable {γ : Type} [PCode γ]

/-- The sum of two numbers computed in unary in polynomial time is computed in unary. -/
private theorem polyTime_unary_add {a b : γ → ℕ}
    (ha : PolyTime fun c => List.replicate (a c) ())
    (hb : PolyTime fun c => List.replicate (b c) ()) :
    PolyTime fun c => List.replicate (a c + b c) () :=
  (ha.append hb).congr fun _ => (List.replicate_add _ _ _).symm

/-- A fixed multiple of a number computed in unary in polynomial time is computed in unary. -/
private theorem polyTime_unary_const_mul (N : ℕ) {a : γ → ℕ}
    (ha : PolyTime fun c => List.replicate (a c) ()) :
    PolyTime fun c => List.replicate (N * a c) () :=
  PolyTime.unaryMul (polyTime_const (List.replicate N ())) ha

/-- The number of the letters of a sign of a word, in unary, from the word with its letters in
unary. -/
private theorem polyTime_unary_countP_unaryWord (s : Bool) {W : γ → List (ℕ × Bool)}
    (hW : PolyTime fun c => unaryWord (W c)) :
    PolyTime fun c => List.replicate ((W c).countP fun x => x.2 == s) () := by
  have hfilter : PolyTime fun c => (unaryWord (W c)).filter fun a => a.2 == s :=
    PolyTime.filter (p := fun (_ : γ) (a : List Unit × Bool) => a.2 == s)
      (PolyTime.of_bool (fun t : Bool => t == s) |>.comp (by fun_prop)) hW
  refine hfilter.length.congr fun c => ?_
  congr 1
  rw [unaryWord, List.filter_map, List.length_map, List.countP_eq_length_filter]
  rfl

variable {n : ℕ} {K : Type*} [Field K] [Algebra ℚ K]

/-- The factor of the plat formula is computed in polynomial time from half the number of strands
in unary and the word with its letters in unary. -/
theorem fieldPolyTime_platScalar (b : Module.Basis (Fin n) ℚ K) (z : K) {m : γ → ℕ}
    (hm : PolyTime fun c => List.replicate (m c) ()) {W : γ → List (ℕ × Bool)}
    (hW : PolyTime fun c => unaryWord (W c)) :
    FieldPolyTime b fun c => platScalar z (m c) (W c) := by
  have hT : PolyTime fun c => List.replicate ((W c).countP fun x => x.2) () :=
    (polyTime_unary_countP_unaryWord true hW).congr fun c => by
      congr 2
      funext x
      cases x.2 <;> rfl
  have hF : PolyTime fun c => List.replicate ((W c).countP fun x => !x.2) () :=
    (polyTime_unary_countP_unaryWord false hW).congr fun c => by
      congr 2
      funext x
      cases x.2 <;> rfl
  have hE : PolyTime fun c => List.replicate (phaseExponent 3 (m c) (W c)) () :=
    (polyTime_phaseExponentU 3 hm hW).congr fun c => phaseExponentU_unaryWord 3 _ _
  have hE2 : PolyTime fun c => List.replicate (phaseExponent 3 (m c) (W c) / 2) () :=
    PolyTime.unary_of_le (PolyTime.natDiv (PolyTime.of_unary hE) (polyTime_const 2)) hE
      fun _ => Nat.div_le_self _ _
  have hTF : PolyTime fun c => List.replicate
      (2 * ((W c).countP fun x => x.2) + 6 * ((W c).countP fun x => !x.2)) () :=
    polyTime_unary_add (polyTime_unary_const_mul 2 hT) (polyTime_unary_const_mul 6 hF)
  have hm1 : PolyTime fun c => List.replicate (m c - 1) () :=
    hm.tail.congr fun _ => List.tail_replicate
  exact ((((FieldPolyTime.const b (-1)).pow hT).mul ((FieldPolyTime.const b z).pow hE2)).mul
    ((FieldPolyTime.const b z⁻¹).pow hTF)).mul ((FieldPolyTime.const b (-z - z⁻¹)).pow hm1)

/-- The factor of the inner interpolation is computed in polynomial time from the site word and
the point in unary. -/
theorem fieldPolyTime_innerScalar (b : Module.Basis (Fin n) ℚ K) (z : K) {W : γ → List Site}
    (hW : PolyTime W) {k : γ → Fin 4 → ℕ}
    (hk : ∀ v, PolyTime fun c => List.replicate (k c v) ()) :
    FieldPolyTime b fun c => innerScalar z (k c) (W c) := by
  have hwrong : PolyTime fun c => List.replicate (wrongCount (realNat (k c) (W c))) () :=
    polyTime_wrongCount (polyTime_realNat hW hk)
  have hexp : PolyTime fun c => List.replicate
      (8 * swapCount (W c) + 12 * turnCount (k c) (W c)) () :=
    polyTime_unary_add (polyTime_unary_const_mul 8 (polyTime_swapCount hW))
      (polyTime_unary_const_mul 12 (polyTime_turnCount hW hk))
  exact ((FieldPolyTime.const b (-z ^ 2)).pow hwrong).mul ((FieldPolyTime.const b z⁻¹).pow hexp)

/-- The monomial of the network of a formula is computed in polynomial time. -/
theorem fieldPolyTime_netScalar (b : Module.Basis (Fin n) ℚ K) (δ : K) {V : γ → ℕ}
    {Φ : γ → CNF} (hV : PolyTime fun c => List.replicate (V c) ()) (hΦ : PolyTime Φ) :
    FieldPolyTime b fun c => netScalar δ (V c) (Φ c) := by
  have hC : PolyTime fun c => List.replicate (Φ c).length () := hΦ.length
  have hfl : PolyTime fun c => (Φ c).flatten := PolyTime.flatten hΦ
  have hL : PolyTime fun c => List.replicate (Φ c).flatten.length () := hfl.length
  have hP : PolyTime fun c => List.replicate ((Φ c).flatten.filter fun l => l.2).length () :=
    (PolyTime.filter (p := fun (_ : γ) (l : ℕ × Bool) => l.2) (by fun_prop) hfl).length
  have hN : PolyTime fun c => List.replicate ((Φ c).flatten.filter fun l => !l.2).length () :=
    (PolyTime.filter (p := fun (_ : γ) (l : ℕ × Bool) => !l.2)
      (PolyTime.bnot (by fun_prop)) hfl).length
  have h₁ := polyTime_unary_add hP hC
  have h₂ := polyTime_unary_add hV hC
  have h₃ := polyTime_unary_add (polyTime_unary_add (polyTime_unary_add (polyTime_unary_add
    (polyTime_unary_const_mul 4 hV) (polyTime_unary_const_mul 8 hN))
    (polyTime_unary_const_mul 20 hP)) (polyTime_unary_const_mul 4 hL))
    (polyTime_unary_const_mul 4 hC)
  exact ((((FieldPolyTime.const b (-1)).pow h₁).mul
    ((FieldPolyTime.const b (δ ^ 2 - 1)).pow h₂)).mul
    ((FieldPolyTime.const b (1 - (δ ^ 2 - 1)⁻¹)).pow hL)).mul ((FieldPolyTime.const b δ⁻¹).pow h₃)

/-- A map of fields carries the factor of the plat formula to that of the
image. -/
theorem map_platScalar {K L : Type*} [Field K] [Field L] (φ : K →+* L) (z : K) (m : ℕ)
    (W : List (ℕ × Bool)) : φ (platScalar z m W) = platScalar (φ z) m W := by
  simp only [platScalar, map_mul, map_pow, map_neg, map_one, map_sub, map_inv₀]

/-- A map of fields carries the factor of the inner interpolation to that of the image. -/
theorem map_innerScalar {K L : Type*} [Field K] [Field L] (φ : K →+* L) (z : K)
    (k : Fin 4 → ℕ) (W : List Site) : φ (innerScalar z k W) = innerScalar (φ z) k W := by
  simp only [innerScalar, map_mul, map_pow, map_neg, map_inv₀]

/-- A map of fields carries the monomial of a network to that of the image. -/
theorem map_netScalar {K L : Type*} [Field K] [Field L] (φ : K →+* L) (δ : K) (V : ℕ)
    (Φ : CNF) : φ (netScalar δ V Φ) = netScalar (φ δ) V Φ := by
  simp only [netScalar, map_mul, map_pow, map_neg, map_one, map_sub, map_inv₀]

/-- The factor of the plat formula does not vanish when `z ≠ 0` and
`z² ≠ -1`. -/
theorem platScalar_ne_zero {K : Type*} [Field K] {z : K} (hz0 : z ≠ 0) (hz : z ^ 2 ≠ -1)
    (m : ℕ) (W : List (ℕ × Bool)) : platScalar z m W ≠ 0 := by
  have hδ : -z - z⁻¹ ≠ 0 := by
    intro h
    apply hz
    have h' : (-z - z⁻¹) * z = 0 := by rw [h, zero_mul]
    rw [sub_mul, inv_mul_cancel₀ hz0] at h'
    linear_combination -h'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (pow_ne_zero _ hz0)) (pow_ne_zero _ (inv_ne_zero hz0))) (pow_ne_zero _ hδ)

/-- The monomial of a network does not vanish when `δ`, `δ² - 1` and `δ² - 2`
do not. -/
theorem netScalar_ne_zero {K : Type*} [Field K] {δ : K} (h0 : δ ≠ 0) (h1 : δ ^ 2 - 1 ≠ 0)
    (h2 : δ ^ 2 - 2 ≠ 0) (V : ℕ) (Φ : CNF) : netScalar δ V Φ ≠ 0 := by
  have hκ : 1 - (δ ^ 2 - 1)⁻¹ ≠ 0 := by
    intro h
    apply h2
    have h' : (1 - (δ ^ 2 - 1)⁻¹) * (δ ^ 2 - 1) = 0 := by rw [h, zero_mul]
    rw [sub_mul, inv_mul_cancel₀ h1] at h'
    linear_combination h'
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
    (pow_ne_zero _ h1)) (pow_ne_zero _ hκ)) (pow_ne_zero _ (inv_ne_zero h0))

end JonesDichotomy
