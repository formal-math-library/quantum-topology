import Canon.KacMoody.EnvelopingIdempotented
import Canon.Lemmas.QuantumGroup.Idempotented
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemmas on the enveloping algebra of a Kac–Moody algebra and its integral forms

For the positive part `KacMoody.EnvelopingPos` and its integral form `KacMoody.U1Plus`: the
universal property, the Serre sums for small numbers of factors and in degenerate cases, the
homomorphisms to polynomials in one variable that kill all generators but one, the ring of
divided-power polynomials, and the resulting description of the elements of the integral form
that are polynomials in one generator.

For the integral idempotented form `KacMoody.U1`: the laws of a category, the relations between
products of divided powers, the evaluation maps given by weight representations
(`KacMoody.U1.exists_eval`), the trivial representation at the weight `0`, and the ladder
modules in rank one.
-/

universe u

open Polynomial

namespace KacMoody

variable {I : Type u}

section serreSum

variable {A B : Type*} [Ring A] [Algebra ℚ A] [Ring B] [Algebra ℚ B]

/-- Algebra homomorphisms commute with the divided powers. -/
theorem map_dividedPower (f : A →ₐ[ℚ] B) (x : A) (r : ℕ) :
    f (dividedPowerB x r) = dividedPowerB (f x) r := by
  simp [dividedPowerB]

/-- The divided power with exponent `0` is `1`. -/
@[simp]
theorem dividedPower_zero (x : A) : dividedPowerB x 0 = 1 := by
  simp [dividedPowerB]

/-- The divided power with exponent `1` is the element itself. -/
@[simp]
theorem dividedPower_one (x : A) : dividedPowerB x 1 = x := by
  simp [dividedPowerB]

/-- The divided powers of `0` with positive exponent vanish. -/
theorem zero_dividedPower {r : ℕ} (hr : r ≠ 0) : dividedPowerB (0 : A) r = 0 := by
  simp [dividedPowerB, zero_pow hr]

/-- The product of two divided powers of an element is a binomial multiple of a divided
power. -/
theorem dividedPower_mul_dividedPower (x : A) (r s : ℕ) :
    dividedPowerB x r * dividedPowerB x s = ((r + s).choose r : ℚ) • dividedPowerB x (r + s) := by
  rw [dividedPowerB, dividedPowerB, dividedPowerB, smul_mul_smul_comm, ← pow_add, smul_smul]
  congr 1
  have hr : (r.factorial : ℚ) ≠ 0 := by positivity
  have hs : (s.factorial : ℚ) ≠ 0 := by positivity
  have hc : ((r + s).choose s : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_left s r)).ne'
  rw [Nat.choose_symm_add, ← Nat.add_choose_mul_factorial_mul_factorial r s]
  push_cast
  field_simp

/-- Algebra homomorphisms commute with the Serre sums. -/
theorem map_serreSum (f : A →ₐ[ℚ] B) (x y : A) (n : ℕ) :
    f (serreSum x y n) = serreSum (f x) (f y) n := by
  simp [serreSum, map_sum, map_smul, map_dividedPower]

/-- The Serre sum with one factor `x` is the commutator `y * x - x * y`. -/
theorem serreSum_one (x y : A) : serreSum x y 1 = y * x - x * y := by
  simp [serreSum, Finset.Nat.antidiagonal_succ]
  abel

/-- Twice the Serre sum with two factors `x` is `y x² - 2 x y x + x² y`. -/
theorem two_smul_serreSum_two (x y : A) :
    (2 : ℚ) • serreSum x y 2 = y * x ^ 2 - (2 : ℚ) • (x * y * x) + x ^ 2 * y := by
  simp [serreSum, dividedPowerB, Finset.Nat.antidiagonal_succ, smul_add, smul_smul,
    Nat.factorial]
  abel

/-- Six times the Serre sum with three factors `x` is `y x³ - 3 x y x² + 3 x² y x - x³ y`. -/
theorem six_smul_serreSum_three (x y : A) :
    (6 : ℚ) • serreSum x y 3 =
      y * x ^ 3 - (3 : ℚ) • (x * y * x ^ 2) + (3 : ℚ) • (x ^ 2 * y * x) - x ^ 3 * y := by
  simp [serreSum, dividedPowerB, Finset.Nat.antidiagonal_succ, smul_add, smul_smul,
    Nat.factorial]
  norm_num
  abel

/-- The Serre relation with one factor `x` says that `x` and `y` commute. -/
theorem serreSum_one_eq_zero_iff (x y : A) : serreSum x y 1 = 0 ↔ x * y = y * x := by
  rw [serreSum_one, sub_eq_zero, eq_comm]

/-- The Serre relation with two factors `x` says that `x² y - 2 x y x + y x² = 0`. -/
theorem serreSum_two_eq_zero_iff (x y : A) :
    serreSum x y 2 = 0 ↔ x ^ 2 * y - (2 : ℚ) • (x * y * x) + y * x ^ 2 = 0 := by
  rw [← (IsUnit.mk0 (2 : ℚ) two_ne_zero).smul_eq_zero, two_smul_serreSum_two]
  constructor <;> intro h <;> rw [← h] <;> abel

/-- The Serre relation with three factors `x` says that
`x³ y - 3 x² y x + 3 x y x² - y x³ = 0`. -/
theorem serreSum_three_eq_zero_iff (x y : A) :
    serreSum x y 3 = 0 ↔
      x ^ 3 * y - (3 : ℚ) • (x ^ 2 * y * x) + (3 : ℚ) • (x * y * x ^ 2) - y * x ^ 3 = 0 := by
  rw [← (IsUnit.mk0 (6 : ℚ) (by norm_num)).smul_eq_zero, six_smul_serreSum_three,
    ← neg_eq_zero]
  constructor <;> intro h <;> rw [← h] <;> abel

/-- The Serre sums of `x` and `0` vanish. -/
theorem serreSum_zero_right (x : A) (n : ℕ) : serreSum x 0 n = 0 := by
  simp [serreSum]

/-- The Serre sums of `0` and `y` with at least one factor `0` vanish. -/
theorem serreSum_zero_left (y : A) {n : ℕ} (hn : n ≠ 0) : serreSum 0 y n = 0 := by
  unfold serreSum
  apply Finset.sum_eq_zero
  rintro ⟨r, s⟩ hp
  replace hp : r + s = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  dsimp only
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hs : s ≠ 0 := by omega
    simp [zero_dividedPower hs]
  · simp [zero_dividedPower hr.ne']

/-- If `x * x = 0` and `x * y * x = 0`, the Serre sums of `x` and `y` with at least two factors
`x` vanish. -/
theorem serreSum_eq_zero_of_mul_self (x y : A) (hx : x * x = 0) (hxy : x * y * x = 0) {n : ℕ}
    (hn : 2 ≤ n) : serreSum x y n = 0 := by
  unfold serreSum
  apply Finset.sum_eq_zero
  rintro ⟨r, s⟩ hp
  replace hp : r + s = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  dsimp only
  have hpow : ∀ m, 2 ≤ m → dividedPowerB x m = 0 := fun m hm => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [dividedPowerB, pow_add, pow_two, hx, zero_mul, smul_zero]
  by_cases hr : 2 ≤ r
  · simp [hpow r hr]
  by_cases hs : 2 ≤ s
  · simp [hpow s hs]
  have hr1 : r = 1 := by omega
  have hs1 : s = 1 := by omega
  subst hr1 hs1
  simp [hxy]

end serreSum

namespace EnvelopingPos

variable (a : Matrix I I ℤ)

/-- Every element of `EnvelopingPos a` is the class of a noncommutative polynomial in the
generators. -/
theorem mk_surjective : Function.Surjective (mk a) :=
  RingQuot.mkAlgHom_surjective ℚ (Rel a)

/-- The class of a free generator is the generator `e a i`. -/
@[simp]
theorem mk_ι (i : I) : mk a (FreeAlgebra.ι ℚ i) = e a i := rfl

/-- The Serre relations hold in `EnvelopingPos a`. -/
theorem serre {i j : I} (h : i ≠ j) :
    serreSum (e a i) (e a j) ((-a i j).toNat + 1) = 0 := by
  rw [← mk_ι, ← mk_ι, ← map_serreSum]
  exact (RingQuot.mkAlgHom_rel ℚ (s := Rel a) ⟨i, j, h, rfl, rfl⟩).trans (map_zero _)

variable {a} {A : Type*} [Ring A] [Algebra ℚ A]

/-- The homomorphism out of `EnvelopingPos a` given by a family of elements of an algebra over
`ℚ` that satisfies the Serre relations. -/
noncomputable def lift (x : I → A)
    (hx : ∀ i j, i ≠ j → serreSum (x i) (x j) ((-a i j).toNat + 1) = 0) :
    EnvelopingPos a →ₐ[ℚ] A :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ x, by
    rintro p q ⟨i, j, h, rfl, rfl⟩
    rw [map_serreSum, map_zero]
    simpa using hx i j h⟩

/-- The homomorphism `lift x hx` sends the generator `e a i` to `x i`. -/
@[simp]
theorem lift_e (x : I → A) (hx) (i : I) : lift (a := a) x hx (e a i) = x i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ _).trans (FreeAlgebra.lift_ι_apply x i)

/-- Two homomorphisms out of `EnvelopingPos a` that agree on the generators are equal. -/
theorem hom_ext {f g : EnvelopingPos a →ₐ[ℚ] A} (h : ∀ i, f (e a i) = g (e a i)) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext i
  exact h i

variable (a)

/-- The homomorphism to `ℚ` sending every generator to `0`. -/
noncomputable def aug : EnvelopingPos a →ₐ[ℚ] ℚ :=
  lift (fun _ => 0) fun _ _ _ => serreSum_zero_right _ _

/-- The homomorphism `aug a` kills the generators. -/
@[simp]
theorem aug_e (i : I) : aug a (e a i) = 0 := lift_e _ _ i

/-- The homomorphism to the polynomials in one variable sending the generator `e a i` to the
variable and all other generators to `0`. -/
noncomputable def coord [DecidableEq I] (i : I) : EnvelopingPos a →ₐ[ℚ] ℚ[X] :=
  lift (fun k => if k = i then X else 0) (by
    intro k l hkl
    by_cases hl : l = i
    · have hk : k ≠ i := fun h => hkl (h.trans hl.symm)
      simp only [if_neg hk]
      exact serreSum_zero_left _ (Nat.succ_ne_zero _)
    · simp only [if_neg hl]
      exact serreSum_zero_right _ _)

/-- The homomorphism `coord a i` sends `e a i` to the variable. -/
@[simp]
theorem coord_e_self [DecidableEq I] (i : I) : coord a i (e a i) = X := by
  simp [coord]

/-- The homomorphism `coord a i` kills the generators other than `e a i`. -/
theorem coord_e_of_ne [DecidableEq I] {i k : I} (h : k ≠ i) : coord a i (e a k) = 0 := by
  simp [coord, h]

/-- A polynomial in the generator `e a i` is sent back to itself by `coord a i`. -/
theorem coord_aeval [DecidableEq I] (i : I) (p : ℚ[X]) : coord a i (aeval (e a i) p) = p := by
  rw [← aeval_algHom_apply, coord_e_self, aeval_X_left_apply]

/-- The generators of `EnvelopingPos a` are pairwise different. -/
theorem e_injective : Function.Injective (e a) := by
  classical
  intro i j h
  by_contra hij
  have h1 := congrArg (coord a i) h
  rw [coord_e_self, coord_e_of_ne a (Ne.symm hij)] at h1
  exact X_ne_zero h1

/-- If both `a i j` and `a j i` are negative, the generators `e a i` and `e a j` do not commute:
the strictly upper triangular matrix units of size three satisfy the Serre relations. -/
theorem e_mul_e_ne {i j : I} (hij : i ≠ j) (h1 : a i j < 0) (h2 : a j i < 0) :
    e a i * e a j ≠ e a j * e a i := by
  classical
  let x : I → Matrix (Fin 3) (Fin 3) ℚ := fun k =>
    if k = i then Matrix.single 0 1 1 else if k = j then Matrix.single 1 2 1 else 0
  have hxi : x i = Matrix.single 0 1 1 := if_pos rfl
  have hxj : x j = Matrix.single 1 2 1 := by simp [x, hij.symm]
  have hx0 : ∀ k, k ≠ i → k ≠ j → x k = 0 := fun k hk hk' => by simp [x, hk, hk']
  have hx : ∀ k l, k ≠ l → serreSum (x k) (x l) ((-a k l).toNat + 1) = 0 := by
    intro k l hkl
    by_cases hk : k = i
    · subst hk
      by_cases hl : l = j
      · subst hl
        rw [hxi, hxj]
        refine serreSum_eq_zero_of_mul_self _ _ ?_ ?_ (by omega)
        · exact Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
        · rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)]
      · rw [hx0 l (Ne.symm hkl) hl]
        exact serreSum_zero_right _ _
    · by_cases hk' : k = j
      · subst hk'
        by_cases hl : l = i
        · subst hl
          rw [hxi, hxj]
          refine serreSum_eq_zero_of_mul_self _ _ ?_ ?_ (by omega)
          · exact Matrix.single_mul_single_of_ne _ _ _ _ (by decide) _
          · rw [Matrix.single_mul_single_of_ne _ _ _ _ (by decide), zero_mul]
        · rw [hx0 l hl (Ne.symm hkl)]
          exact serreSum_zero_right _ _
      · rw [hx0 k hk hk']
        exact serreSum_zero_left _ (Nat.succ_ne_zero _)
  intro h
  have h3 := congrArg (lift x hx) h
  simp only [map_mul, lift_e, hxi, hxj] at h3
  rw [Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne _ _ _ _ (by decide)] at h3
  have h4 := congrFun (congrFun h3 0) 2
  simp at h4

end EnvelopingPos

/-- The ring of divided-power polynomials: the polynomials `∑ c_n X ^ n` over `ℚ` with `n! c_n`
an integer for all `n`. -/
def divPowPolys : Subalgebra ℤ ℚ[X] where
  carrier := {p | ∀ n : ℕ, (n.factorial : ℚ) * p.coeff n ∈ (Int.castRingHom ℚ).range}
  mul_mem' := by
    intro p q hp hq n
    rw [coeff_mul, Finset.mul_sum]
    refine Subring.sum_mem _ fun ij hij => ?_
    obtain ⟨i, j⟩ := ij
    replace hij : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    dsimp only
    subst hij
    have h : ((i + j).factorial : ℚ) * (p.coeff i * q.coeff j) =
        ((i + j).choose j : ℚ) * ((i.factorial : ℚ) * p.coeff i) *
          ((j.factorial : ℚ) * q.coeff j) := by
      rw [← Nat.add_choose_mul_factorial_mul_factorial i j]
      push_cast
      ring
    rw [h]
    exact Subring.mul_mem _ (Subring.mul_mem _ (natCast_mem _ _) (hp i)) (hq j)
  add_mem' := by
    intro p q hp hq n
    rw [coeff_add, mul_add]
    exact Subring.add_mem _ (hp n) (hq n)
  algebraMap_mem' := by
    intro z n
    rw [eq_intCast, ← C_eq_intCast, coeff_C]
    split_ifs
    · exact Subring.mul_mem _ (natCast_mem _ _) (intCast_mem _ _)
    · rw [mul_zero]
      exact Subring.zero_mem _

/-- A polynomial is a divided-power polynomial if and only if `n!` times its `n`-th coefficient
is an integer for all `n`. -/
theorem mem_divPowPolys {p : ℚ[X]} :
    p ∈ divPowPolys ↔ ∀ n : ℕ, ∃ z : ℤ, (n.factorial : ℚ) * p.coeff n = z :=
  forall_congr' fun _ => ⟨fun ⟨z, hz⟩ => ⟨z, hz.symm⟩, fun ⟨z, hz⟩ => ⟨z, hz.symm⟩⟩

/-- The divided powers of the variable are divided-power polynomials. -/
theorem dividedPower_X_mem_divPowPolys (r : ℕ) :
    dividedPowerB (X : ℚ[X]) r ∈ divPowPolys := by
  intro n
  rw [dividedPowerB, coeff_smul, coeff_X_pow, smul_eq_mul]
  split_ifs with h
  · subst h
    rw [mul_one, mul_inv_cancel₀ (by positivity)]
    exact Subring.one_mem _
  · rw [mul_zero, mul_zero]
    exact Subring.zero_mem _

namespace U1Plus

variable (a : Matrix I I ℤ)

/-- The homomorphism `coord a i` sends the integral form into the divided-power polynomials. -/
theorem coord_mem [DecidableEq I] (i : I) {x : EnvelopingPos a} (hx : x ∈ U1Plus a) :
    EnvelopingPos.coord a i x ∈ divPowPolys := by
  have h : U1Plus a ≤ divPowPolys.comap ((EnvelopingPos.coord a i).restrictScalars ℤ) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨k, r, rfl⟩
    change EnvelopingPos.coord a i _ ∈ divPowPolys
    rw [map_dividedPower]
    by_cases hk : k = i
    · subst hk
      rw [EnvelopingPos.coord_e_self]
      exact dividedPower_X_mem_divPowPolys r
    · rw [EnvelopingPos.coord_e_of_ne a hk]
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [dividedPower_zero]
        exact one_mem _
      · rw [zero_dividedPower hr.ne']
        exact zero_mem _
  exact h hx

/-- A divided-power polynomial in a generator lies in the integral form. -/
theorem aeval_mem (i : I) {p : ℚ[X]} (hp : p ∈ divPowPolys) :
    aeval (EnvelopingPos.e a i) p ∈ U1Plus a := by
  rw [aeval_eq_sum_range]
  refine Subalgebra.sum_mem _ fun n _ => ?_
  obtain ⟨z, hz⟩ := hp n
  have hn : (n.factorial : ℚ) ≠ 0 := by positivity
  have h : p.coeff n • EnvelopingPos.e a i ^ n =
      z • dividedPowerB (EnvelopingPos.e a i) n := by
    rw [dividedPowerB, ← Int.cast_smul_eq_zsmul ℚ z, smul_smul]
    congr 1
    rw [← eq_intCast (Int.castRingHom ℚ) z, hz]
    field_simp
  rw [h]
  exact (U1Plus a).smul_mem (divPow a i n).2 z

/-- A polynomial in one generator lies in the integral form if and only if it is a
divided-power polynomial. -/
theorem aeval_mem_iff (i : I) (p : ℚ[X]) :
    aeval (EnvelopingPos.e a i) p ∈ U1Plus a ↔ p ∈ divPowPolys := by
  classical
  refine ⟨fun h => ?_, aeval_mem a i⟩
  simpa [EnvelopingPos.coord_aeval] using coord_mem a i h

/-- The value of a divided power in `EnvelopingPos a`. -/
theorem coe_divPow (i : I) (r : ℕ) :
    (divPow a i r : EnvelopingPos a) = dividedPowerB (EnvelopingPos.e a i) r := rfl

/-- The product of two divided powers of a generator is a binomial multiple of a divided
power. -/
theorem divPow_mul_divPow (i : I) (r s : ℕ) :
    divPow a i r * divPow a i s = ((r + s).choose r : ℤ) • divPow a i (r + s) := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, Subalgebra.coe_smul, coe_divPow, coe_divPow, coe_divPow,
    dividedPower_mul_dividedPower, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast]

/-- The integral form spans `EnvelopingPos a` over `ℚ`. -/
theorem span_eq_top : Submodule.span ℚ (U1Plus a : Set (EnvelopingPos a)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨p, rfl⟩ := EnvelopingPos.mk_surjective a x
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem _))
  | grade1 i =>
    refine Submodule.subset_span ?_
    have h := (divPow a i 1).2
    rwa [coe_divPow, dividedPower_one] at h
  | mul p q hp hq =>
    rw [map_mul]
    have h := Submodule.mul_mem_mul hp hq
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨y, hy, z, hz, rfl⟩
    exact mul_mem hy hz
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq

/-- The homomorphism `aug a` takes integral values on the integral form. -/
theorem aug_mem {x : EnvelopingPos a} (hx : x ∈ U1Plus a) :
    EnvelopingPos.aug a x ∈ (Int.castRingHom ℚ).range := by
  change x ∈ Algebra.adjoin ℤ _ at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, r, rfl⟩ := hx
    rw [map_dividedPower, EnvelopingPos.aug_e]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [dividedPower_zero]
      exact Subring.one_mem _
    · rw [zero_dividedPower hr.ne']
      exact Subring.zero_mem _
  | algebraMap z =>
    rw [eq_intCast, map_intCast]
    exact intCast_mem _ _
  | add x y _ _ hx hy =>
    rw [map_add]
    exact Subring.add_mem _ hx hy
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact Subring.mul_mem _ hx hy

end U1Plus

end KacMoody

/-! ### The integral idempotented form -/

namespace KacMoody

open QuantumGroup.UdotOver (wt word wtSpan)

open QuantumGroup.Udot (wtDiv)

namespace U1

variable {I : Type*} {X : Type*} [AddCommGroup X] (α : I → X) (h : I → X →+ ℤ)

/-- Every element of `U 1_lam` is the class of an element of the free algebra. -/
theorem mkFrom_surjective (lam : X) : Function.Surjective (mkFrom α h lam) :=
  Submodule.mkQ_surjective _

/-- The class of an element of the free algebra vanishes exactly when the element lies in the
left ideal of relations. -/
theorem mkFrom_eq_zero_iff (lam : X) (a : FreeAlgebra ℚ (ℤˣ × I)) :
    mkFrom α h lam a = 0 ↔ a ∈ relIdeal α h lam :=
  Submodule.Quotient.mk_eq_zero _

/-- The class map is linear over `ℚ`. -/
theorem mkFrom_smul (lam : X) (c : ℚ) (a : FreeAlgebra ℚ (ℤˣ × I)) :
    mkFrom α h lam (c • a) = c • mkFrom α h lam a := by
  rw [← algebraMap_smul (FreeAlgebra ℚ (ℤˣ × I)) c a, map_smul, algebraMap_smul]

/-- A relation on elements of left weight `lam` has class zero in `U 1_lam`. -/
theorem mkFrom_eq_zero_of_mem_rels (lam : X) {r : FreeAlgebra ℚ (ℤˣ × I)}
    (hr : r ∈ rels α h lam) : mkFrom α h lam r = 0 := by
  rw [mkFrom_eq_zero_iff]
  refine Submodule.subset_span ⟨[], r, ?_, ?_⟩
  · simpa [wt] using hr
  · simp [word]

/-- The underlying element of the identity. -/
theorem coe_one (lam : X) : (one α h lam).1 = mkFrom α h lam 1 :=
  rfl

/-- The underlying element of a product of divided powers. -/
theorem coe_divWord (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + wtDiv α w = mu) :
    (divWord α h w lam mu hw).1 = mkFrom α h lam (divWordFree w) :=
  rfl

/-- The underlying element of a composition. -/
theorem coe_comp (lam mu nu : X) (x : Hom α h mu nu) (y : Hom α h lam mu) :
    (comp α h lam mu nu x y).1 = mulFrom α h lam mu y.1 (homSubgroup_le α h lam mu y.2) x.1 :=
  rfl

/-- Two morphisms with the same underlying element are equal. -/
theorem hom_ext {lam mu : X} {x y : Hom α h lam mu} (hxy : x.1 = y.1) : x = y :=
  Subtype.ext hxy

/-- The underlying element of a sum. -/
theorem coe_add {lam mu : X} (x y : Hom α h lam mu) : (x + y).1 = x.1 + y.1 :=
  rfl

/-- The underlying element of a difference. -/
theorem coe_sub {lam mu : X} (x y : Hom α h lam mu) : (x - y).1 = x.1 - y.1 :=
  rfl

/-- The underlying element of an integer multiple. -/
theorem coe_zsmul {lam mu : X} (n : ℤ) (x : Hom α h lam mu) : (n • x).1 = n • x.1 :=
  rfl

/-- The underlying element of zero. -/
theorem coe_zero {lam mu : X} : (0 : Hom α h lam mu).1 = 0 :=
  rfl

/-- The identity is a left unit. -/
theorem one_comp (lam mu : X) (x : Hom α h lam mu) : comp α h lam mu mu (one α h mu) x = x := by
  apply hom_ext
  rw [coe_comp, coe_one, mulFrom_mkFrom, one_smul]

/-- The identity is a right unit. -/
theorem comp_one (lam mu : X) (x : Hom α h lam mu) : comp α h lam lam mu x (one α h lam) = x := by
  apply hom_ext
  obtain ⟨a, ha⟩ := mkFrom_surjective α h lam x.1
  rw [coe_comp, ← ha, mulFrom_mkFrom, coe_one, smul_mkFrom, mul_one]

/-- The composition is associative. -/
theorem comp_assoc (lam mu nu ξ : X) (x : Hom α h nu ξ) (y : Hom α h mu nu)
    (z : Hom α h lam mu) :
    comp α h lam mu ξ (comp α h mu nu ξ x y) z =
      comp α h lam nu ξ x (comp α h lam mu nu y z) := by
  apply hom_ext
  obtain ⟨a, ha⟩ := mkFrom_surjective α h nu x.1
  rw [coe_comp, coe_comp, coe_comp, ← ha, mulFrom_mkFrom, mulFrom_mkFrom, map_smul, coe_comp]

/-- The composition of two products of divided powers is the product of divided powers of the
concatenated sequence. -/
theorem comp_divWord (lam mu nu : X) (u v : List (ℤˣ × I × ℕ)) (hu : mu + wtDiv α u = nu)
    (hv : lam + wtDiv α v = mu) (huv : lam + wtDiv α (u ++ v) = nu) :
    comp α h lam mu nu (divWord α h u mu nu hu) (divWord α h v lam mu hv) =
      divWord α h (u ++ v) lam nu huv := by
  apply hom_ext
  exact (mulFrom_mkFrom α h lam mu _ _ (divWordFree u)).trans
    ((smul_mkFrom α h lam _ _).trans
      (congrArg (mkFrom α h lam) (divWordFree_append u v).symm))

/-- The empty product of divided powers is the identity. -/
theorem divWord_nil (lam : X) (hw : lam + wtDiv α ([] : List (ℤˣ × I × ℕ)) = lam) :
    divWord α h [] lam lam hw = one α h lam := by
  apply hom_ext
  rw [coe_divWord, coe_one]
  simp [divWordFree]

/-- The products of divided powers generate the group of morphisms. -/
theorem closure_divWord (lam mu : X) :
    AddSubgroup.closure {x : Hom α h lam mu | ∃ (w : List (ℤˣ × I × ℕ))
      (hw : lam + wtDiv α w = mu), x = divWord α h w lam mu hw} = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  change x ∈ AddSubgroup.closure _ at hx
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    exact AddSubgroup.subset_closure ⟨w, hw, rfl⟩
  | zero => exact zero_mem _
  | add x y hx hy hx' hy' => exact add_mem hx' hy'
  | neg x hx hx' => exact neg_mem hx'

/-- A letter with exponent `0` may be dropped from a product of divided powers. -/
theorem divWord_cons_zero (e : ℤˣ) (i : I) (w : List (ℤˣ × I × ℕ)) (lam mu : X)
    (hw : lam + wtDiv α ((e, i, 0) :: w) = mu) (hw' : lam + wtDiv α w = mu) :
    divWord α h ((e, i, 0) :: w) lam mu hw = divWord α h w lam mu hw' := by
  apply hom_ext
  rw [coe_divWord, coe_divWord]
  simp [divWordFree]

/-- The relation `(e_i f_i - f_i e_i) 1_λ = ⟨h_i, λ⟩ 1_λ`. -/
theorem commutator_relation (i : I) (lam : X)
    (hw : lam + wtDiv α [((1 : ℤˣ), i, 1), (-1, i, 1)] = lam)
    (hw' : lam + wtDiv α [((-1 : ℤˣ), i, 1), (1, i, 1)] = lam) :
    divWord α h [(1, i, 1), (-1, i, 1)] lam lam hw -
        divWord α h [(-1, i, 1), (1, i, 1)] lam lam hw' = h i lam • one α h lam := by
  apply hom_ext
  have hr := mkFrom_eq_zero_of_mem_rels α h lam
    (r := FreeAlgebra.ι ℚ (1, i) * FreeAlgebra.ι ℚ (-1, i) -
      FreeAlgebra.ι ℚ (-1, i) * FreeAlgebra.ι ℚ (1, i) -
      algebraMap ℚ (FreeAlgebra ℚ (ℤˣ × I)) (h i lam)) (Or.inl (Or.inl ⟨i, rfl⟩))
  rw [map_sub, sub_eq_zero, Algebra.algebraMap_eq_smul_one, mkFrom_smul,
    Int.cast_smul_eq_zsmul] at hr
  rw [coe_sub, coe_divWord, coe_divWord, coe_zsmul, coe_one, ← map_sub, ← hr]
  simp [divWordFree]

/-- The relation `e_i f_j 1_λ = f_j e_i 1_λ` for `i ≠ j`. -/
theorem commutator_relation_of_ne {i j : I} (hij : i ≠ j) (lam mu : X)
    (hw : lam + wtDiv α [((1 : ℤˣ), i, 1), (-1, j, 1)] = mu)
    (hw' : lam + wtDiv α [((-1 : ℤˣ), j, 1), (1, i, 1)] = mu) :
    divWord α h [(1, i, 1), (-1, j, 1)] lam mu hw =
      divWord α h [(-1, j, 1), (1, i, 1)] lam mu hw' := by
  apply hom_ext
  have hr := mkFrom_eq_zero_of_mem_rels α h lam
    (r := FreeAlgebra.ι ℚ (1, i) * FreeAlgebra.ι ℚ (-1, j) -
      FreeAlgebra.ι ℚ (-1, j) * FreeAlgebra.ι ℚ (1, i)) (Or.inl (Or.inr ⟨i, j, hij, rfl⟩))
  rw [map_sub, sub_eq_zero] at hr
  rw [coe_divWord, coe_divWord]
  simpa [divWordFree] using hr

/-- The class of a Serre sum vanishes. -/
theorem mkFrom_serreSum (e : ℤˣ) {i j : I} (hij : i ≠ j) (lam : X) :
    mkFrom α h lam (serreSum (FreeAlgebra.ι ℚ (e, i)) (FreeAlgebra.ι ℚ (e, j))
      ((-h i (α j)).toNat + 1)) = 0 :=
  mkFrom_eq_zero_of_mem_rels α h lam (Or.inr ⟨e, i, j, hij, rfl⟩)

/-- The Serre relation for `h i (α j) = 0`: the two generators commute. -/
theorem serre_relation_zero (e : ℤˣ) {i j : I} (hij : i ≠ j) (ha : h i (α j) = 0) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, 1), (e, j, 1)] = mu)
    (hw' : lam + wtDiv α [(e, j, 1), (e, i, 1)] = mu) :
    divWord α h [(e, i, 1), (e, j, 1)] lam mu hw =
      divWord α h [(e, j, 1), (e, i, 1)] lam mu hw' := by
  apply hom_ext
  have hr := mkFrom_serreSum α h e hij lam
  rw [ha, neg_zero, Int.toNat_zero, zero_add, serreSum_one, map_sub, sub_eq_zero] at hr
  rw [coe_divWord, coe_divWord]
  simpa [divWordFree] using hr.symm

/-- The Serre relation for `h i (α j) = -1`, in divided powers:
`x_i^(2) x_j - x_i x_j x_i + x_j x_i^(2) = 0`. -/
theorem serre_relation_neg_one (e : ℤˣ) {i j : I} (hij : i ≠ j) (ha : h i (α j) = -1)
    (lam mu : X) (hw : lam + wtDiv α [(e, i, 2), (e, j, 1)] = mu)
    (hw' : lam + wtDiv α [(e, i, 1), (e, j, 1), (e, i, 1)] = mu)
    (hw'' : lam + wtDiv α [(e, j, 1), (e, i, 2)] = mu) :
    divWord α h [(e, i, 2), (e, j, 1)] lam mu hw -
        divWord α h [(e, i, 1), (e, j, 1), (e, i, 1)] lam mu hw' +
        divWord α h [(e, j, 1), (e, i, 2)] lam mu hw'' = 0 := by
  apply hom_ext
  have hr := mkFrom_serreSum α h e hij lam
  rw [ha, neg_neg, show (1 : ℤ).toNat + 1 = 2 from rfl] at hr
  rw [coe_add, coe_sub, coe_divWord, coe_divWord, coe_divWord, coe_zero, ← map_sub, ← map_add,
    ← hr]
  congr 1
  simp [divWordFree, serreSum, Finset.Nat.antidiagonal_succ, mul_assoc]
  abel

/-- The Serre relation in divided powers, for every value of `h i (α j)`:
`∑_{r + s = 1 - a_ij} (-1) ^ r x_i^(r) x_j x_i^(s) 1_λ = 0`, where `1 - a_ij` is
`(-h i (α j)).toNat + 1`. -/
theorem serre_relation (e : ℤˣ) {i j : I} (hij : i ≠ j) (lam mu : X)
    (hw : ∀ p ∈ Finset.antidiagonal ((-h i (α j)).toNat + 1),
      lam + wtDiv α [(e, i, p.1), (e, j, 1), (e, i, p.2)] = mu) :
    ∑ p ∈ (Finset.antidiagonal ((-h i (α j)).toNat + 1)).attach,
      (-1 : ℤ) ^ p.1.1 • divWord α h [(e, i, p.1.1), (e, j, 1), (e, i, p.1.2)] lam mu
        (hw p.1 p.2) = 0 := by
  apply hom_ext
  have hr := mkFrom_serreSum α h e hij lam
  have hsum : ∀ s : Finset {p // p ∈ Finset.antidiagonal ((-h i (α j)).toNat + 1)},
      (∑ p ∈ s, (-1 : ℤ) ^ p.1.1 • divWord α h [(e, i, p.1.1), (e, j, 1), (e, i, p.1.2)] lam mu
        (hw p.1 p.2)).1 =
      ∑ p ∈ s, mkFrom α h lam ((-1 : ℚ) ^ p.1.1 • (dividedPowerB (FreeAlgebra.ι ℚ (e, i)) p.1.1 *
        FreeAlgebra.ι ℚ (e, j) * dividedPowerB (FreeAlgebra.ι ℚ (e, i)) p.1.2)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [coe_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, coe_add, ih, coe_zsmul, coe_divWord]
      congr 1
      rw [← Int.cast_smul_eq_zsmul ℚ, ← mkFrom_smul]
      congr 1
      simp [divWordFree, dividedPower_one, mul_assoc]
  rw [hsum, coe_zero, ← map_sum, ← hr]
  congr 1
  rw [serreSum]
  exact Finset.sum_attach _ (fun p : ℕ × ℕ => (-1 : ℚ) ^ p.1 •
    (dividedPowerB (FreeAlgebra.ι ℚ (e, i)) p.1 * FreeAlgebra.ι ℚ (e, j) *
      dividedPowerB (FreeAlgebra.ι ℚ (e, i)) p.2))

/-- The divided power `x_i^(r) 1_λ` times `r!` is the power `x_i ^ r 1_λ`. -/
theorem factorial_smul_divWord (e : ℤˣ) (i : I) (r : ℕ) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, r)] = mu)
    (hw' : lam + wtDiv α (List.replicate r (e, i, 1)) = mu) :
    (r.factorial : ℤ) • divWord α h [(e, i, r)] lam mu hw =
      divWord α h (List.replicate r (e, i, 1)) lam mu hw' := by
  apply hom_ext
  rw [coe_zsmul, coe_divWord, coe_divWord, ← Int.cast_smul_eq_zsmul ℚ, ← mkFrom_smul]
  congr 1
  simp only [divWordFree, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    List.map_replicate, List.prod_replicate, dividedPower_one, Int.cast_natCast]
  rw [dividedPowerB, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]

/-- The product of two divided powers of a generator is a binomial multiple of a divided power:
`x_i^(r) x_i^(s) 1_λ = (r + s choose r) x_i^(r + s) 1_λ`. -/
theorem divWord_mul_divWord (e : ℤˣ) (i : I) (r s : ℕ) (lam mu : X)
    (hw : lam + wtDiv α [(e, i, r), (e, i, s)] = mu)
    (hw' : lam + wtDiv α [(e, i, r + s)] = mu) :
    divWord α h [(e, i, r), (e, i, s)] lam mu hw =
      ((r + s).choose r : ℤ) • divWord α h [(e, i, r + s)] lam mu hw' := by
  apply hom_ext
  rw [coe_zsmul, coe_divWord, coe_divWord, ← Int.cast_smul_eq_zsmul ℚ, ← mkFrom_smul]
  congr 1
  simp only [divWordFree, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Int.cast_natCast]
  exact dividedPower_mul_dividedPower _ r s

section Representation

variable {α h} {M : Type*} [AddCommGroup M] [Module ℚ M]

/-- **Weight representations.**  Let the free algebra on the letters `e_i`, `f_i` act on a
vector space with a family of subspaces `V μ` such that the letters shift the subspaces by their
weights and every relation on elements of left weight `μ` kills `V μ`.  Then every element of
the left ideal defining `U 1_lam` kills every vector of `V lam`. -/
theorem rep_apply_eq_zero_of_mem_relIdeal
    (φ : FreeAlgebra ℚ (ℤˣ × I) →ₐ[ℚ] Module.End ℚ M) (V : X → Submodule ℚ M)
    (hstep : ∀ (s : ℤˣ × I) (μ : X) (v : M), v ∈ V μ →
      φ (FreeAlgebra.ι ℚ s) v ∈ V (μ + ((s.1 : ℤˣ) : ℤ) • α s.2))
    (hrel : ∀ (μ : X) (r : FreeAlgebra ℚ (ℤˣ × I)), r ∈ rels α h μ → ∀ v ∈ V μ, φ r v = 0)
    {lam : X} {v : M} (hv : v ∈ V lam) {a : FreeAlgebra ℚ (ℤˣ × I)}
    (ha : a ∈ relIdeal α h lam) : φ a v = 0 := by
  refine QuantumGroup.apply_eq_zero_of_mem_span φ _ v ?_ ha
  rintro _ ⟨w, r, hr, rfl⟩
  have hw := QuantumGroup.UdotOver.rep_word_apply_mem φ V hstep w lam v hv
  rw [map_mul, Module.End.mul_apply]
  exact hrel _ r hr _ hw

/-- Evaluation of `U 1_lam` on a vector killed by the relations: the class of `a` is sent to
`φ a v`. -/
noncomputable def evalFrom (φ : FreeAlgebra ℚ (ℤˣ × I) →ₐ[ℚ] Module.End ℚ M) (lam : X) (v : M)
    (hv : ∀ a ∈ relIdeal α h lam, φ a v = 0) : From α h lam →ₗ[ℚ] M :=
  ((relIdeal α h lam).restrictScalars ℚ).liftQ
    ((LinearMap.applyₗ v : Module.End ℚ M →ₗ[ℚ] M).comp φ.toLinearMap) fun a ha => hv a ha

/-- The evaluation of the class of `a` is `φ a v`. -/
theorem evalFrom_mkFrom (φ : FreeAlgebra ℚ (ℤˣ × I) →ₐ[ℚ] Module.End ℚ M) (lam : X) (v : M)
    (hv : ∀ a ∈ relIdeal α h lam, φ a v = 0) (a : FreeAlgebra ℚ (ℤˣ × I)) :
    evalFrom φ lam v hv (mkFrom α h lam a) = φ a v :=
  rfl

/-- The operator of a letter: `E i` for the letter `(1, i)` and `F i` for the other letters. -/
def letterOp (E F : I → Module.End ℚ M) (s : ℤˣ × I) : Module.End ℚ M :=
  if s.1 = 1 then E s.2 else F s.2

/-- **Weight representations give evaluation maps.**  Let operators `E i`, `F i` on a vector
space with a family of subspaces `V μ` satisfy: `E i` maps `V μ` to `V (μ + α i)`, `F i` maps
`V μ` to `V (μ - α i)`, on `V μ` the commutator of `E i` and `F i` is `⟨h_i, μ⟩`, `E i` and `F j`
commute for `i ≠ j`, and the Serre sums in the `E`s and in the `F`s vanish.  Then for every
vector `v` of `V lam` there is an additive map from the morphisms `lam → mu` of `U₁(𝔤)` to the
vector space that sends every product of divided powers to the product of the divided powers
of the operators, applied to `v`. -/
theorem exists_eval (E F : I → Module.End ℚ M) (V : X → Submodule ℚ M)
    (hE : ∀ i μ, ∀ v ∈ V μ, E i v ∈ V (μ + α i))
    (hF : ∀ i μ, ∀ v ∈ V μ, F i v ∈ V (μ - α i))
    (hEF : ∀ i μ, ∀ v ∈ V μ, E i (F i v) - F i (E i v) = (h i μ : ℚ) • v)
    (hEF' : ∀ i j, i ≠ j → ∀ μ, ∀ v ∈ V μ, E i (F j v) = F j (E i v))
    (hSE : ∀ i j, i ≠ j → ∀ μ, ∀ v ∈ V μ,
      serreSum (E i) (E j) ((-h i (α j)).toNat + 1) v = 0)
    (hSF : ∀ i j, i ≠ j → ∀ μ, ∀ v ∈ V μ,
      serreSum (F i) (F j) ((-h i (α j)).toNat + 1) v = 0)
    (lam mu : X) (v : M) (hv : v ∈ V lam) :
    ∃ ev : Hom α h lam mu →+ M, ∀ (w : List (ℤˣ × I × ℕ)) (hw : lam + wtDiv α w = mu),
      ev (divWord α h w lam mu hw) =
        (w.map fun s => dividedPowerB (if s.1 = 1 then E s.2.1 else F s.2.1) s.2.2).prod v := by
  let φ : FreeAlgebra ℚ (ℤˣ × I) →ₐ[ℚ] Module.End ℚ M := FreeAlgebra.lift ℚ (letterOp E F)
  have hφ : ∀ s, φ (FreeAlgebra.ι ℚ s) = letterOp E F s := fun s => FreeAlgebra.lift_ι_apply _ s
  have hφ1 : ∀ i, φ (FreeAlgebra.ι ℚ (1, i)) = E i := fun i => by rw [hφ]; simp [letterOp]
  have hneg : ¬ ((-1 : ℤˣ) = 1) := by decide
  have hφ2 : ∀ i, φ (FreeAlgebra.ι ℚ (-1, i)) = F i := fun i => by
    rw [hφ]
    exact if_neg hneg
  have hstep : ∀ (s : ℤˣ × I) (μ : X) (v : M), v ∈ V μ →
      φ (FreeAlgebra.ι ℚ s) v ∈ V (μ + ((s.1 : ℤˣ) : ℤ) • α s.2) := by
    rintro ⟨e, i⟩ μ v hv
    rcases Int.units_eq_one_or e with rfl | rfl
    · rw [hφ1]
      simpa using hE i μ v hv
    · rw [hφ2]
      simpa [sub_eq_add_neg] using hF i μ v hv
  have hrel : ∀ (μ : X) (r : FreeAlgebra ℚ (ℤˣ × I)), r ∈ rels α h μ →
      ∀ v ∈ V μ, φ r v = 0 := by
    rintro μ r ((⟨i, rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨e, i, j, hij, rfl⟩) v hv
    · rw [map_sub, map_sub, map_mul, map_mul, hφ1, hφ2, AlgHom.commutes, LinearMap.sub_apply,
        LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
        Module.algebraMap_end_apply, hEF i μ v hv, sub_self]
    · rw [map_sub, map_mul, map_mul, hφ1, hφ2, LinearMap.sub_apply, Module.End.mul_apply,
        Module.End.mul_apply, hEF' i j hij μ v hv, sub_self]
    · rw [map_serreSum]
      rcases Int.units_eq_one_or e with rfl | rfl
      · rw [hφ1, hφ1]
        exact hSE i j hij μ v hv
      · rw [hφ2, hφ2]
        exact hSF i j hij μ v hv
  have hkill : ∀ a ∈ relIdeal α h lam, φ a v = 0 := fun a ha =>
    rep_apply_eq_zero_of_mem_relIdeal φ V hstep hrel hv ha
  refine ⟨(evalFrom φ lam v hkill).toAddMonoidHom.comp
    (AddSubgroup.subtype (homSubgroup α h lam mu)), fun w hw => ?_⟩
  change φ (divWordFree w) v = _
  rw [divWordFree, map_list_prod, List.map_map]
  refine congrArg (fun l : List (Module.End ℚ M) => l.prod v) (List.map_congr_left fun s _ => ?_)
  rw [Function.comp_apply, map_dividedPower, hφ]
  rfl

end Representation

section Trivial

/-- The additive map from the endomorphisms of the weight `0` in `U₁(𝔤)` to `ℚ` given by the
trivial representation: a product of divided powers is sent to `1` if all its exponents are `0`,
and to `0` otherwise. -/
theorem exists_eval_zero :
    ∃ ev : Hom α h 0 0 →+ ℚ, ∀ (w : List (ℤˣ × I × ℕ)) (hw : (0 : X) + wtDiv α w = 0),
      ev (divWord α h w 0 0 hw) = if ∀ s ∈ w, s.2.2 = 0 then 1 else 0 := by
  classical
  obtain ⟨ev, hev⟩ := exists_eval (α := α) (h := h) (M := ℚ) (fun _ => 0) (fun _ => 0)
    (fun μ => if μ = 0 then ⊤ else ⊥)
    (fun i μ v _ => by simp) (fun i μ v _ => by simp)
    (fun i μ v hv => by
      by_cases hμ : μ = 0
      · simp [hμ]
      · rw [if_neg hμ, Submodule.mem_bot] at hv
        simp [hv])
    (fun i j _ μ v _ => by simp)
    (fun i j _ μ v _ => by rw [serreSum_zero_right]; rfl)
    (fun i j _ μ v _ => by rw [serreSum_zero_right]; rfl)
    0 0 (1 : ℚ) (by simp)
  refine ⟨ev, fun w hw => ?_⟩
  rw [hev w hw]
  clear hev hw
  induction w with
  | nil => simp
  | cons s w ih =>
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih]
    by_cases hs : s.2.2 = 0
    · simp [hs]
    · have h0 : dividedPowerB (if s.1 = 1 then (0 : Module.End ℚ ℚ) else 0) s.2.2 = 0 := by
        rw [ite_self, zero_dividedPower hs]
      rw [h0]
      simp [hs]

/-- The identity of the weight `0` is not zero. -/
theorem one_zero_ne_zero : one α h 0 ≠ 0 := by
  obtain ⟨ev, hev⟩ := exists_eval_zero α h
  intro h0
  have h1 := hev [] (by simp [wtDiv])
  rw [divWord_nil, h0, map_zero] at h1
  simp at h1

/-- The additive map `exists_eval_zero` takes integral values. -/
theorem eval_zero_mem (ev : Hom α h 0 0 →+ ℚ)
    (hev : ∀ (w : List (ℤˣ × I × ℕ)) (hw : (0 : X) + wtDiv α w = 0),
      ev (divWord α h w 0 0 hw) = if ∀ s ∈ w, s.2.2 = 0 then 1 else 0) (x : Hom α h 0 0) :
    ev x ∈ (Int.castRingHom ℚ).range := by
  have hx : x ∈ AddSubgroup.closure {x : Hom α h 0 0 | ∃ (w : List (ℤˣ × I × ℕ))
      (hw : (0 : X) + wtDiv α w = 0), x = divWord α h w 0 0 hw} := by
    rw [closure_divWord]
    trivial
  induction hx using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [hev]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  | zero => rw [map_zero]; exact Subring.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Subring.add_mem _ hx hy
  | neg x _ hx => rw [map_neg]; exact Subring.neg_mem _ hx

/-- The identity of the weight `0` is not twice a morphism of `U₁(𝔤)`. -/
theorem two_zsmul_ne_one_zero (x : Hom α h 0 0) : (2 : ℤ) • x ≠ one α h 0 := by
  obtain ⟨ev, hev⟩ := exists_eval_zero α h
  intro h0
  have h1 := hev [] (by simp [wtDiv])
  rw [divWord_nil, ← h0, map_zsmul, zsmul_eq_mul] at h1
  obtain ⟨z, hz⟩ := eval_zero_mem α h ev hev x
  rw [eq_intCast] at hz
  have h2 : (2 : ℚ) * (z : ℚ) = 1 := by
    rw [hz]
    simpa using h1
  have h3 : (2 : ℤ) * z = 1 := by exact_mod_cast h2
  omega

end Trivial

section RankOne

open QuantumGroup (Ladder.eOp Ladder.fOp Ladder.wtSub)

/-- **Ladder modules in rank one.**  For the root datum of `sl₂` (weights `ℤ`, simple root `2`,
simple coroot the identity) and coefficients with
`c (m + 1) * d m - d (m - 1) * c m = Λ - 2 * m`, the ladder module with the delta function at
`m` of weight `Λ - 2 * m` gives an evaluation map on the morphisms out of `Λ - 2 * m₀`. -/
theorem exists_eval_ladder (c d : ℤ → ℚ) (Λ : ℤ)
    (hcd : ∀ m : ℤ, c (m + 1) * d m - d (m - 1) * c m = ((Λ - 2 * m : ℤ) : ℚ)) (m₀ lam mu : ℤ)
    (hm : Λ - 2 * m₀ = lam) :
    ∃ ev : Hom (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam mu →+ (ℤ → ℚ),
      ∀ (w : List (ℤˣ × Unit × ℕ)) (hw : lam + wtDiv (fun _ : Unit => (2 : ℤ)) w = mu),
        ev (divWord _ _ w lam mu hw) =
          (w.map fun s => dividedPowerB
            (if s.1 = 1 then QuantumGroup.Ladder.eOp c else QuantumGroup.Ladder.fOp d)
            s.2.2).prod (Pi.single m₀ 1) := by
  subst hm
  have hω : ∀ m : ℤ, Λ - 2 * (m + 1) = Λ - 2 * m - 2 := fun m => by ring
  exact exists_eval (α := fun _ : Unit => (2 : ℤ)) (h := fun _ => AddMonoidHom.id ℤ)
    (fun _ => QuantumGroup.Ladder.eOp c) (fun _ => QuantumGroup.Ladder.fOp d)
    (QuantumGroup.Ladder.wtSub fun m => Λ - 2 * m)
    (fun _ μ v hv => QuantumGroup.Ladder.eOp_mem_wtSub c _ 2 hω hv)
    (fun _ μ v hv => QuantumGroup.Ladder.fOp_mem_wtSub d _ 2 hω hv)
    (fun _ μ v hv => by
      funext m
      have h1 := QuantumGroup.Ladder.commutator_apply c d v m
      rw [LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply] at h1
      rw [h1, hcd, Pi.smul_apply, smul_eq_mul]
      by_cases hm : Λ - 2 * m = μ
      · rw [hm]
        rfl
      · rw [hv m hm, mul_zero, mul_zero])
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (Λ - 2 * m₀) mu (Pi.single m₀ 1) (QuantumGroup.Ladder.single_mem_wtSub _ m₀ 1)

/-- The powers of the lowering operator of a ladder module on a delta function. -/
theorem fOp_pow_single (d : ℤ → ℚ) (n : ℕ) (m : ℤ) (x : ℚ) :
    (QuantumGroup.Ladder.fOp d ^ n) (Pi.single m x) =
      Pi.single (m + n) ((∏ j ∈ Finset.range n, d (m + j)) * x) := by
  have h1 := QuantumGroup.Ladder.rep_ι_neg_one_pow_single (I := Unit) d d () n m x
  rwa [map_pow, QuantumGroup.Ladder.rep_ι_neg_one] at h1

/-- The powers of the raising operator of a ladder module on a delta function. -/
theorem eOp_pow_single (c : ℤ → ℚ) (n : ℕ) (m : ℤ) (x : ℚ) :
    (QuantumGroup.Ladder.eOp c ^ n) (Pi.single m x) =
      Pi.single (m - n) ((∏ j ∈ Finset.range n, c (m - j)) * x) := by
  have h1 := QuantumGroup.Ladder.rep_ι_one_pow_single (I := Unit) c c () n m x
  rwa [map_pow, QuantumGroup.Ladder.rep_ι_one] at h1

/-- In rank one the identities are not zero. -/
theorem sl2_one_ne_zero (lam : ℤ) :
    one (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam ≠ 0 := by
  obtain ⟨ev, hev⟩ := exists_eval_ladder (fun m => (m : ℚ) * ((lam : ℚ) - m + 1)) (fun _ => 1)
    lam (fun m => by push_cast; ring) 0 lam lam (by ring)
  intro h0
  have h1 := hev [] (by simp [wtDiv])
  rw [divWord_nil, h0, map_zero] at h1
  simp only [List.map_nil, List.prod_nil, Module.End.one_apply] at h1
  exact QuantumGroup.Ladder.single_ne_zero 0 one_ne_zero h1.symm

/-- In rank one the divided powers `f^(n) 1_λ` are not zero. -/
theorem sl2_divWord_F_ne_zero (n : ℕ) (lam mu : ℤ)
    (hw : lam + wtDiv (fun _ : Unit => (2 : ℤ)) [((-1 : ℤˣ), (), n)] = mu) :
    divWord (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(-1, (), n)] lam mu hw ≠ 0 := by
  obtain ⟨ev, hev⟩ := exists_eval_ladder (fun m => (m : ℚ) * ((lam : ℚ) - m + 1)) (fun _ => 1)
    lam (fun m => by push_cast; ring) 0 lam mu (by ring)
  intro h0
  have h1 := hev [(-1, (), n)] hw
  rw [h0, map_zero] at h1
  have hneg : ¬ ((-1 : ℤˣ) = 1) := by decide
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_neg hneg,
    dividedPowerB, LinearMap.smul_apply, fOp_pow_single, Finset.prod_const_one,
    zero_add] at h1
  have h4 := congrFun h1 n
  simp only [Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h4
  exact absurd h4.symm (by positivity)

/-- In rank one the divided powers `e^(n) 1_λ` are not zero. -/
theorem sl2_divWord_E_ne_zero (n : ℕ) (lam mu : ℤ)
    (hw : lam + wtDiv (fun _ : Unit => (2 : ℤ)) [((1 : ℤˣ), (), n)] = mu) :
    divWord (fun _ : Unit => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) [(1, (), n)] lam mu hw ≠ 0 := by
  obtain ⟨ev, hev⟩ := exists_eval_ladder (fun _ => 1) (fun m => ((m : ℚ) + 1) * ((lam : ℚ) - m))
    lam (fun m => by push_cast; ring) 0 lam mu (by ring)
  intro h0
  have h1 := hev [(1, (), n)] hw
  rw [h0, map_zero] at h1
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, if_true,
    dividedPowerB, LinearMap.smul_apply, eOp_pow_single, Finset.prod_const_one,
    zero_sub] at h1
  have h4 := congrFun h1 (-(n : ℤ))
  simp only [Pi.zero_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h4
  exact absurd h4.symm (by positivity)

end RankOne

end U1

end KacMoody
