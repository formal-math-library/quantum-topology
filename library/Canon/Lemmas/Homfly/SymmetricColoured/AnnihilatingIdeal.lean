/-
The operators that kill a sequence as a left ideal of skew polynomials over the rational functions.
-/
import Canon.Lemmas.Homfly.SymmetricColoured.FigureEightAPolynomial
import Canon.Lemmas.Homfly.SymmetricColoured.SkewDivision
import Canon.Lemmas.Homfly.SymmetricColoured.UnknotQDeformed
import Canon.Lemmas.RingTheory.SkewPolynomialOre
import Canon.Published3.Algebra.SkewPolynomialRing

/-!
# The ideal of the operators that kill a sequence

The operators `∑ c_j(x̂) ŷ ^ j` with Laurent polynomials `c_j` act on the sequences in a field by
`(x̂ f) n = q ^ n f n` and `(ŷ f) n = f (n + 1)`, so that `ŷ x̂ = q x̂ ŷ`.  Those that kill a sequence
generate a left ideal in the ring of the operators whose coefficients are rational functions of `x̂`.
This ideal is principal, and its generators with polynomial coefficients that kill the sequence are
the operators of least order that do so.  For a sequence in `ℚ(a, q)` the generators without common
factor of the coefficients give the Q-deformed A-polynomials.

## Main results

* `Homfly.AnnihilatingIdeal.exists_annihilatingIdeal_eq_span`: the ideal is principal.
* `Homfly.AnnihilatingIdeal.annihilatingIdeal_eq_span_iff`: generators and operators of least order.
* `Homfly.AnnihilatingIdeal.isQDeformedAPolynomial_iff`,
  `Homfly.AnnihilatingIdeal.isQDeformedAPolynomial_iff_of_exists`: the Q-deformed A-polynomials are
  the values at `q = 1` of the normalised generators.
* `Homfly.AnnihilatingIdeal.isQDeformedAPolynomial_unknot_iff`: the case of the unknot.
-/

noncomputable section

-- the iterated Laurent and polynomial rings need one more step of pending instance search
set_option maxSynthPendingDepth 4

namespace Homfly.AnnihilatingIdeal

open Polynomial Published3 QHolonomic SymColour
open scoped LaurentPolynomial

variable {K : Type*} [Field K] (q : Kˣ)

/-- Two homomorphisms from the Laurent polynomials to a field agree if they agree on polynomials. -/
theorem hom_ext {L : Type*} [Field L] {φ ψ : K[T;T⁻¹] →+* L}
    (h : ∀ p : K[X], φ (toLaurent p) = ψ (toLaurent p)) : φ = ψ := by
  refine RingHom.ext fun p => ?_
  obtain ⟨n, p', hp⟩ := p.exists_T_pow
  have hT : φ (LaurentPolynomial.T n) = ψ (LaurentPolynomial.T (n : ℤ)) := by
    rw [← toLaurent_X_pow, h]
  have hn : ψ (LaurentPolynomial.T (n : ℤ)) ≠ 0 :=
    ((LaurentPolynomial.isUnit_T (n : ℤ)).map ψ).ne_zero
  refine mul_right_cancel₀ hn ?_
  rw [← map_mul, ← hp, ← h, hp, map_mul, hT]

/-- The substitution `x ↦ q x` in Laurent polynomials. -/
def scaleLaurent : K[T;T⁻¹] →+* K[T;T⁻¹] :=
  LaurentPolynomial.eval₂ LaurentPolynomial.C
    (Units.map (LaurentPolynomial.C : K →+* K[T;T⁻¹]) q * (LaurentPolynomial.isUnit_T 1).unit)

/-- The substitution `x ↦ q x` in polynomials is injective. -/
theorem scaleVar_injective : Function.Injective (scaleVar (q : K)) :=
  (injective_iff_map_eq_zero _).2 fun _ h => by_contra fun h0 => scaleVar_ne_zero q.ne_zero h0 h

/-- The substitution `x ↦ q x` in rational functions. -/
def scaleRatFunc : RatFunc K →+* RatFunc K :=
  RatFunc.mapRingHom (scaleVar (q : K))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (scaleVar_injective q))

theorem scaleRatFunc_algebraMap (p : K[X]) :
    scaleRatFunc q (algebraMap K[X] (RatFunc K) p) =
      algebraMap K[X] (RatFunc K) (scaleVar (q : K) p) := by
  rw [scaleRatFunc, RatFunc.coe_mapRingHom_eq_coe_map]
  simpa using RatFunc.map_apply_div (scaleVar (q : K))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (scaleVar_injective q)) p 1

/-- A Laurent polynomial as a rational function. -/
def ofLaurent : K[T;T⁻¹] →+* RatFunc K :=
  LaurentPolynomial.eval₂ RatFunc.C (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

theorem ofLaurent_toLaurent (p : K[X]) :
    ofLaurent (toLaurent p) = algebraMap K[X] (RatFunc K) p := by
  induction p using Polynomial.induction_on' with
  | add p p' h h' => rw [map_add, map_add, map_add, h, h']
  | monomial n c =>
    rw [toLaurent_C_mul_T, ofLaurent, LaurentPolynomial.eval₂_C_mul_T, ← C_mul_X_pow_eq_monomial,
      map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
    simp

theorem scaleLaurent_toLaurent (p : K[X]) :
    scaleLaurent q (toLaurent p) = toLaurent (scaleVar (q : K) p) := by
  induction p using Polynomial.induction_on' with
  | add p p' h h' => rw [map_add, map_add, map_add, map_add, h, h']
  | monomial n c =>
    rw [toLaurent_C_mul_T, scaleLaurent, LaurentPolynomial.eval₂_C_mul_T,
      ← C_mul_X_pow_eq_monomial, scaleVar]
    simp [mul_pow]

theorem ofLaurent_scaleLaurent (p : K[T;T⁻¹]) :
    ofLaurent (scaleLaurent q p) = scaleRatFunc q (ofLaurent p) :=
  DFunLike.congr_fun (hom_ext (φ := ofLaurent.comp (scaleLaurent q))
    (ψ := (scaleRatFunc q).comp ofLaurent) fun p => by
      simp [scaleLaurent_toLaurent, ofLaurent_toLaurent, scaleRatFunc_algebraMap]) p

/-- The operators with coefficients in the Laurent polynomials, over the rational functions. -/
def localise : SkewPolynomialRing (scaleLaurent q) →+* SkewPolynomialRing (scaleRatFunc q) :=
  SkewPolynomialRing.map ofLaurent (ofLaurent_scaleLaurent q)

/-- The value of a Laurent polynomial at `q ^ n`. -/
abbrev valueAt (n : ℕ) : K[T;T⁻¹] →+* K :=
  LaurentPolynomial.eval₂ (RingHom.id K) (q ^ n)

theorem valueAt_toLaurent (n : ℕ) (p : K[X]) : valueAt q n (toLaurent p) = p.eval ((q : K) ^ n) := by
  induction p using Polynomial.induction_on' with
  | add p p' h h' => rw [map_add, map_add, h, h', eval_add]
  | monomial m c => simp [valueAt, toLaurent_C_mul_T, eval_monomial]

theorem valueAt_scaleLaurent (n : ℕ) (p : K[T;T⁻¹]) :
    valueAt q n (scaleLaurent q p) = valueAt q (n + 1) p :=
  DFunLike.congr_fun (hom_ext (φ := (valueAt q n).comp (scaleLaurent q))
    (ψ := valueAt q (n + 1)) fun p => by
      rw [RingHom.comp_apply, scaleLaurent_toLaurent, valueAt_toLaurent, valueAt_toLaurent,
        scaleVar, coe_compRingHom_apply, eval_comp]
      simp [pow_succ']) p

/-- A Laurent polynomial in the operator `(x̂ f) n = q ^ n f n`. -/
def multiply : K[T;T⁻¹] →+* Module.End K (ℕ → K) where
  toFun p := LinearMap.pi fun n => valueAt q n p • LinearMap.proj n
  map_one' := by ext; simp
  map_mul' p p' := by ext; simp [mul_assoc]
  map_zero' := by ext; simp
  map_add' p p' := by ext; simp [add_mul]

/-- The action of the operators on sequences, `(x̂ f) n = q ^ n f n` and `(ŷ f) n = f (n + 1)`. -/
def action : SkewPolynomialRing (scaleLaurent q) →+* Module.End K (ℕ → K) :=
  SkewPolynomialRing.lift (multiply q) (LinearMap.funLeft K K (· + 1)) fun p =>
    LinearMap.ext fun f => funext fun n => by
      change valueAt q (n + 1) p * f (n + 1) = valueAt q n (scaleLaurent q p) * f (n + 1)
      rw [valueAt_scaleLaurent]

/-- The operator `∑ γ_j(x̂) ŷ ^ j`. -/
def operator (γ : K[X][X]) : SkewPolynomialRing (scaleLaurent q) :=
  γ.eval₂ ((SkewPolynomialRing.C _).comp toLaurent) (SkewPolynomialRing.X _)

/-- The left ideal that the operators killing a sequence generate over the rational functions. -/
def annihilatingIdeal (f : ℕ → K) : Ideal (SkewPolynomialRing (scaleRatFunc q)) :=
  Ideal.span (localise q '' {P | action q P f = 0})

variable {q}

theorem operator_add (γ δ : K[X][X]) : operator q (γ + δ) = operator q γ + operator q δ :=
  eval₂_add _ _

theorem operator_monomial (n : ℕ) (c : K[X]) : operator q (monomial n c) =
    SkewPolynomialRing.C _ (toLaurent c) * SkewPolynomialRing.X _ ^ n :=
  eval₂_monomial _ _

theorem operator_C_mul (c : K[X]) (γ : K[X][X]) :
    operator q (C c * γ) = SkewPolynomialRing.C _ (toLaurent c) * operator q γ := by
  induction γ using Polynomial.induction_on' with
  | add γ δ h h' => rw [mul_add, operator_add, operator_add, mul_add, h, h']
  | monomial n p => rw [C_mul_monomial, operator_monomial, operator_monomial, map_mul, map_mul,
      mul_assoc]

theorem X_pow_mul_C (n : ℕ) (p : K[X]) :
    SkewPolynomialRing.X (scaleLaurent q) ^ n * SkewPolynomialRing.C _ (toLaurent p) =
      SkewPolynomialRing.C _ (toLaurent (scaleVar ((q : K) ^ n) p)) * SkewPolynomialRing.X _ ^ n := by
  have h : ((scaleLaurent q) ^ n) (toLaurent p) = toLaurent (scaleVar ((q : K) ^ n) p) := by
    induction n generalizing p with
    | zero => simp [scaleVar]
    | succ n ih =>
      rw [pow_succ, RingHom.mul_def, RingHom.comp_apply, scaleLaurent_toLaurent, ih]
      simp [scaleVar, comp_assoc, pow_succ, mul_assoc, mul_left_comm]
  rw [SkewPolynomialRing.pow_mul_comm _ _ SkewPolynomialRing.X_mul_C, h]

theorem operator_shiftMul (j : ℕ) (γ : K[X][X]) :
    operator q (shiftMul (q : K) j γ) = SkewPolynomialRing.X _ ^ j * operator q γ := by
  induction γ using Polynomial.induction_on' with
  | add γ δ h h' =>
    rw [operator_add, mul_add, ← h, ← h', ← operator_add, shiftMul, shiftMul, shiftMul,
      Polynomial.map_add, mul_add]
  | monomial n p =>
    rw [shiftMul, map_monomial, X_pow_mul_monomial, operator_monomial, operator_monomial,
      ← mul_assoc, X_pow_mul_C, mul_assoc, ← pow_add, add_comm]

theorem action_C (p : K[T;T⁻¹]) : action q (SkewPolynomialRing.C _ p) = multiply q p :=
  SkewPolynomialRing.lift_C _ _ _ _

theorem action_X_pow (f : ℕ → K) (m n : ℕ) :
    action q (SkewPolynomialRing.X _ ^ m) f n = f (n + m) := by
  have h : action q (SkewPolynomialRing.X _) = LinearMap.funLeft K K (· + 1) :=
    SkewPolynomialRing.lift_X _ _ _
  rw [map_pow, h]
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, LinearMap.funLeft_apply, ih, add_assoc, add_comm 1]

theorem action_operator (f : ℕ → K) (n : ℕ) (γ : K[X][X]) :
    action q (operator q γ) f n = opValue (q : K) f n γ := by
  induction γ using Polynomial.induction_on' with
  | add γ δ h h' =>
    have := opValue_sub (q := (q : K)) (f := f) n (γ + δ) δ
    rw [operator_add, map_add, LinearMap.add_apply, Pi.add_apply, h, h', eq_comm, ← sub_eq_iff_eq_add,
      ← this, add_sub_cancel_right]
  | monomial m p =>
    rw [operator_monomial, map_mul, action_C, Module.End.mul_apply, opValue,
      sum_monomial_index _ _ (by simp)]
    change valueAt q n (toLaurent p) * action q (SkewPolynomialRing.X _ ^ m) f n = _
    rw [action_X_pow, valueAt_toLaurent, smul_eq_mul]

theorem isRecursion_iff_action {f : ℕ → K} {γ : K[X][X]} :
    IsRecursion (q : K) f γ ↔ action q (operator q γ) f = 0 := by
  rw [isRecursion_iff, funext_iff]
  simp only [action_operator, Pi.zero_apply]

theorem localise_C (p : K[X]) : localise q (SkewPolynomialRing.C _ (toLaurent p)) =
    SkewPolynomialRing.C _ (algebraMap K[X] (RatFunc K) p) := by
  rw [localise, SkewPolynomialRing.map, SkewPolynomialRing.lift_C, RingHom.comp_apply,
    ofLaurent_toLaurent]

theorem localise_X : localise q (SkewPolynomialRing.X _) = SkewPolynomialRing.X _ := by
  rw [localise, SkewPolynomialRing.map, SkewPolynomialRing.lift_X]

/-- The coefficients of an operator over the rational functions. -/
theorem coeff_localise_operator (γ : K[X][X]) (n : ℕ) :
    SkewPolynomialRing.coeff (localise q (operator q γ)) n =
      algebraMap K[X] (RatFunc K) (γ.coeff n) := by
  induction γ using Polynomial.induction_on' with
  | add γ δ h h' =>
    rw [operator_add, map_add, SkewPolynomialRing.coeff_add, h, h', coeff_add, map_add]
  | monomial m p =>
    let := (scaleRatFunc q).iterateMulSemiringAction
    rw [operator_monomial, map_mul, localise_C, map_pow, localise_X, SkewPolynomialRing.coeff_C_mul,
      coeff_monomial]
    have : SkewPolynomialRing.coeff (SkewPolynomialRing.X (scaleRatFunc q) ^ m) n =
        if m = n then 1 else 0 :=
      (congrArg (fun p : SkewPolynomial (RatFunc K) => p.coeff n)
        (SkewPolynomial.monomial_one_right_eq_X_pow m).symm).trans SkewPolynomial.coeff_monomial
    rw [this]
    split_ifs <;> simp

theorem localise_operator_injective :
    Function.Injective fun γ : K[X][X] => localise q (operator q γ) := fun γ δ h =>
  Polynomial.ext fun n => IsFractionRing.injective K[X] (RatFunc K) (by
    rw [← coeff_localise_operator (q := q), ← coeff_localise_operator (q := q)]
    exact congrArg (fun w => SkewPolynomialRing.coeff w n) h)

/-- Skew polynomials are sums of monomials. -/
theorem skew_induction {R : Type*} [Ring R] {σ : R →+* R} {motive : SkewPolynomialRing σ → Prop}
    (P : SkewPolynomialRing σ) (zero : motive 0)
    (add : ∀ (a : R) (m : ℕ) (P : SkewPolynomialRing σ), motive P →
      motive (SkewPolynomialRing.C σ a * SkewPolynomialRing.X σ ^ m + P)) : motive P := by
  let := σ.iterateMulSemiringAction
  refine SkewPolynomial.induction (motive := motive) P zero fun m a f _ _ ih => ?_
  have h : (SkewPolynomial.monomial m a : SkewPolynomial R) =
      SkewPolynomial.C a * SkewPolynomial.X ^ m :=
    (SkewPolynomial.C_mul_X_pow_eq_monomial (n := m)).symm
  rw [h]
  exact add a m f ih

/-- Every operator is, up to a power of `x̂` on the left, one with polynomial coefficients. -/
theorem exists_operator (P : SkewPolynomialRing (scaleLaurent q)) : ∃ (N : ℕ) (ε : K[X][X]),
    SkewPolynomialRing.C _ (toLaurent (Polynomial.X ^ N)) * P = operator q ε := by
  induction P using skew_induction with
  | zero => exact ⟨0, 0, by simp [operator]⟩
  | add a m P ih =>
    obtain ⟨N, ε, h⟩ := ih
    obtain ⟨n, a', ha⟩ := a.exists_T_pow
    have e₁ : toLaurent (Polynomial.X ^ (n + N)) * a =
        toLaurent (Polynomial.X ^ N) * toLaurent a' := by
      rw [ha, pow_add, map_mul, toLaurent_X_pow n]
      ring
    refine ⟨n + N, C (Polynomial.X ^ N) * monomial m a' + C (Polynomial.X ^ n) * ε, ?_⟩
    rw [operator_add, operator_C_mul, operator_C_mul, ← h, operator_monomial, mul_add, ← mul_assoc,
      ← map_mul, e₁, map_mul, mul_assoc, ← mul_assoc _ _ P, ← map_mul, ← map_mul, ← pow_add]

/-- The operator `w` over the rational functions is, up to a coefficient on the left, one with
polynomial coefficients that kills `f`. -/
def IsQuotient (f : ℕ → K) (w : SkewPolynomialRing (scaleRatFunc q)) : Prop :=
  ∃ (s : K[X]) (ε : K[X][X]), s ≠ 0 ∧ IsRecursion (q : K) f ε ∧
    SkewPolynomialRing.C _ (algebraMap K[X] (RatFunc K) s) * w = localise q (operator q ε)

theorem IsQuotient.add {f : ℕ → K} {w w' : SkewPolynomialRing (scaleRatFunc q)}
    (h : IsQuotient f w) (h' : IsQuotient f w') : IsQuotient f (w + w') := by
  obtain ⟨s, ε, hs, hε, h⟩ := h
  obtain ⟨s', ε', hs', hε', h'⟩ := h'
  refine ⟨s' * s, C s' * ε + C s * ε', mul_ne_zero hs' hs, isRecursion_iff_action.2 ?_, ?_⟩
  · rw [operator_add, operator_C_mul, operator_C_mul, map_add, map_mul, map_mul,
      LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
      isRecursion_iff_action.1 hε, isRecursion_iff_action.1 hε', map_zero, map_zero, add_zero]
  · rw [operator_add, operator_C_mul, operator_C_mul, map_add (localise q), map_mul (localise q),
      map_mul (localise q), ← h, ← h', localise_C, localise_C, mul_add, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, ← map_mul, ← map_mul, mul_comm s s']

theorem isQuotient_zero (f : ℕ → K) : IsQuotient (q := q) f 0 :=
  ⟨1, 0, one_ne_zero, fun n => by simp, by simp [operator]⟩

theorem IsQuotient.X_pow_mul {f : ℕ → K} {w : SkewPolynomialRing (scaleRatFunc q)}
    (h : IsQuotient f w) (m : ℕ) : IsQuotient f (SkewPolynomialRing.X _ ^ m * w) := by
  obtain ⟨s, ε, hs, hε, h⟩ := h
  refine ⟨scaleVar ((q : K) ^ m) s, shiftMul (q : K) m ε,
    scaleVar_ne_zero (pow_ne_zero _ q.ne_zero) hs, isRecursion_iff_action.2 ?_, ?_⟩
  · rw [operator_shiftMul, map_mul, Module.End.mul_apply, isRecursion_iff_action.1 hε, map_zero]
  · rw [operator_shiftMul, map_mul, ← h, map_pow, localise_X, ← mul_assoc, ← mul_assoc,
      ← localise_C, ← localise_C, ← localise_X, ← map_pow, ← map_mul, ← map_mul, X_pow_mul_C]

theorem IsQuotient.C_mul {f : ℕ → K} {w : SkewPolynomialRing (scaleRatFunc q)}
    (h : IsQuotient f w) (r : RatFunc K) : IsQuotient f (SkewPolynomialRing.C _ r * w) := by
  obtain ⟨s, ε, hs, hε, h⟩ := h
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective K[X] r
  have hb' : algebraMap K[X] (RatFunc K) b ≠ 0 := by
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact nonZeroDivisors.ne_zero hb
  refine ⟨b * s, C a * ε, mul_ne_zero (nonZeroDivisors.ne_zero hb) hs,
    isRecursion_iff_action.2 ?_, ?_⟩
  · rw [operator_C_mul, map_mul, Module.End.mul_apply, isRecursion_iff_action.1 hε, map_zero]
  · rw [operator_C_mul, map_mul (localise q), ← h, localise_C, ← mul_assoc, ← mul_assoc, ← map_mul,
      ← map_mul, map_mul (algebraMap K[X] (RatFunc K))]
    congr 2
    field_simp

/-- The ideal of a sequence consists of the quotients of the operators that kill it. -/
theorem mem_annihilatingIdeal {f : ℕ → K} {w : SkewPolynomialRing (scaleRatFunc q)} :
    w ∈ annihilatingIdeal q f ↔ IsQuotient f w := by
  constructor
  · intro hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨P, hP, rfl⟩ := hw
      obtain ⟨N, ε, h⟩ := exists_operator P
      refine ⟨Polynomial.X ^ N, ε, pow_ne_zero _ X_ne_zero, isRecursion_iff_action.2 ?_, ?_⟩
      · rw [← h, map_mul, Module.End.mul_apply, hP, map_zero]
      · rw [← h, map_mul, localise_C]
    | zero => exact isQuotient_zero f
    | add w w' _ _ h h' => exact h.add h'
    | smul a w _ h =>
      induction a using skew_induction with
      | zero =>
        rw [zero_smul]
        exact isQuotient_zero f
      | add r m a ih =>
        rw [smul_eq_mul, add_mul, mul_assoc]
        exact ((h.X_pow_mul m).C_mul r).add ih
  · rintro ⟨s, ε, hs, hε, h⟩
    have hs' : algebraMap K[X] (RatFunc K) s ≠ 0 := by
      rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
    have hw : w = SkewPolynomialRing.C _ (algebraMap K[X] (RatFunc K) s)⁻¹ *
        localise q (operator q ε) := by
      rw [← h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hs', map_one, one_mul]
    rw [hw]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, isRecursion_iff_action.1 hε, rfl⟩)

/-- A left multiple of an operator has at least its order. -/
theorem natDegree_le_of_mul_eq {w : SkewPolynomialRing (scaleRatFunc q)} {γ β : K[X][X]}
    (hβ : β ≠ 0) (h : w * localise q (operator q γ) = localise q (operator q β)) :
    γ.natDegree ≤ β.natDegree := by
  let := (scaleRatFunc q).iterateMulSemiringAction
  have hγ : γ ≠ 0 := by
    rintro rfl
    refine hβ (localise_operator_injective (q := q) ?_)
    simp only
    rw [← h]
    simp [operator]
  have hw : w ≠ 0 := by
    rintro rfl
    refine hβ (localise_operator_injective (q := q) ?_)
    simp only
    rw [← h]
    simp [operator]
  obtain ⟨M, hM, hM'⟩ := SkewPolynomial.exists_coeff_ne_zero_of_ne_zero hw
  have h1 := SkewPolynomial.coeff_mul_add (N := γ.natDegree)
    (g := (localise q (operator q γ) : SkewPolynomial (RatFunc K))) hM' fun i hi =>
      (coeff_localise_operator γ i).trans (by rw [coeff_eq_zero_of_natDegree_lt hi, map_zero])
  have h2 : algebraMap K[X] (RatFunc K) (β.coeff (M + γ.natDegree)) ≠ 0 := by
    rw [← coeff_localise_operator (q := q), ← h]
    refine ne_of_eq_of_ne h1 (mul_ne_zero hM (SkewPolynomial.ofAdd_smul_ne_zero M ?_))
    refine ne_of_eq_of_ne (coeff_localise_operator γ γ.natDegree) ?_
    rw [Ne, IsFractionRing.to_map_eq_zero_iff]
    exact leadingCoeff_ne_zero.2 hγ
  have h3 := le_natDegree_of_ne_zero fun h0 => h2 (by rw [h0, map_zero])
  omega

/-- An operator of the sequence in the ideal. -/
theorem localise_operator_mem {f : ℕ → K} {γ : K[X][X]} (h : IsRecursion (q : K) f γ) :
    localise q (operator q γ) ∈ annihilatingIdeal q f :=
  Ideal.subset_span ⟨_, isRecursion_iff_action.1 h, rfl⟩

/-- An operator that kills a sequence from some place on, times a coefficient, kills it. -/
theorem exists_isRecursion_C_mul {f : ℕ → K} {γ : K[X][X]}
    (h : KillsEventually (RingHom.id K) (q : K) f γ) :
    ∃ c : K[X], c ≠ 0 ∧ IsRecursion (q : K) f (C c * γ) := by
  obtain ⟨n₀, h⟩ := h
  refine ⟨∏ n ∈ Finset.range n₀, (Polynomial.X - C ((q : K) ^ n)),
    Finset.prod_ne_zero_iff.2 fun n _ => X_sub_C_ne_zero _, isRecursion_iff.2 fun n => ?_⟩
  rw [opValue_C_mul]
  by_cases hn : n₀ ≤ n
  · have := h n hn
    rw [mapRingHom_id, Polynomial.map_id, RingHom.id_apply] at this
    rw [this, mul_zero]
  · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_range.2 (not_le.1 hn)) (by simp), zero_mul]

/-- **The operators of least order that kill a sequence are the generators of its ideal.** -/
theorem annihilatingIdeal_eq_span_iff {f : ℕ → K} {γ : K[X][X]} (hγ : γ ≠ 0)
    (hrec : IsRecursion (q : K) f γ) :
    annihilatingIdeal q f = Ideal.span {localise q (operator q γ)} ↔
      ∀ β : K[X][X], β ≠ 0 → IsRecursion (q : K) f β → γ.natDegree ≤ β.natDegree := by
  constructor
  · intro h β hβ hβf
    obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.1 (h ▸ localise_operator_mem hβf)
    exact natDegree_le_of_mul_eq hβ hw
  · intro hmin
    refine le_antisymm (fun w hw => ?_)
      ((Ideal.span_singleton_le_iff_mem _).2 (localise_operator_mem hrec))
    obtain ⟨s, ε, hs, hε, h⟩ := mem_annihilatingIdeal.1 hw
    have hkill : ∀ {β : K[X][X]}, IsRecursion (q : K) f β →
        KillsEventually (RingHom.id K) (q : K) f β := fun {β} hβ => ⟨0, fun n _ => by
      rw [mapRingHom_id, Polynomial.map_id]
      exact isRecursion_iff.1 hβ n⟩
    obtain ⟨s', δ, hs', hδ⟩ := exists_C_mul_eq_skewMul q.ne_zero hγ (hkill hrec) (fun β hβ hlt => by
      by_contra h0
      obtain ⟨c, hc, hcβ⟩ := exists_isRecursion_C_mul hβ
      have := hmin _ (mul_ne_zero (C_ne_zero.2 hc) h0) hcβ
      rw [natDegree_C_mul hc] at this
      omega) (ε.natDegree + 1) ε (hkill hε) (by omega)
    have hmem : ∀ N, localise q (operator q (skewMul (q : K) N δ γ)) ∈
        Ideal.span {localise q (operator q γ)} := fun N => by
      induction N with
      | zero => simp [skewMul, operator]
      | succ N ih =>
        rw [skewMul, Finset.sum_range_succ, ← skewMul, operator_add, map_add]
        refine Ideal.add_mem _ ih ?_
        rw [operator_C_mul, operator_shiftMul, ← mul_assoc, map_mul]
        exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
    have hne : algebraMap K[X] (RatFunc K) (s' * s) ≠ 0 := by
      rw [Ne, IsFractionRing.to_map_eq_zero_iff]
      exact mul_ne_zero hs' hs
    have hw' : w = SkewPolynomialRing.C _ (algebraMap K[X] (RatFunc K) (s' * s))⁻¹ *
        localise q (operator q (skewMul (q : K) (ε.natDegree + 1) δ γ)) := by
      rw [← hδ, operator_C_mul, map_mul (localise q), localise_C, ← h, ← mul_assoc _ _ w, ← map_mul,
        ← map_mul, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]
    rw [hw']
    exact Ideal.mul_mem_left _ _ (hmem _)

/-- **The ideal of a sequence is principal**, generated by an operator with polynomial
coefficients. -/
theorem exists_annihilatingIdeal_eq_span (f : ℕ → K) : ∃ γ : K[X][X],
    annihilatingIdeal q f = Ideal.span {localise q (operator q γ)} := by
  classical
  by_cases h : ∃ d, ∃ γ : K[X][X], γ ≠ 0 ∧ IsRecursion (q : K) f γ ∧ γ.natDegree = d
  · obtain ⟨γ, hγ, hrec, hd⟩ := Nat.find_spec h
    exact ⟨γ, (annihilatingIdeal_eq_span_iff hγ hrec).2 fun β hβ hβf =>
      hd.trans_le (Nat.find_le ⟨β, hβ, hβf, rfl⟩)⟩
  · refine ⟨0, le_antisymm (fun w hw => ?_) ((Ideal.span_singleton_le_iff_mem _).2
      (localise_operator_mem fun n => by simp))⟩
    obtain ⟨s, ε, hs, hε, hw⟩ := mem_annihilatingIdeal.1 hw
    have hε0 : ε = 0 := by_contra fun h0 => h ⟨_, ε, h0, hε, rfl⟩
    have hs' : algebraMap K[X] (RatFunc K) s ≠ 0 := by
      rwa [Ne, IsFractionRing.to_map_eq_zero_iff]
    have : w = SkewPolynomialRing.C _ (algebraMap K[X] (RatFunc K) s)⁻¹ *
        localise q (operator q ε) := by
      rw [← hw, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hs', map_one, one_mul]
    rw [this, hε0]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)

/-- Generators of the ideal of a sequence with polynomial coefficients are proportional. -/
theorem exists_C_mul_eq_of_span_eq {f : ℕ → K} {γ γ' : K[X][X]} (hγ : γ ≠ 0) (hγ' : γ' ≠ 0)
    (hrec : IsRecursion (q : K) f γ)
    (h : annihilatingIdeal q f = Ideal.span {localise q (operator q γ)})
    (h' : annihilatingIdeal q f = Ideal.span {localise q (operator q γ')}) :
    ∃ u v : K[X], u ≠ 0 ∧ v ≠ 0 ∧ C u * γ = C v * γ' := by
  obtain ⟨s, ε, hs, hε, hw⟩ := mem_annihilatingIdeal.1
    (h' ▸ Ideal.mem_span_singleton_self (localise q (operator q γ')))
  have he : C s * γ' = ε := localise_operator_injective (q := q) (by
    simp only
    rw [← hw, operator_C_mul, map_mul, localise_C])
  obtain ⟨w, hw'⟩ := Ideal.mem_span_singleton'.1 (h' ▸ localise_operator_mem hrec)
  obtain ⟨u, v, hu, hv, huv⟩ := recursion_C_mul_eq hrec (he ▸ hε) hγ
    (mul_ne_zero (C_ne_zero.2 hs) hγ') ((annihilatingIdeal_eq_span_iff hγ hrec).1 h)
    (by rw [natDegree_C_mul hs]; exact natDegree_le_of_mul_eq hγ hw')
  exact ⟨u, v * s, hu, mul_ne_zero hv hs, by rw [huv, map_mul, mul_assoc]⟩

/-- The operator of a polynomial over `ℤ[a^±1, q^±1]`, over the field of rational functions in `x`. -/
abbrev rationalOperator (γ : ℤ[T;T⁻¹][T;T⁻¹][X][X]) :
    SkewPolynomialRing (scaleRatFunc (AQField.q ^ 2)) :=
  localise _ (operator _ (γ.map (mapRingHom laurentToAQField)))

/-- **Q-deformed A-polynomials through generators.**  A polynomial is a Q-deformed A-polynomial of
`f` exactly when it is the value at `q = 1` of a generator of the ideal of `f`, normalised to have
coefficients in `ℤ[a^±1, q^±1][x]` without common factor, that kills `f`. -/
theorem isQDeformedAPolynomial_iff {f : ℕ → AQField} {A : ℤ[T;T⁻¹][X][X]} :
    IsQDeformedAPolynomial f A ↔ ∃ γ : ℤ[T;T⁻¹][T;T⁻¹][X][X],
      γ.IsPrimitive ∧ annihilatingIdeal (AQField.q ^ 2) f = Ideal.span {rationalOperator γ} ∧
      IsRecursion ((AQField.q : AQField) ^ 2) f (γ.map (mapRingHom laurentToAQField)) ∧
      A = γ.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1)) := by
  have hinj : Function.Injective (mapRingHom laurentToAQField) :=
    Polynomial.map_injective _ laurentToAQField_injective
  refine exists_congr fun γ => and_congr_right fun hγ => ?_
  have hne : γ.map (mapRingHom laurentToAQField) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).2 hγ.ne_zero
  constructor
  · rintro ⟨hrec, hmin, hA⟩
    refine ⟨(annihilatingIdeal_eq_span_iff hne (by simpa using hrec)).2 fun β hβ hβf => ?_, hrec, hA⟩
    rw [natDegree_map_eq_of_injective hinj]
    exact hmin β hβ (by simpa using hβf)
  · rintro ⟨hspan, hrec, hA⟩
    refine ⟨hrec, fun β hβ hβf => ?_, hA⟩
    rw [← natDegree_map_eq_of_injective hinj]
    exact (annihilatingIdeal_eq_span_iff hne (by simpa using hrec)).1 hspan β hβ (by simpa using hβf)

/-- **Q-deformed A-polynomials as values of generators.**  Let `f` be a sequence that has a
Q-deformed A-polynomial.  Its Q-deformed A-polynomials are the values at `q = 1` of the generators of
the left ideal that the operators killing `f` generate over the rational functions of `x̂`, normalised
to have coefficients in `ℤ[a^±1, q^±1][x]` without common factor. -/
theorem isQDeformedAPolynomial_iff_of_exists {f : ℕ → AQField}
    (h : ∃ A, IsQDeformedAPolynomial f A) {A : ℤ[T;T⁻¹][X][X]} :
    IsQDeformedAPolynomial f A ↔ ∃ γ : ℤ[T;T⁻¹][T;T⁻¹][X][X],
      γ.IsPrimitive ∧ annihilatingIdeal (AQField.q ^ 2) f = Ideal.span {rationalOperator γ} ∧
      A = γ.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1)) := by
  obtain ⟨A₀, h⟩ := h
  obtain ⟨γ₀, hγ₀, hspan₀, hrec₀, -⟩ := isQDeformedAPolynomial_iff.1 h
  rw [isQDeformedAPolynomial_iff]
  refine exists_congr fun γ => and_congr_right fun hγ => and_congr_right fun hspan =>
    ⟨fun h => h.2, fun hA => ⟨?_, hA⟩⟩
  have hinj : Function.Injective (mapRingHom laurentToAQField) :=
    Polynomial.map_injective _ laurentToAQField_injective
  obtain ⟨u, v, hu, hv, huv⟩ := exists_C_mul_eq_of_span_eq
    ((Polynomial.map_ne_zero_iff hinj).2 hγ₀.ne_zero) ((Polynomial.map_ne_zero_iff hinj).2 hγ.ne_zero)
    (by simpa using hrec₀) hspan₀ hspan
  let := laurentToAQField.toAlgebra
  have := isFractionRing_laurentToAQField
  have := uniqueFactorizationMonoid_laurent
  obtain ⟨r, -, rfl⟩ := exists_isUnit_mul_eq hγ₀ hγ hu hv huv
  rw [Polynomial.map_mul, map_C]
  refine isRecursion_iff.2 fun n => ?_
  rw [opValue_C_mul, isRecursion_iff.1 hrec₀ n, mul_zero]

/-- **The Q-deformed A-polynomials of the unknot** are the values at `q = 1` of the normalised
generators of the left ideal of the sequence of its coloured invariants. -/
theorem isQDeformedAPolynomial_unknot_iff {A : ℤ[T;T⁻¹][X][X]} :
    IsQDeformedAPolynomial symmetricUnknotValue A ↔ ∃ γ : ℤ[T;T⁻¹][T;T⁻¹][X][X],
      γ.IsPrimitive ∧
      annihilatingIdeal (AQField.q ^ 2) symmetricUnknotValue = Ideal.span {rationalOperator γ} ∧
      A = γ.map (mapRingHom (LaurentPolynomial.eval₂ (RingHom.id ℤ[T;T⁻¹]) 1)) :=
  isQDeformedAPolynomial_iff_of_exists ⟨_, isQDeformedAPolynomial_unknot⟩

end Homfly.AnnihilatingIdeal
