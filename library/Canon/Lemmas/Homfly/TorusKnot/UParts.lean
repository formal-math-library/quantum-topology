/-
Powers of an auxiliary variable in the coefficients of symmetric functions.
-/
import Canon.Lemmas.Homfly.TorusKnot.ShiftParts

/-!
# Parts of given degree in an auxiliary variable

The insertion argument works over the field `ℂ((u))`.  Here are the parts of given degree in `u`
of its symmetric functions, and the substitution `ħ ↦ u ħ`.

## Main definitions

* `Homfly.TorusKnot.uPart n`: the part of degree `n` in `u`.
* `Homfly.TorusKnot.diag`: the substitution `ħ ↦ u ħ`.

## Main results

* `Homfly.TorusKnot.uPart_mul_map`: constants in `u` pass through.
* `Homfly.TorusKnot.uPart_vertexOp`: operators with constant argument commute with the parts.
* `Homfly.TorusKnot.uPart_varsigma_mul`: the first two parts of a product with `ς(c u)`.
-/

noncomputable section

namespace Homfly.TorusKnot

/-- The constants of `ℂ((u))`. -/
def uConst : ℂ →+* LaurentSeries ℂ :=
  HahnSeries.C

/-- The variable `u`. -/
def uVar : LaurentSeries ℂ :=
  HahnSeries.single 1 1

/-- The coefficient of `u^n` in every coefficient of the coupling. -/
def lcoeff (n : ℤ) : LaurentSeries (LaurentSeries ℂ) →+ LaurentSeries ℂ where
  toFun x := x.map (HahnSeries.coeff.addMonoidHom n)
  map_zero' := by ext e; simp
  map_add' x y := by ext e; simp

/-- The coefficient of `u^n`, one coefficient at a time. -/
theorem coeff_lcoeff (n : ℤ) (x : LaurentSeries (LaurentSeries ℂ)) (e : ℤ) :
    (lcoeff n x).coeff e = (x.coeff e).coeff n := rfl

/-- A constant in `u` passes through. -/
theorem lcoeff_map_mul (n : ℤ) (c : LaurentSeries ℂ) (x : LaurentSeries (LaurentSeries ℂ)) :
    lcoeff n (laurentMap uConst c * x) = c * lcoeff n x := by
  ext e
  have h1 : (laurentMap uConst c).support ⊆ c.support := fun i hi => by
    simp only [HahnSeries.mem_support, ne_eq] at hi ⊢
    exact fun h => hi (show uConst (c.coeff i) = 0 by rw [h, map_zero])
  have h2 : (lcoeff n x).support ⊆ x.support := fun i hi => by
    simp only [HahnSeries.mem_support, coeff_lcoeff, ne_eq] at hi ⊢
    exact fun h => hi (by rw [h, HahnSeries.coeff_zero])
  rw [coeff_lcoeff, HahnSeries.coeff_mul_left' c.isPWO_support h1,
    HahnSeries.coeff_mul_right' x.isPWO_support h2,
    ← HahnSeries.coeff.addMonoidHom_apply, map_sum]
  refine Finset.sum_congr rfl fun ij _ => ?_
  show (HahnSeries.C (c.coeff ij.1) * x.coeff ij.2).coeff n = _
  rw [HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]
  rfl

/-- The symmetric function with the coefficients of `u^n`. -/
def uPartFun (n : ℤ) (H : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ))) :
    MvPolynomial ℕ (LaurentSeries ℂ) :=
  H.support.sum fun ν => MvPolynomial.monomial ν (lcoeff n (MvPolynomial.coeff ν H))

/-- The coefficients of `uPartFun`. -/
theorem coeff_uPartFun (n : ℤ) (ν : ℕ →₀ ℕ)
    (H : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ))) :
    MvPolynomial.coeff ν (uPartFun n H) = lcoeff n (MvPolynomial.coeff ν H) := by
  classical
  simp only [uPartFun, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, Finset.sum_ite_eq',
    MvPolynomial.mem_support_iff]
  split_ifs with h
  · rfl
  · rw [not_not.1 h, map_zero]

/-- The symmetric function with the coefficients of `u^n`, as an additive map. -/
def uPart (n : ℤ) :
    MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ)) →+ MvPolynomial ℕ (LaurentSeries ℂ) where
  toFun := uPartFun n
  map_zero' := by simp [uPartFun]
  map_add' H H' := MvPolynomial.ext _ _ fun ν => by
    rw [MvPolynomial.coeff_add, coeff_uPartFun, coeff_uPartFun, coeff_uPartFun,
      MvPolynomial.coeff_add, map_add]

/-- The coefficients of a part. -/
theorem coeff_uPart (n : ℤ) (ν : ℕ →₀ ℕ) (H : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ))) :
    MvPolynomial.coeff ν (uPart n H) = lcoeff n (MvPolynomial.coeff ν H) :=
  coeff_uPartFun n ν H

/-- The part of a single monomial. -/
theorem uPart_monomial (n : ℤ) (ν : ℕ →₀ ℕ) (x : LaurentSeries (LaurentSeries ℂ)) :
    uPart n (MvPolynomial.monomial ν x) = MvPolynomial.monomial ν (lcoeff n x) := by
  classical
  refine MvPolynomial.ext _ _ fun μ => ?_
  rw [coeff_uPart, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
  split_ifs <;> simp

/-- A symmetric function free of `u` passes through. -/
theorem uPart_mul_map (n : ℤ) (H : MvPolynomial ℕ (LaurentSeries ℂ))
    (X : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ))) :
    uPart n (mapCoeff uConst H * X) = H * uPart n X := by
  induction H using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, map_add, hp, hq, add_mul]
  | monomial μ c =>
    induction X using MvPolynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add, mul_add]
    | monomial ν x =>
      rw [mapCoeff, MvPolynomial.map_monomial, MvPolynomial.monomial_mul, uPart_monomial,
        uPart_monomial, MvPolynomial.monomial_mul, lcoeff_map_mul]

/-- The part of a constant times a symmetric function free of `u`. -/
theorem uPart_C_mul_map (n : ℤ) (x : LaurentSeries (LaurentSeries ℂ))
    (H : MvPolynomial ℕ (LaurentSeries ℂ)) :
    uPart n (MvPolynomial.C x * mapCoeff uConst H) = MvPolynomial.C (lcoeff n x) * H := by
  rw [mul_comm, uPart_mul_map, MvPolynomial.C_apply, uPart_monomial, mul_comm]
  rfl

/-- An additive map that is linear over the constants is determined on symmetric functions free
of `u`. -/
theorem uPart_eq_of_map {φ : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ)) →+
      MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ))}
    {ψ : MvPolynomial ℕ (LaurentSeries ℂ) →+ MvPolynomial ℕ (LaurentSeries ℂ)}
    (hφ : ∀ x H, φ (MvPolynomial.C x * mapCoeff uConst H) =
      MvPolynomial.C x * mapCoeff uConst (ψ H))
    (hψ : ∀ c H, ψ (MvPolynomial.C c * H) = MvPolynomial.C c * ψ H)
    (n : ℤ) (X : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ))) :
    uPart n (φ X) = ψ (uPart n X) := by
  induction X using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial ν x =>
    have h : MvPolynomial.monomial ν x =
        MvPolynomial.C x * mapCoeff uConst (MvPolynomial.monomial ν (1 : LaurentSeries ℂ)) := by
      rw [mapCoeff, MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial]
      exact congrArg _ (mul_one x).symm
    rw [h, hφ, uPart_C_mul_map, uPart_C_mul_map, hψ]

/-- Operators with a constant argument commute with the parts. -/
theorem uPart_vertexOp (n : ℤ) (a : ℂ) (m : ℤ)
    (X : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ))) :
    uPart n (vertexOp (uConst a) m X) = vertexOp a m (uPart n X) :=
  uPart_eq_of_map (φ := vertexOp (uConst a) m) (ψ := vertexOp a m)
    (fun x H => by rw [vertexOp_C_mul, mapCoeff_vertexOp]) (fun c H => vertexOp_C_mul _ _ _ _) n X

/-- The substitution `ħ ↦ u ħ`. -/
def diag : LaurentSeries ℂ →+* LaurentSeries (LaurentSeries ℂ) where
  toFun x :=
    { coeff := fun e => HahnSeries.single e (x.coeff e)
      isPWO_support' := x.isPWO_support.mono fun e he h => he (by simp [h]) }
  map_one' := by
    refine HahnSeries.ext (funext fun e => ?_)
    rw [HahnSeries.coeff_one]
    show HahnSeries.single e ((1 : LaurentSeries ℂ).coeff e) = _
    rw [HahnSeries.coeff_one]
    split_ifs with h <;> simp [h]
  map_zero' := by
    refine HahnSeries.ext (funext fun e => ?_)
    simp
  map_add' x y := by
    refine HahnSeries.ext (funext fun e => ?_)
    simp
  map_mul' x y := by
    classical
    refine HahnSeries.ext (funext fun e => ?_)
    show HahnSeries.single.addMonoidHom e ((x * y).coeff e) = _
    rw [HahnSeries.coeff_mul, HahnSeries.coeff_mul, map_sum]
    refine Finset.sum_congr ?_ fun ij hij => ?_
    · ext ij
      simp
    · simp only [Finset.mem_antidiagonal] at hij
      show HahnSeries.single e (x.coeff ij.1 * y.coeff ij.2) =
        HahnSeries.single ij.1 (x.coeff ij.1) * HahnSeries.single ij.2 (y.coeff ij.2)
      rw [HahnSeries.single_mul_single, hij.2.2]

/-- The coefficients after the substitution. -/
theorem coeff_diag (x : LaurentSeries ℂ) (e : ℤ) :
    (diag x).coeff e = HahnSeries.single e (x.coeff e) := rfl

/-- The parts after the substitution. -/
theorem lcoeff_diag (n : ℤ) (x : LaurentSeries ℂ) :
    lcoeff n (diag x) = HahnSeries.single n (x.coeff n) := by
  ext e
  rw [coeff_lcoeff, coeff_diag, HahnSeries.coeff_single, HahnSeries.coeff_single]
  split_ifs with h1 h2 h2 <;> simp_all

/-- A homomorphism carries a rational multiple, and its negative, to the multiples of the image. -/
theorem map_smul_mul {A B : Type*} [CommRing A] [Algebra ℚ A] [CommRing B] [Algebra ℚ B]
    (φ : A →+* B) (q : ℚ) (a : A) (u : B) :
    φ (q • a) * u = q • (φ a * u) ∧ φ (-(q • a)) * u = -(q • (φ a * u)) := by
  have h : φ (q • a) * u = q • (φ a * u) := by
    rw [map_rat_smul, smul_mul_assoc]
  exact ⟨h, by rw [map_neg, neg_mul, h]⟩

/-- The substitution carries `ς(c)` to `ς(c u)`. -/
theorem diag_varsigma (c : ℂ) : diag (varsigma c) = varsigma (uConst c * uVar) := by
  have h : ∀ b : ℂ, diag (expPow b) = expPow (uConst b * uVar) := fun b => by
    refine HahnSeries.ext (funext fun e => ?_)
    rw [coeff_diag]
    rcases lt_or_ge e 0 with he | he
    · rw [expPow, expPow, HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
        HahnSeries.embDomain_of_notMem_range, HahnSeries.embDomain_of_notMem_range, map_zero] <;>
      · rintro ⟨j, hj⟩
        simp at hj
        omega
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le he
      rw [coeff_expPow, coeff_expPow, uVar, uConst, HahnSeries.C_apply,
        HahnSeries.single_mul_single, HahnSeries.single_pow, zero_add, mul_one]
      have hq : ∀ q : ℚ, algebraMap ℚ (LaurentSeries ℂ) q =
          HahnSeries.single 0 (algebraMap ℚ ℂ q) := fun q =>
        RingHom.congr_fun (Subsingleton.elim (algebraMap ℚ (LaurentSeries ℂ))
          ((HahnSeries.C (Γ := ℤ)).comp (algebraMap ℚ ℂ))) q
      simp [hq, HahnSeries.single_mul_single]
  obtain ⟨h₁, h₂⟩ := map_smul_mul (A := ℂ) (B := LaurentSeries ℂ) uConst (2⁻¹ : ℚ) c uVar
  rw [varsigma, varsigma, map_sub, h, h, h₁, h₂]

/-- The parts of `x` below `d` vanish. -/
def LBound (d : ℤ) (x : LaurentSeries (LaurentSeries ℂ)) : Prop :=
  ∀ e n, n < d → (x.coeff e).coeff n = 0

/-- The parts of the symmetric function below `d` vanish. -/
def UBound (d : ℤ) (X : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ))) : Prop :=
  ∀ n < d, uPart n X = 0

/-- A bound holds for each coefficient. -/
theorem UBound.coeff {d : ℤ} {X : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ))}
    (hX : UBound d X) (ν : ℕ →₀ ℕ) : LBound d (MvPolynomial.coeff ν X) := fun e n hn => by
  rw [← coeff_lcoeff, ← coeff_uPart, hX n hn, MvPolynomial.coeff_zero, HahnSeries.coeff_zero]

/-- The product of an element of order `3` with an element of order `d` has order `3 + d`. -/
theorem lcoeff_diag_mul_eq_zero {y : LaurentSeries ℂ} (hy : ∀ e < 3, y.coeff e = 0)
    {x : LaurentSeries (LaurentSeries ℂ)} {d n : ℤ} (hx : LBound d x) (hn : n < 3 + d) :
    lcoeff n (diag y * x) = 0 := by
  ext e
  rw [coeff_lcoeff, HahnSeries.coeff_mul, ← HahnSeries.coeff.addMonoidHom_apply, map_sum,
    HahnSeries.coeff_zero]
  refine Finset.sum_eq_zero fun ij _ => ?_
  rw [HahnSeries.coeff.addMonoidHom_apply, coeff_diag, HahnSeries.coeff_single_mul]
  rcases lt_or_ge ij.1 3 with h | h
  · rw [hy _ h, zero_mul]
  · rw [hx _ _ (by omega), mul_zero]

/-- The low coefficients of `ς(c)`. -/
theorem coeff_varsigma_sub_single (c : ℂ) {e : ℤ} (he : e < 3) :
    (varsigma c - HahnSeries.single 1 c).coeff e = 0 := by
  rcases lt_or_ge e 0 with h | h
  · rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne (by omega), sub_zero, varsigma,
      HahnSeries.coeff_sub, expPow, expPow, HahnSeries.ofPowerSeries_apply,
      HahnSeries.ofPowerSeries_apply, HahnSeries.embDomain_of_notMem_range,
      HahnSeries.embDomain_of_notMem_range, sub_zero] <;>
    · rintro ⟨j, hj⟩
      simp at hj
      omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le h
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · rw [HahnSeries.coeff_sub, varsigma, HahnSeries.coeff_sub, coeff_expPow, coeff_expPow]
      simp
    · rw [HahnSeries.coeff_sub, coeff_varsigma_one]
      simp
    · rw [HahnSeries.coeff_sub, varsigma, HahnSeries.coeff_sub, coeff_expPow, coeff_expPow,
        HahnSeries.coeff_single_of_ne (by omega)]
      simp

/-- The first parts of a product with `ς(c u)`. -/
theorem uPart_varsigma_mul (c : ℂ) {X : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ))}
    (hX : UBound (-1) X) {n : ℤ} (hn : n < 2) :
    uPart n (MvPolynomial.C (varsigma (uConst c * uVar)) * X) =
      MvPolynomial.C (HahnSeries.single 1 c) * uPart (n - 1) X := by
  refine MvPolynomial.ext _ _ fun ν => ?_
  rw [coeff_uPart, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul, coeff_uPart,
    ← diag_varsigma, ← sub_add_cancel (varsigma c) (HahnSeries.single 1 c), map_add, add_mul,
    map_add, lcoeff_diag_mul_eq_zero (fun e he => coeff_varsigma_sub_single c he) (hX.coeff ν)
      (by omega), zero_add]
  ext e
  rw [coeff_lcoeff, show diag (HahnSeries.single 1 c) = HahnSeries.single 1 (HahnSeries.single 1 c)
      from HahnSeries.ext (funext fun i => by
        rw [coeff_diag, HahnSeries.coeff_single, HahnSeries.coeff_single]
        split_ifs with h <;> simp [h]),
    HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul, HahnSeries.coeff_single_mul,
    coeff_lcoeff]

end Homfly.TorusKnot
