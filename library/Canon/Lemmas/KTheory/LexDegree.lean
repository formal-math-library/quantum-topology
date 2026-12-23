import Canon.RingTheory.KTheory.Steinberg
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.MonomialOrder

/-!
# Leading exponents of rational functions and linear forms on `K₂`

For a monomial order on the exponents of polynomials in the variables `σ` over an integral domain
`R`, the leading exponent of a product of nonzero polynomials is the sum of the leading exponents
of the factors. So the leading exponent of the numerator minus that of the denominator is a
homomorphism `MonomialOrder.fractionDegree` from the multiplicative group of the field of
rational functions to the integer vectors `σ →₀ ℤ`. For a rational function `x ≠ 0, 1`, either
the vector of `1 - x` vanishes, or it is the vector of `x`, or the vector of `x` vanishes.

Two homomorphisms `v, w` from the multiplicative group of a field `F` to `ℤ` with
`v (1 - x) * w x = w (1 - x) * v x` for all `x ≠ 0, 1` give the homomorphism
`AddCommGroup.ExteriorSquare.MatsumotoK2.ofPairing` from `K₂(F)`, in Matsumoto's presentation, to
`ℤ` that sends the class of `f ⊗ g` to `v f * w g - w f * v g`. For two variables `a`, `b` the
coordinates `a` and `b` of the leading exponent are such a pair: this is
`MonomialOrder.symbolForm`, with value `1` on the class of `X a ⊗ X b` when `a ≠ b`.
-/

noncomputable section

open TensorProduct Additive

namespace AddCommGroup.ExteriorSquare.MatsumotoK2

variable {F : Type*} [Field F]

/-- The homomorphism `K₂(F) → ℤ` given by two homomorphisms `v, w : F* → ℤ` such that
`v (1 - x) * w x = w (1 - x) * v x` for every `x ≠ 0, 1`: it sends the class of `f ⊗ g` to
`v f * w g - w f * v g`. -/
def ofPairing (v w : Additive Fˣ →+ ℤ)
    (h : ∀ (x : Fˣ) (hx : (1 : F) - x ≠ 0), v (ofMul (Units.mk0 (1 - (x : F)) hx)) * w (ofMul x) =
      w (ofMul (Units.mk0 (1 - (x : F)) hx)) * v (ofMul x)) :
    MatsumotoK2 F →+ ℤ :=
  QuotientAddGroup.lift _
    (QuotientAddGroup.lift _
      (TensorProduct.liftAddHom
        (AddMonoidHom.mk' (fun f => (AddMonoidHom.mulLeft (v f)).comp w -
            (AddMonoidHom.mulLeft (w f)).comp v) fun f g => by
          refine AddMonoidHom.ext fun c => ?_
          simp only [map_add, AddMonoidHom.sub_apply, AddMonoidHom.coe_comp,
            AddMonoidHom.coe_mulLeft, Function.comp_apply, AddMonoidHom.add_apply]
          ring)
        fun r f g => by
          simp only [map_zsmul, AddMonoidHom.mk'_apply, AddMonoidHom.sub_apply,
            AddMonoidHom.smul_apply, AddMonoidHom.coe_comp, AddMonoidHom.coe_mulLeft,
            Function.comp_apply, smul_eq_mul])
      ((AddSubgroup.closure_le _).2 (by
        rintro _ ⟨f, g, rfl⟩
        simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_add, TensorProduct.liftAddHom_tmul,
          AddMonoidHom.mk'_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
          AddMonoidHom.coe_mulLeft]
        ring)))
    ((AddSubgroup.closure_le _).2 (by
      rintro _ ⟨x, hx, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, QuotientAddGroup.lift_mk,
        TensorProduct.liftAddHom_tmul, AddMonoidHom.mk'_apply, AddMonoidHom.sub_apply,
        AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft]
      rw [h x hx, sub_self]))

/-- The value of the homomorphism of a pair `v, w` on the class of `f ⊗ g`. -/
theorem ofPairing_mk (v w : Additive Fˣ →+ ℤ)
    (h : ∀ (x : Fˣ) (hx : (1 : F) - x ≠ 0), v (ofMul (Units.mk0 (1 - (x : F)) hx)) * w (ofMul x) =
      w (ofMul (Units.mk0 (1 - (x : F)) hx)) * v (ofMul x)) (f g : Additive Fˣ) :
    ofPairing v w h (QuotientAddGroup.mk (QuotientAddGroup.mk (f ⊗ₜ[ℤ] g))) =
      v f * w g - w f * v g :=
  rfl

end AddCommGroup.ExteriorSquare.MatsumotoK2

namespace MonomialOrder

open MvPolynomial AddCommGroup.ExteriorSquare

variable {σ : Type*} (m : MonomialOrder σ) {R : Type*} [CommRing R] [IsDomain R]

/-- Every nonzero rational function is the quotient of two nonzero polynomials. -/
theorem exists_mul_algebraMap_eq (u : (FractionRing (MvPolynomial σ R))ˣ) :
    ∃ p q : MvPolynomial σ R, p ≠ 0 ∧ q ≠ 0 ∧
      (u : FractionRing (MvPolynomial σ R)) * algebraMap _ _ q = algebraMap _ _ p := by
  obtain ⟨p, q, hq, h⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ R)
    (u : FractionRing (MvPolynomial σ R))
  have hq0 : algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (nonZeroDivisors.ne_zero hq)
  refine ⟨p, q, ?_, nonZeroDivisors.ne_zero hq, ?_⟩
  · rintro rfl
    rw [map_zero, zero_div] at h
    exact u.ne_zero h.symm
  · rw [← h, div_mul_cancel₀ _ hq0]

/-- Two ways of writing a rational function as a quotient of nonzero polynomials give the same
difference of leading exponents. -/
theorem degree_sub_degree_eq {u : (FractionRing (MvPolynomial σ R))ˣ}
    {p q p' q' : MvPolynomial σ R} (hp : p ≠ 0) (hq : q ≠ 0) (hp' : p' ≠ 0) (hq' : q' ≠ 0)
    (h : (u : FractionRing (MvPolynomial σ R)) * algebraMap _ _ q = algebraMap _ _ p)
    (h' : (u : FractionRing (MvPolynomial σ R)) * algebraMap _ _ q' = algebraMap _ _ p') :
    Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) (m.degree p) -
        Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) (m.degree q) =
      Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) (m.degree p') -
        Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) (m.degree q') := by
  have key : p * q' = p' * q := by
    apply IsFractionRing.injective (MvPolynomial σ R) (FractionRing (MvPolynomial σ R))
    rw [map_mul, map_mul, ← h, ← h']
    ring
  have hd := congrArg (fun e => Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
    (m.degree e)) key
  simp only [degree_mul hp hq', degree_mul hp' hq, map_add] at hd
  rw [sub_eq_sub_iff_add_eq_add, hd]

/-- The leading exponent of a nonzero rational function for the monomial order `m`, as a
function: the leading exponent of a numerator minus that of its denominator. -/
def fractionDegreeAux (u : (FractionRing (MvPolynomial σ R))ˣ) : σ →₀ ℤ :=
  Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
      (m.degree (Classical.choose (exists_mul_algebraMap_eq u))) -
    Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ)
      (m.degree (Classical.choose (Classical.choose_spec (exists_mul_algebraMap_eq u))))

/-- The leading exponent of a rational function does not depend on the numerator and
denominator. -/
theorem fractionDegreeAux_eq {u : (FractionRing (MvPolynomial σ R))ˣ} {p q : MvPolynomial σ R}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (u : FractionRing (MvPolynomial σ R)) * algebraMap _ _ q = algebraMap _ _ p) :
    fractionDegreeAux m u = Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) (m.degree p) -
      Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) (m.degree q) :=
  degree_sub_degree_eq m
    (Classical.choose_spec (Classical.choose_spec (exists_mul_algebraMap_eq u))).1
    (Classical.choose_spec (Classical.choose_spec (exists_mul_algebraMap_eq u))).2.1 hp hq
    (Classical.choose_spec (Classical.choose_spec (exists_mul_algebraMap_eq u))).2.2 h

/-- The leading exponent of a nonzero rational function for the monomial order `m`: the leading
exponent of the numerator minus that of the denominator, a homomorphism from the multiplicative
group of the field of rational functions to the integer vectors. -/
def fractionDegree : Additive (FractionRing (MvPolynomial σ R))ˣ →+ (σ →₀ ℤ) where
  toFun u := fractionDegreeAux m (toMul u)
  map_zero' := by
    rw [toMul_zero, fractionDegreeAux_eq m (p := 1) (q := 1) one_ne_zero one_ne_zero
      (by rw [Units.val_one, one_mul]), sub_self]
  map_add' u v := by
    obtain ⟨p₁, q₁, hp₁, hq₁, h₁⟩ := exists_mul_algebraMap_eq (toMul u)
    obtain ⟨p₂, q₂, hp₂, hq₂, h₂⟩ := exists_mul_algebraMap_eq (toMul v)
    rw [toMul_add, fractionDegreeAux_eq m (mul_ne_zero hp₁ hp₂) (mul_ne_zero hq₁ hq₂)
      (by rw [Units.val_mul, map_mul, map_mul, ← h₁, ← h₂]; ring),
      fractionDegreeAux_eq m hp₁ hq₁ h₁, fractionDegreeAux_eq m hp₂ hq₂ h₂,
      degree_mul hp₁ hp₂, degree_mul hq₁ hq₂, map_add, map_add]
    abel

/-- The leading exponent of a quotient of two nonzero polynomials. -/
theorem fractionDegree_eq {u : (FractionRing (MvPolynomial σ R))ˣ} {p q : MvPolynomial σ R}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (h : (u : FractionRing (MvPolynomial σ R)) * algebraMap _ _ q = algebraMap _ _ p) :
    m.fractionDegree (ofMul u) =
      Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) (m.degree p) -
        Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ) (m.degree q) :=
  fractionDegreeAux_eq m hp hq h

/-- The leading exponent of a variable `X a`, as a rational function, is the basis vector of
`a`. -/
theorem fractionDegree_X (a : σ) {u : (FractionRing (MvPolynomial σ R))ˣ}
    (h : (u : FractionRing (MvPolynomial σ R)) = algebraMap (MvPolynomial σ R) _ (X a)) :
    m.fractionDegree (ofMul u) = Finsupp.single a 1 := by
  rw [fractionDegree_eq m (p := X a) (q := 1) (X_ne_zero a) one_ne_zero
    (by rw [map_one, mul_one, h]), degree_one, map_zero, sub_zero, degree_X]
  simp

/-- For a rational function `x ≠ 0, 1`, either the leading exponent of `1 - x` vanishes, or it is
the leading exponent of `x`, or the leading exponent of `x` vanishes. -/
theorem fractionDegree_one_sub (x : (FractionRing (MvPolynomial σ R))ˣ)
    (hx : (1 : FractionRing (MvPolynomial σ R)) - x ≠ 0) :
    m.fractionDegree (ofMul (Units.mk0 (1 - (x : FractionRing (MvPolynomial σ R))) hx)) = 0 ∨
      m.fractionDegree (ofMul (Units.mk0 (1 - (x : FractionRing (MvPolynomial σ R))) hx)) =
        m.fractionDegree (ofMul x) ∨ m.fractionDegree (ofMul x) = 0 := by
  obtain ⟨p, q, hp, hq, h⟩ := exists_mul_algebraMap_eq x
  have hqp : q - p ≠ 0 := by
    intro h0
    rw [sub_eq_zero.1 h0] at h
    exact hx (sub_eq_zero.2 (mul_right_cancel₀
      ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hp) (by rw [one_mul, h])))
  have h' : ((Units.mk0 (1 - (x : FractionRing (MvPolynomial σ R))) hx :
      (FractionRing (MvPolynomial σ R))ˣ) : FractionRing (MvPolynomial σ R)) *
        algebraMap _ _ q = algebraMap _ _ (q - p) := by
    rw [Units.val_mk0, map_sub, ← h]
    ring
  rw [fractionDegree_eq m hqp hq h', fractionDegree_eq m hp hq h]
  rcases lt_trichotomy (m.toSyn (m.degree p)) (m.toSyn (m.degree q)) with hlt | heq | hgt
  · left
    rw [degree_sub_of_lt hlt, sub_self]
  · right; right
    rw [m.toSyn.injective heq, sub_self]
  · right; left
    rw [← neg_sub p q, degree_neg, degree_sub_of_lt hgt]

/-- The homomorphism `K₂ → ℤ` of two variables `a`, `b` and a monomial order, on the field of
rational functions in the variables `σ`: it sends the class of `f ⊗ g` to
`v_a f * v_b g - v_b f * v_a g`, for the coordinates `v_a`, `v_b` of the leading exponent. -/
def symbolForm (a b : σ) : MatsumotoK2 (FractionRing (MvPolynomial σ R)) →+ ℤ :=
  MatsumotoK2.ofPairing ((Finsupp.applyAddHom a).comp (m.fractionDegree (R := R)))
    ((Finsupp.applyAddHom b).comp (m.fractionDegree (R := R))) fun x hx => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, Finsupp.applyAddHom_apply]
      rcases fractionDegree_one_sub m x hx with h | h | h
      · rw [h, Finsupp.zero_apply, Finsupp.zero_apply, zero_mul, zero_mul]
      · rw [h, mul_comm]
      · rw [h, Finsupp.zero_apply, Finsupp.zero_apply, mul_zero, mul_zero]

/-- The value of the form of two variables on the class of `f ⊗ g`. -/
theorem symbolForm_mk (a b : σ) (f g : Additive (FractionRing (MvPolynomial σ R))ˣ) :
    m.symbolForm a b (QuotientAddGroup.mk (QuotientAddGroup.mk (f ⊗ₜ[ℤ] g))) =
      m.fractionDegree f a * m.fractionDegree g b - m.fractionDegree f b * m.fractionDegree g a :=
  MatsumotoK2.ofPairing_mk _ _ _ f g

end MonomialOrder
