/-
The sign representation of the rank-one q-difference operators.
-/
import Canon.Lemmas.FurtherNotions.RankOneDAHA.Spherical
import Mathlib.RingTheory.Polynomial.Chebyshev

/-!
# The sign representation of the q-difference operators

The algebra `D_q` has a second action on the rational functions in `X`, with the involution acting
by `f(X) ↦ -f(X⁻¹)` and the shift by `f(X) ↦ -f(q⁻² X)`. The product `s Y` acts as in the first
one, so the Demazure–Lusztig operator `T₀` preserves the Laurent polynomials here too, and the
deformed algebra acts on them. The vector `X - X⁻¹`, which `s` fixes, is an eigenvector of the
Askey–Wilson operator.

## Main definitions

* `FurtherNotions.RankOneDAHA.signAction q`: the action of `D_q` with signs.

## Main results

* `FurtherNotions.RankOneDAHA.exists_signAction_eq`: the deformed algebra preserves the polynomials.
* `FurtherNotions.RankOneDAHA.signAction_askeyWilson`: the eigenvector `X - X⁻¹`.
-/

open Skein LaurentPolynomial DAHA.RankOne

noncomputable section

namespace FurtherNotions.RankOneDAHA

variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The automorphism of the quantum torus that changes the sign of `Y`. -/
def torusTwist : QuantumTorus R q detForm →ₐ[R] QuantumTorus R q detForm :=
  QuantumTorus.lift (fun v => (((-1) ^ v.2 : Rˣ) : R) • QuantumTorus.e q detForm v)
    (fun v w => by
      rw [smul_mul_smul_comm, QuantumTorus.e_mul_e, smul_smul, smul_smul, ← Units.val_mul,
        ← zpow_add, mul_comm, Prod.snd_add])
    (by simp [QuantumTorus.e_zero])

/-- The value of the sign change on a monomial. -/
theorem torusTwist_e (v : ℤ × ℤ) : torusTwist q (QuantumTorus.e q detForm v) =
    (((-1) ^ v.2 : Rˣ) : R) • QuantumTorus.e q detForm v :=
  QuantumTorus.lift_e _ _ _ v

/-- The sign change commutes with the inversion. -/
theorem torusTwist_sigma (x : QuantumTorus R q detForm) :
    torusTwist q (QuantumTorus.sigma q detForm x) =
      QuantumTorus.sigma q detForm (torusTwist q x) := by
  refine LinearMap.congr_fun (f := (torusTwist q).toLinearMap ∘ₗ
    (QuantumTorus.sigma q detForm).toLinearMap) (g := (QuantumTorus.sigma q detForm).toLinearMap ∘ₗ
      (torusTwist q).toLinearMap) (QuantumTorus.linearMap_ext fun v => ?_) x
  have h : (-1 : Rˣ) ^ (-v.2) = (-1) ^ v.2 := by rw [zpow_neg, ← inv_zpow, inv_neg_one]
  show torusTwist q (QuantumTorus.sigma q detForm (QuantumTorus.e q detForm v)) =
    QuantumTorus.sigma q detForm (torusTwist q (QuantumTorus.e q detForm v))
  rw [QuantumTorus.sigma_e, torusTwist_e, torusTwist_e, map_smul, QuantumTorus.sigma_e,
    Prod.snd_neg, h]

/-- The group of order two, its non-trivial element going to `-s`. -/
def signInvolution : Multiplicative (ZMod 2) →* CrossedProduct R q where
  toFun g := if g = 1 then 1 else -s q
  map_one' := if_pos rfl
  map_mul' g h := by
    have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
    have h2 : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := by
      decide
    have key : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := fun g =>
      (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd
    rcases key g with rfl | rfl <;> rcases key h with rfl | rfl <;>
      simp [h1, h2, s_mul_s]

/-- The automorphism of the crossed product that changes the signs of `s` and `Y`. -/
def signTwist : CrossedProduct R q →ₐ[R] CrossedProduct R q :=
  SkewMonoidAlgebra.liftNCAlgHom ((ofTorus q).comp (torusTwist q)) (signInvolution q)
    fun {x y} => by
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y.toAdd with hy | hy
      · rw [show y = 1 from hy, one_smul, map_one, mul_one, one_mul]
      · rw [show y = Multiplicative.ofAdd 1 from hy]
        show ofTorus q (torusTwist q (QuantumTorus.sigma q detForm x)) * -s q =
          -s q * ofTorus q (torusTwist q x)
        rw [torusTwist_sigma, mul_neg, neg_mul, s_mul_ofTorus]

/-- The sign change on the quantum torus. -/
theorem signTwist_ofTorus (x : QuantumTorus R q detForm) :
    signTwist q (ofTorus q x) = ofTorus q (torusTwist q x) := by
  rw [signTwist, ofTorus_apply]
  simp [SkewMonoidAlgebra.liftNCAlgHom, SkewMonoidAlgebra.liftNCRingHom]

/-- The sign change on the involution. -/
theorem signTwist_s : signTwist q (s q) = -s q := by
  rw [signTwist, s]
  simp [SkewMonoidAlgebra.liftNCAlgHom, SkewMonoidAlgebra.liftNCRingHom]
  rfl

/-- The sign change on the shift. -/
theorem signTwist_Y : signTwist q (Y q) = -Y q := by
  rw [Y, signTwist_ofTorus, torusTwist_e]
  simp

/-- Polynomials in `X` keep their signs. -/
theorem signTwist_evalX (f : R[T;T⁻¹]) : signTwist q (evalX q f) = evalX q f := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, hf, hg]
  | C_mul_T n a =>
    rw [← smul_eq_C_mul, map_smul, map_smul, evalX_T, signTwist_ofTorus, torusTwist_e]
    simp

variable [IsDomain R]

/-- The algebra `D_q` acts on rational functions with signs: polynomials in `X` by multiplication,
`s` by `f(X) ↦ -f(X⁻¹)` and `Y` by `f(X) ↦ -f(q⁻² X)`. -/
def signAction : DifferenceAlgebra R q →ₐ[R] Module.End R (FractionRing R[T;T⁻¹]) where
  __ := OreLocalization.universalHom
    (((crossedAction q).comp (signTwist q) : CrossedProduct R q →ₐ[R] _) : CrossedProduct R q →+* _)
    (IsUnit.liftRight (((crossedAction q).comp (signTwist q) :
      CrossedProduct R q →* _).comp (polynomialsInX q).subtype)
      fun a => by
        obtain ⟨f, -, e⟩ := (mem_polynomialsInX_iff q).1 a.2
        have h := isUnit_crossedAction q a
        rw [← e] at h
        show IsUnit (crossedAction q (signTwist q (a : CrossedProduct R q)))
        rwa [← e, signTwist_evalX]) (fun _ => rfl)
  commutes' r := (OreLocalization.universalHom_commutes _ _ _).trans
    (((crossedAction q).comp (signTwist q)).commutes r)

/-- On the crossed product it is the first action after the change of signs. -/
theorem signAction_toDifferenceAlgebra (a : CrossedProduct R q) :
    signAction q (toDifferenceAlgebra q a) = crossedAction q (signTwist q a) :=
  OreLocalization.universalHom_commutes _ _ _

/-- Polynomials in `X` act by multiplication. -/
theorem signAction_evalX (f : R[T;T⁻¹]) (x : FractionRing R[T;T⁻¹]) :
    signAction q (toDifferenceAlgebra q (evalX q f)) x = ofPolynomial R f * x := by
  rw [signAction_toDifferenceAlgebra, signTwist_evalX, crossedAction_evalX]

/-- The involution inverts the variable, with a sign. -/
theorem signAction_s (f : R[T;T⁻¹]) :
    signAction q (toDifferenceAlgebra q (s q)) (ofPolynomial R f) =
      -ofPolynomial R (invert f) := by
  rw [signAction_toDifferenceAlgebra, signTwist_s, map_neg, LinearMap.neg_apply,
    ← rationalAction_toDifferenceAlgebra, rationalAction_s]

/-- The shift scales the variable by `q⁻²`, with a sign. -/
theorem signAction_Y (f : R[T;T⁻¹]) :
    signAction q (toDifferenceAlgebra q (Y q)) (ofPolynomial R f) =
      -ofPolynomial R (scaleVar (q ^ (-2 : ℤ)) f) := by
  rw [signAction_toDifferenceAlgebra, signTwist_Y, map_neg, LinearMap.neg_apply,
    ← rationalAction_toDifferenceAlgebra, rationalAction_Y]

/-- The operator `T₀` acts as without signs. -/
theorem signAction_affineHeckeOperator (t₁ t₂ : Rˣ) :
    signAction q (affineHeckeOperator q t₁ t₂) = rationalAction q (affineHeckeOperator q t₁ t₂) := by
  have hX : ∀ f : R[T;T⁻¹], signAction q (toDifferenceAlgebra q (evalX q f)) =
      rationalAction q (toDifferenceAlgebra q (evalX q f)) := fun f => by
    rw [signAction_toDifferenceAlgebra, signTwist_evalX, rationalAction_toDifferenceAlgebra]
  have hsY : signAction q (toDifferenceAlgebra q (s q * Y q)) =
      rationalAction q (toDifferenceAlgebra q (s q * Y q)) := by
    rw [signAction_toDifferenceAlgebra, map_mul (signTwist q), signTwist_s, signTwist_Y,
      neg_mul_neg, rationalAction_toDifferenceAlgebra]
  have hu : ∀ (f : R[T;T⁻¹]) (hf : f ≠ 0), signAction q (overPolynomial q f hf) =
      rationalAction q (overPolynomial q f hf) := fun f hf => by
    obtain ⟨h, h'⟩ := toDifferenceAlgebra_evalX_mul_overPolynomial q f hf
    refine left_inv_eq_right_inv (a := rationalAction q (toDifferenceAlgebra q (evalX q f))) ?_ ?_
    · rw [← hX, ← map_mul, h, map_one]
    · rw [← map_mul, h', map_one]
  have h : signAction q (overPolynomial q (((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1)
      (operatorDenominator_ne_zero q)) = rationalAction q (overPolynomial q
        (((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1) (operatorDenominator_ne_zero q)) := hu _ _
  simp only [affineHeckeOperator, map_sub (signAction q), map_sub (rationalAction q),
    map_mul (signAction q), map_mul (rationalAction q), map_smul (signAction q),
    map_smul (rationalAction q), map_one, hX, hsY, h]

/-- The deformed algebra preserves the Laurent polynomials in the sign representation. -/
theorem exists_signAction_eq {t₁ t₂ : Rˣ} {a : DifferenceAlgebra R q}
    (ha : a ∈ deformedAlgebra q t₁ t₂) (f : R[T;T⁻¹]) :
    ∃ g, signAction q a (ofPolynomial R f) = ofPolynomial R g := by
  have hT : affineHeckeOperator q t₁ t₂ ∈ dahaImage q t₁ t₂ 1 1 :=
    Algebra.subset_adjoin (by simp)
  rw [deformedAlgebra_eq_adjoin] at ha
  induction ha using Algebra.adjoin_induction generalizing f with
  | mem a ha =>
    rcases ha with rfl | rfl | rfl | rfl
    · exact ⟨T 1 * f, by rw [X, ← evalX_T, signAction_evalX, ← map_mul]⟩
    · exact ⟨T (-1) * f, by rw [Xinv, ← evalX_T, signAction_evalX, ← map_mul]⟩
    · exact ⟨-invert f, by rw [signAction_s, map_neg]⟩
    · rw [signAction_affineHeckeOperator]
      exact exists_rationalAction_eq q t₁ t₂ 1 1 hT f
  | algebraMap r => exact ⟨r • f, by rw [AlgHom.commutes, map_smul]; rfl⟩
  | add a b _ _ ha hb =>
    obtain ⟨g, hg⟩ := ha f
    obtain ⟨g', hg'⟩ := hb f
    exact ⟨g + g', by rw [map_add, LinearMap.add_apply, hg, hg', map_add]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨g, hg⟩ := hb f
    obtain ⟨g', hg'⟩ := ha g
    exact ⟨g', by rw [map_mul, Module.End.mul_apply, hg, hg']⟩

/-- The vector `X - X⁻¹` is an eigenvector of the Askey–Wilson operator in the sign
representation. -/
theorem signAction_askeyWilson (t₁ t₂ : Rˣ) :
    signAction q (askeyWilson q t₁ t₂) (ofPolynomial R (T 1 - T (-1))) =
      (-(((t₁⁻¹ * q ^ 2 : Rˣ) : R) + ((t₁⁻¹ * q ^ 2)⁻¹ : Rˣ))) •
        ofPolynomial R (T 1 - T (-1)) := by
  have hp : polynomialReflection q (T 1 - T (-1)) =
      (((q⁻¹ : Rˣ) : R) * ↑q⁻¹) • T (-1) - ((q : R) * q) • (T 1 : R[T;T⁻¹]) := by
    have h : ∀ n : ℤ, polynomialReflection q (T n) =
        ((q ^ (-2 * n) : Rˣ) : R) • (T (-n) : R[T;T⁻¹]) := fun n => by
      rw [polynomialReflection, AlgHom.comp_apply, scaleVar_T, map_smul, ← zpow_mul]
      exact congrArg _ (invert_T n)
    rw [map_sub, h, h, ← Units.val_mul, ← Units.val_mul, neg_neg,
      show q ^ (-2 * (1 : ℤ)) = q⁻¹ * q⁻¹ by group,
      show q ^ (-2 * (-1 : ℤ)) = q * q by norm_num [zpow_two, pow_two]]
  have hq : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  have hd : (T 1 - T (-1) : R[T;T⁻¹]) - polynomialReflection q (T 1 - T (-1)) =
      (((q⁻¹ : Rˣ) : R) • T (-1) - (q : R) • T 1) * -((q : R) + ((q⁻¹ : Rˣ) : R)) • 1 := by
    rw [hp, mul_smul_comm, mul_one]
    match_scalars
    · linear_combination -hq
    · linear_combination hq
  have hT := rationalAction_affineHeckeOperator q t₁ t₂ hd
  rw [← signAction_affineHeckeOperator, hp] at hT
  have hi : invert (T 1 - T (-1) : R[T;T⁻¹]) = -(T 1 - T (-1)) := by
    rw [map_sub, invert_T, invert_T, neg_neg, neg_sub]
  have hs := signAction_s q (T 1 - T (-1) : R[T;T⁻¹])
  rw [← map_neg (ofPolynomial R), hi, neg_neg] at hs
  have e : askeyWilson q t₁ t₂ = toDifferenceAlgebra q (s q) * affineHeckeOperator q t₁ t₂ +
      (affineHeckeOperator q t₁ t₂ - algebraMap R _ ((t₁ : R) - ↑t₁⁻¹)) *
        toDifferenceAlgebra q (s q) := rfl
  rw [e, map_add, map_mul, map_mul, map_sub (signAction q), AlgHom.commutes,
    LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply, hs, LinearMap.sub_apply, hT,
    signAction_s, Module.algebraMap_end_apply, ← map_neg (ofPolynomial R),
    ← map_smul (ofPolynomial R), ← map_smul (ofPolynomial R), ← map_sub (ofPolynomial R),
    ← map_add (ofPolynomial R)]
  congr 1
  simp only [map_add, map_sub, map_smul, map_neg, invert_T, neg_smul, mul_neg, mul_smul_comm,
    mul_one, neg_neg, neg_zero, pow_two, Units.val_mul, mul_inv, inv_inv]
  match_scalars
  · linear_combination ((t₁ : R) - ↑t₁⁻¹) * hq
  · linear_combination -((t₁ : R) - ↑t₁⁻¹) * hq
  · ring

omit [IsDomain R] in
/-- The Chebyshev polynomials of the second kind at `-(u + u⁻¹)`. -/
theorem sub_mul_eval_chebyshev (u : Rˣ) (n : ℕ) :
    ((u : R) - ↑u⁻¹) * (Polynomial.Chebyshev.S R n).eval (-((u : R) + ↑u⁻¹)) =
      (-1) ^ n * (((u ^ (n + 1) : Rˣ) : R) - ((u ^ (n + 1))⁻¹ : Rˣ)) := by
  have hu : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
  simp only [← inv_pow, Units.val_pow_eq_pow_val]
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more n h₀ h₁ =>
    push_cast at h₀ h₁ ⊢
    rw [Polynomial.Chebyshev.S_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_X]
    linear_combination -((u : R) + ↑u⁻¹) * h₁ - h₀ +
      (-1) ^ n * ((u : R) ^ (n + 1) - ((u⁻¹ : Rˣ) : R) ^ (n + 1)) * hu

/-- The Chebyshev polynomials of the Askey–Wilson operator on `X - X⁻¹`. -/
theorem signAction_chebyshev (t₁ t₂ : Rˣ) {u : Rˣ} (hu : u = t₁⁻¹ * q ^ 2) (n : ℕ) :
    ((u : R) - ↑u⁻¹) • signAction q (Polynomial.aeval (askeyWilson q t₁ t₂)
        (Polynomial.Chebyshev.S R n)) (ofPolynomial R (T 1 - T (-1))) =
      ((-1) ^ n * (((u ^ (n + 1) : Rˣ) : R) - ((u ^ (n + 1))⁻¹ : Rˣ))) •
        ofPolynomial R (T 1 - T (-1)) := by
  have h := signAction_askeyWilson q t₁ t₂
  rw [← hu] at h
  have hp : ∀ p : Polynomial R, signAction q (Polynomial.aeval (askeyWilson q t₁ t₂) p)
      (ofPolynomial R (T 1 - T (-1))) =
        p.eval (-((u : R) + ↑u⁻¹)) • ofPolynomial R (T 1 - T (-1)) := fun p => by
    induction p using Polynomial.induction_on with
    | C a => simp
    | add p r hp hr =>
      rw [map_add, map_add, LinearMap.add_apply, hp, hr, Polynomial.eval_add, add_smul]
    | monomial n a hn =>
      rw [pow_succ, ← mul_assoc, map_mul, map_mul, Module.End.mul_apply, Polynomial.aeval_X, h,
        map_smul, hn, smul_smul, Polynomial.eval_mul_X, mul_comm]
  rw [hp, smul_smul, sub_mul_eval_chebyshev]

end FurtherNotions.RankOneDAHA

end
