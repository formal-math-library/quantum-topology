/-
The representation of the rank-one q-difference operators on rational functions.
-/
import Canon.DAHA.RankOne.Localization
import Canon.Lemmas.DAHA.RankOne.Denominator
import Canon.Lemmas.DAHA.RankOne.PolynomialsInX
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The q-difference operators on rational functions

The algebra `D_q` acts on the rational functions in `X`: the polynomials in `X` act by
multiplication, `s` by `f(X) ↦ f(X⁻¹)` and `Y` by `f(X) ↦ f(q⁻² X)`.

## Main definitions

* `FurtherNotions.RankOneDAHA.rationalAction q`: the action of `D_q` on rational functions.

## Main results

* `FurtherNotions.RankOneDAHA.rationalAction_evalX`, `FurtherNotions.RankOneDAHA.rationalAction_s`,
  `FurtherNotions.RankOneDAHA.rationalAction_Y`: its values on the generators.
* `FurtherNotions.RankOneDAHA.rationalAction_overPolynomial`: the fractions divide by polynomials.
* `FurtherNotions.RankOneDAHA.dvd_sub_invert`: `1 - X²` divides `f(X) - f(X⁻¹)`.
-/

open Skein LaurentPolynomial DAHA.RankOne

noncomputable section

namespace FurtherNotions.RankOneDAHA

variable {R : Type*} [CommRing R]

/-- The scaling `T n ↦ c ^ n T n` of the variable is invertible. -/
def scaleEquiv (c : Rˣ) : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹] :=
  AlgEquiv.ofAlgHom (scaleVar c) (scaleVar c⁻¹)
    (AlgHom.ext fun f => by simpa using scaleVar_scaleVar_inv c⁻¹ f)
    (AlgHom.ext fun f => scaleVar_scaleVar_inv c f)

/-- The value of the scaling on a power of the variable. -/
theorem scaleEquiv_T (c : Rˣ) (n : ℤ) : scaleEquiv c (T n) = ((c ^ n : Rˣ) : R) • T n :=
  scaleVar_T c n

/-- Two automorphisms of the Laurent polynomials agree if they do on the powers of the variable. -/
theorem algEquiv_ext {σ τ : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]} (h : ∀ n, σ (T n) = τ (T n)) : σ = τ :=
  AlgEquiv.ext fun f => by
    induction f using LaurentPolynomial.induction_on' with
    | add f g hf hg => rw [map_add, map_add, hf, hg]
    | C_mul_T n a => rw [← smul_eq_C_mul, map_smul, map_smul, h]

/-- `1 - X²` divides `f(X) - f(X⁻¹)`. -/
theorem dvd_sub_invert (f : R[T;T⁻¹]) : (T 0 - T 2 : R[T;T⁻¹]) ∣ f - invert f := by
  have hmul : ∀ f g : R[T;T⁻¹], f * g - invert (f * g) =
      f * (g - invert g) + invert g * (f - invert f) := fun f g => by rw [map_mul]; ring
  have hp : (T 0 - T 2 : R[T;T⁻¹]) ∣ T 1 - invert (T 1) := ⟨-T (-1), by
    rw [invert_T, mul_neg, sub_mul, ← T_add, ← T_add]; norm_num⟩
  have hn : (T 0 - T 2 : R[T;T⁻¹]) ∣ T (-1) - invert (T (-1)) := ⟨T (-1), by
    rw [invert_T, sub_mul, ← T_add, ← T_add]; norm_num⟩
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, add_sub_add_comm]; exact dvd_add hf hg
  | C_mul_T n a =>
    rw [← smul_eq_C_mul, map_smul, ← smul_sub, smul_eq_C_mul]
    refine Dvd.dvd.mul_left ?_ _
    induction n using Int.induction_on with
    | zero => simp
    | succ i hi => rw [T_add, hmul]; exact dvd_add (hp.mul_left _) (hi.mul_left _)
    | pred i hi =>
      rw [sub_eq_add_neg (-(i : ℤ)), T_add, hmul]
      exact dvd_add (hn.mul_left _) (hi.mul_left _)

/-- An automorphism of the Laurent polynomials, on rational functions. -/
def onFractions (σ : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]) :
    FractionRing R[T;T⁻¹] ≃ₐ[R] FractionRing R[T;T⁻¹] :=
  IsFractionRing.algEquivOfAlgEquiv σ

/-- On polynomials it is the automorphism itself. -/
theorem onFractions_algebraMap (σ : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]) (f : R[T;T⁻¹]) :
    onFractions σ (algebraMap _ _ f) = algebraMap _ _ (σ f) := by
  simp [onFractions]

/-- Composites of automorphisms go to composites. -/
theorem onFractions_comp {σ τ υ : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]} (h : ∀ n, σ (τ (T n)) = υ (T n))
    (x : FractionRing R[T;T⁻¹]) : onFractions σ (onFractions τ x) = onFractions υ x := by
  have e : τ.trans σ = υ := algEquiv_ext h
  have key : (onFractions σ : FractionRing R[T;T⁻¹] →+* FractionRing R[T;T⁻¹]).comp
      (onFractions τ : FractionRing R[T;T⁻¹] →+* FractionRing R[T;T⁻¹]) =
        (onFractions υ : FractionRing R[T;T⁻¹] →+* FractionRing R[T;T⁻¹]) :=
    IsLocalization.ringHom_ext (nonZeroDivisors R[T;T⁻¹]) (RingHom.ext fun f => by
      simp only [RingHom.comp_apply, RingHom.coe_coe, onFractions_algebraMap, ← e]
      rfl)
  exact RingHom.congr_fun key x

/-- The automorphism of the identity is the identity. -/
theorem onFractions_eq_self {σ : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]} (h : ∀ n, σ (T n) = T n)
    (x : FractionRing R[T;T⁻¹]) : onFractions σ x = x :=
  (onFractions σ).injective (onFractions_comp (fun n => by rw [h, h]) x)

variable (R) in
/-- The Laurent polynomials among the rational functions. -/
abbrev ofPolynomial : R[T;T⁻¹] →ₐ[R] FractionRing R[T;T⁻¹] :=
  IsScalarTower.toAlgHom R R[T;T⁻¹] (FractionRing R[T;T⁻¹])

variable (q : Rˣ)

/-- The quantum torus acts on rational functions: `e (m, l) = q ^ (-m l) X ^ m Y ^ l`, where `X`
multiplies by the variable and `Y` scales it by `q⁻²`. -/
def torusAction : QuantumTorus R q detForm →ₐ[R] Module.End R (FractionRing R[T;T⁻¹]) :=
  QuantumTorus.lift (fun v => ((q ^ (-(v.1 * v.2)) : Rˣ) : R) •
      (Algebra.lmul R _ (ofPolynomial R (T v.1)) *
        (onFractions (scaleEquiv (q ^ (-2 * v.2)))).toLinearMap))
    (fun v w => LinearMap.ext fun x => by
      have hc : onFractions (scaleEquiv (q ^ (-2 * v.2)))
          (onFractions (scaleEquiv (q ^ (-2 * w.2))) x) =
            onFractions (scaleEquiv (q ^ (-2 * (v + w).2))) x :=
        onFractions_comp (fun n => by
          rw [scaleEquiv_T, map_smul, scaleEquiv_T, scaleEquiv_T, smul_smul, ← Units.val_mul,
            ← mul_zpow, ← zpow_add]
          congr 4
          simp only [Prod.snd_add]
          ring) x
      have hp : onFractions (scaleEquiv (q ^ (-2 * v.2))) (ofPolynomial R (T w.1)) =
          (((q ^ (-2 * v.2)) ^ w.1 : Rˣ) : R) • ofPolynomial R (T w.1) :=
        (onFractions_algebraMap _ _).trans
          (by rw [scaleEquiv_T]; exact map_smul (ofPolynomial R) _ _)
      simp only [LinearMap.smul_apply, Module.End.mul_apply, Algebra.coe_lmul_eq_mul,
        LinearMap.mul_apply', AlgEquiv.toLinearMap_apply, map_smul, map_mul, hp, hc,
        smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul]
      rw [← mul_assoc, ← map_mul, ← T_add, Prod.fst_add]
      congr 2
      rw [← zpow_mul, ← zpow_add, ← zpow_add, ← zpow_add]
      congr 1
      show _ = v.1 * w.2 - v.2 * w.1 + _
      rw [Prod.snd_add]
      ring)
    (LinearMap.ext fun x => by
      simp [onFractions_eq_self (σ := scaleEquiv (1 : Rˣ)) (fun n => by simp [scaleEquiv_T])])

/-- The value of the action on a monomial. -/
theorem torusAction_e (v : ℤ × ℤ) (x : FractionRing R[T;T⁻¹]) :
    torusAction q (QuantumTorus.e q detForm v) x = ((q ^ (-(v.1 * v.2)) : Rˣ) : R) •
      (ofPolynomial R (T v.1) * onFractions (scaleEquiv (q ^ (-2 * v.2))) x) := by
  rw [torusAction, QuantumTorus.lift_e]
  rfl

/-- The group of order two acts on rational functions by inverting the variable. -/
def inversionAction : Multiplicative (ZMod 2) →* Module.End R (FractionRing R[T;T⁻¹]) where
  toFun g := if g = 1 then 1 else (onFractions invert).toLinearMap
  map_one' := if_pos rfl
  map_mul' g h := by
    have hi : (onFractions (R := R) invert).toLinearMap * (onFractions invert).toLinearMap = 1 :=
      LinearMap.ext fun x => (onFractions_comp (υ := AlgEquiv.refl) (fun n => by simp) x).trans
        (onFractions_eq_self (fun n => rfl) x)
    have key : ∀ g : Multiplicative (ZMod 2), g = 1 ∨ g = Multiplicative.ofAdd 1 := fun g =>
      (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) g.toAdd
    have h1 : (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide
    have h2 : (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) = 1 := by
      decide
    rcases key g with rfl | rfl <;> rcases key h with rfl | rfl <;> simp [h1, h2, hi]

/-- The crossed product acts on rational functions. -/
def crossedAction : CrossedProduct R q →ₐ[R] Module.End R (FractionRing R[T;T⁻¹]) :=
  SkewMonoidAlgebra.liftNCAlgHom (torusAction q) inversionAction fun {x y} => by
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) y.toAdd with hy | hy
    · rw [show y = 1 from hy, one_smul, map_one, mul_one, one_mul]
    · have e : ((LinearMap.mulRight R (inversionAction (Multiplicative.ofAdd 1))).comp
          (torusAction q).toLinearMap).comp (QuantumTorus.sigma q detForm).toLinearMap =
            (LinearMap.mulLeft R (inversionAction (Multiplicative.ofAdd 1))).comp
              (torusAction q).toLinearMap :=
        QuantumTorus.linearMap_ext fun v => LinearMap.ext fun z => by
          have hI : ∀ z, inversionAction (R := R) (Multiplicative.ofAdd 1) z =
              onFractions invert z := fun z => rfl
          have hc : onFractions (scaleEquiv (q ^ (-2 * -v.2))) (onFractions invert z) =
              onFractions invert (onFractions (scaleEquiv (q ^ (-2 * v.2))) z) :=
            (onFractions_comp (υ := (scaleEquiv (q ^ (-2 * v.2))).trans invert) (fun n => by
              rw [invert_T, scaleEquiv_T, AlgEquiv.trans_apply, scaleEquiv_T, map_smul, invert_T,
                ← zpow_mul, ← zpow_mul, show -2 * -v.2 * -n = -2 * v.2 * n by ring]) z).trans
              (onFractions_comp (fun n => rfl) z).symm
          have hX : onFractions invert (ofPolynomial R (T v.1)) = ofPolynomial R (T (-v.1)) :=
            (onFractions_algebraMap _ _).trans (by rw [invert_T]; rfl)
          show torusAction q (QuantumTorus.sigma q detForm (QuantumTorus.e q detForm v))
              (inversionAction (R := R) (Multiplicative.ofAdd 1) z) =
            inversionAction (R := R) (Multiplicative.ofAdd 1)
              (torusAction q (QuantumTorus.e q detForm v) z)
          rw [QuantumTorus.sigma_e, torusAction_e, torusAction_e, hI, hI, map_smul, map_mul, hX,
            Prod.fst_neg, Prod.snd_neg, hc, neg_mul_neg]
      rw [show y = Multiplicative.ofAdd 1 from hy]
      exact LinearMap.congr_fun e x

/-- The value of the action on the quantum torus. -/
theorem crossedAction_ofTorus (a : QuantumTorus R q detForm) :
    crossedAction q (ofTorus q a) = torusAction q a := by
  rw [crossedAction, ofTorus_apply]
  simp [SkewMonoidAlgebra.liftNCAlgHom, SkewMonoidAlgebra.liftNCRingHom]

/-- The value of the action on the involution. -/
theorem crossedAction_s : crossedAction q (s q) = (onFractions (R := R) invert).toLinearMap := by
  rw [crossedAction, s]
  simp [SkewMonoidAlgebra.liftNCAlgHom, SkewMonoidAlgebra.liftNCRingHom]
  rfl

/-- Polynomials in `X` act by multiplication. -/
theorem crossedAction_evalX (f : R[T;T⁻¹]) (x : FractionRing R[T;T⁻¹]) :
    crossedAction q (evalX q f) x = ofPolynomial R f * x := by
  induction f using LaurentPolynomial.induction_on' with
  | add f g hf hg => rw [map_add, map_add, map_add, LinearMap.add_apply, hf, hg, add_mul]
  | C_mul_T n a =>
    rw [← smul_eq_C_mul, map_smul, map_smul, map_smul, evalX_T, crossedAction_ofTorus,
      LinearMap.smul_apply, torusAction_e, smul_mul_assoc]
    simp [onFractions_eq_self (σ := scaleEquiv (1 : Rˣ)) (fun n => by simp [scaleEquiv_T])]

variable [IsDomain R]

/-- Nonzero polynomials in `X` act invertibly on rational functions. -/
theorem isUnit_crossedAction (a : polynomialsInX q) :
    IsUnit (crossedAction q (a : CrossedProduct R q)) := by
  obtain ⟨f, hf, e⟩ := (mem_polynomialsInX_iff q).1 a.2
  have h0 : ofPolynomial R f ≠ 0 := fun h =>
    hf (IsFractionRing.injective R[T;T⁻¹] (FractionRing R[T;T⁻¹]) (h.trans (map_zero _).symm))
  rw [← e, show crossedAction q (evalX q f) = Algebra.lmul R _ (ofPolynomial R f) from
    LinearMap.ext fun x => crossedAction_evalX q f x]
  exact (IsUnit.mk0 _ h0).map _

/-- The algebra `D_q` acts on rational functions: polynomials in `X` by multiplication, `s` by
`f(X) ↦ f(X⁻¹)` and `Y` by `f(X) ↦ f(q⁻² X)`. -/
def rationalAction : DifferenceAlgebra R q →ₐ[R] Module.End R (FractionRing R[T;T⁻¹]) where
  __ := OreLocalization.universalHom (crossedAction q : CrossedProduct R q →+* _)
    (IsUnit.liftRight ((crossedAction q : CrossedProduct R q →* _).comp (polynomialsInX q).subtype)
      (isUnit_crossedAction q)) (fun _ => rfl)
  commutes' r := (OreLocalization.universalHom_commutes _ _ _).trans ((crossedAction q).commutes r)

/-- On the crossed product it is the action of that algebra. -/
theorem rationalAction_toDifferenceAlgebra (a : CrossedProduct R q) :
    rationalAction q (toDifferenceAlgebra q a) = crossedAction q a :=
  OreLocalization.universalHom_commutes _ _ _

/-- Polynomials in `X` act by multiplication. -/
theorem rationalAction_evalX (f : R[T;T⁻¹]) (x : FractionRing R[T;T⁻¹]) :
    rationalAction q (toDifferenceAlgebra q (evalX q f)) x = ofPolynomial R f * x := by
  rw [rationalAction_toDifferenceAlgebra, crossedAction_evalX]

/-- The involution inverts the variable. -/
theorem rationalAction_s (f : R[T;T⁻¹]) :
    rationalAction q (toDifferenceAlgebra q (s q)) (ofPolynomial R f) =
      ofPolynomial R (invert f) := by
  rw [rationalAction_toDifferenceAlgebra, crossedAction_s]
  exact onFractions_algebraMap _ _

/-- The shift scales the variable by `q⁻²`. -/
theorem rationalAction_Y (f : R[T;T⁻¹]) :
    rationalAction q (toDifferenceAlgebra q (Y q)) (ofPolynomial R f) =
      ofPolynomial R (scaleVar (q ^ (-2 : ℤ)) f) := by
  rw [rationalAction_toDifferenceAlgebra, Y, crossedAction_ofTorus, torusAction_e]
  simpa using! onFractions_algebraMap (scaleEquiv (q ^ (-2 : ℤ))) f

/-- The fraction `1 / g(X)` divides rational functions by `g`. -/
theorem rationalAction_overPolynomial {g : R[T;T⁻¹]} (hg : g ≠ 0) (f : R[T;T⁻¹]) :
    rationalAction q (overPolynomial q g hg) (ofPolynomial R (g * f)) = ofPolynomial R f := by
  rw [map_mul, ← rationalAction_evalX q g, ← Module.End.mul_apply, ← map_mul,
    (toDifferenceAlgebra_evalX_mul_overPolynomial q g hg).1, map_one, Module.End.one_apply]

end FurtherNotions.RankOneDAHA

end
