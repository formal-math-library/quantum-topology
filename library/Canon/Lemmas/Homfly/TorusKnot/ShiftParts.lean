/-
The shift of a product of vertex operators by its connected parts.
-/
import Canon.Lemmas.Homfly.TorusKnot.Commutator
import Canon.Lemmas.Homfly.TorusKnot.Splittings

/-!
# Connected parts of shifts

The shift of `framedProduct f K` is the sum over splittings of connected parts times the rest.
Hence a cumulant is one vertex series contracted with a connected part, and the connected parts of
shifts are built from the cumulants.

## Main results

* `Homfly.TorusKnot.shiftPart_cons`: the recursion of the connected parts of shifts.
* `Homfly.TorusKnot.cumulant_framedProduct`: a cumulant as one contraction.
* `Homfly.TorusKnot.framedProduct_perm`: products of positive indices are symmetric.
* `Homfly.TorusKnot.mapCoeff_vertexOp`: change of the coefficient ring.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- The connected part of the shift of `G K`. -/
def shiftPart (a : R) (G : List ℤ → MvPolynomial ℕ (LaurentSeries R)) (K : List ℤ) :
    Polynomial (MvPolynomial ℕ (LaurentSeries R)) :=
  connectedPart (fun L => shift a (G L)) (fun L => Polynomial.C (G L)) K

/-- The shift by `0` changes nothing. -/
theorem shift_zero (G : MvPolynomial ℕ (LaurentSeries R)) :
    shift (0 : R) G = Polynomial.C G := by
  induction G using MvPolynomial.induction_on with
  | C r => simp [shift]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, hp]; simp [shift]

variable (G : List ℤ → MvPolynomial ℕ (LaurentSeries R))

/-- The shift is the sum over splittings. -/
theorem sum_splits_shiftPart (hG : G [] = 1) (a : R) (K : List ℤ) :
    splitSum K (fun U T => shiftPart a G U * Polynomial.C (G T)) = shift a (G K) :=
  sum_splits_connectedPart _ _ (by rw [hG, map_one]) K

/-- The connected part of the shift of nothing is `1`. -/
@[simp]
theorem shiftPart_nil (hG : G [] = 1) (a : R) : shiftPart a G [] = 1 := by
  have h := sum_splits_shiftPart G hG a []
  rwa [splitSum_nil, hG, map_one, map_one, mul_one] at h

/-- At `a = 0` only the empty connected part remains. -/
theorem shiftPart_zero (hG : G [] = 1) (K : List ℤ) :
    shiftPart (0 : R) G K = if K = [] then 1 else 0 := by
  refine (eq_connectedPart (X := fun U : List ℤ => if U = [] then 1 else 0)
    (by rw [hG, map_one]) (fun L => ?_) K).symm
  rw [splitSum_left_nil L _ fun U T hU => by rw [if_neg hU, zero_mul], if_pos rfl, one_mul,
    shift_zero]

/-- The recursion of the connected parts of shifts. -/
theorem shiftPart_cons (hG : G [] = 1) (a : R) (x : ℤ) (K : List ℤ) :
    shiftPart a G (x :: K) = splitSum K fun U W =>
      (shift a (cumulant G x U) - Polynomial.C (cumulant G x U)) * shiftPart a G W :=
  by
  simp only [shiftPart]
  exact connectedPart_hom_cons (A := MvPolynomial ℕ (LaurentSeries R))
      (B := Polynomial (MvPolynomial ℕ (LaurentSeries R))) (shift a) Polynomial.C G hG x K

/-- An operator applied to a product splits by the connected parts of the shift. -/
theorem vertexOp_splitSum (hG : G [] = 1) (a : R) (m : ℤ) (K : List ℤ) :
    vertexOp a m (G K) =
      splitSum K fun U T => contract a m (shiftPart a G U) * G T := by
  have h0 : vertexOp a m (G K) = contract a m (shift a (G K)) := rfl
  rw [h0, ← sum_splits_shiftPart G hG a K, map_splitSum (contract a m)]
  refine splitSum_congr fun U T _ => ?_
  induction shiftPart a G U using Polynomial.induction_on' with
  | add p q hp hq => rw [add_mul, map_add, map_add, hp, hq, add_mul]
  | monomial j c =>
    rw [Polynomial.monomial_mul_C]
    show Polynomial.sum _ _ = Polynomial.sum _ _ * _
    rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp),
      mul_assoc]

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The product of no operators is `1`. -/
theorem framedProduct_nil (f : F) : framedProduct f [] = 1 := rfl

/-- One more operator in front. -/
theorem framedProduct_cons (f : F) (m : ℤ) (K : List ℤ) :
    framedProduct f (m :: K) =
      MvPolynomial.C (varsigma (f * (m : F)))⁻¹ * vertexOp (f * (m : F)) m (framedProduct f K) :=
  rfl

/-- A cumulant is one contraction with a connected part of a shift. -/
theorem cumulant_framedProduct (f : F) (m : ℤ) (K : List ℤ) :
    cumulant (framedProduct f) m K = MvPolynomial.C (varsigma (f * (m : F)))⁻¹ *
      contract (f * (m : F)) m (shiftPart (f * (m : F)) (framedProduct f) K) := by
  refine (eq_connectedPart (D := fun U => framedProduct f (m :: U)) (M := framedProduct f)
    (X := fun U => MvPolynomial.C (varsigma (f * (m : F)))⁻¹ *
      contract (f * (m : F)) m (shiftPart (f * (m : F)) (framedProduct f) U))
    (framedProduct_nil f) (fun U => ?_) K).symm
  rw [framedProduct_cons, vertexOp_splitSum _ (framedProduct_nil f), mul_splitSum]
  exact splitSum_congr fun V W _ => mul_assoc _ _ _

/-- The operators of one framing commute at indices whose sum is not `0`. -/
theorem vertexOp_framing_comm [CharZero F] {f : F} (hf : f ≠ 0) {m k : ℤ} (h : m + k ≠ 0)
    (H : MvPolynomial ℕ (LaurentSeries F)) :
    vertexOp (f * (m : F)) m (vertexOp (f * (k : F)) k H) =
      vertexOp (f * (k : F)) k (vertexOp (f * (m : F)) m H) := by
  have hmk : (m : F) + k ≠ 0 := by exact_mod_cast h
  have h0 := varsigma_mul_commutator (f * (m : F)) (f * (k : F)) m k H
  rw [show (k : F) * (f * m) - (m : F) * (f * k) = 0 by ring, varsigma_zero, mul_zero, map_zero,
    zero_mul] at h0
  refine sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left ?_)
  rw [← mul_add, MvPolynomial.C_eq_zero]
  exact varsigma_ne_zero (mul_ne_zero hf hmk)

/-- Constants pass through the operator. -/
theorem vertexOp_C_mul (a : R) (m : ℤ) (c : LaurentSeries R)
    (H : MvPolynomial ℕ (LaurentSeries R)) :
    vertexOp a m (MvPolynomial.C c * H) = MvPolynomial.C c * vertexOp a m H := by
  have h0 : ∀ P, vertexOp a m P = contract a m (shift a P) := fun P => rfl
  rw [h0, h0, map_mul, show shift a (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) by
    simp [shift]]
  induction shift a H using Polynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
  | monomial j x =>
    rw [Polynomial.C_mul_monomial]
    show Polynomial.sum _ _ = _ * Polynomial.sum _ _
    rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]
    ring

/-- Products of positive indices do not depend on their order. -/
theorem framedProduct_perm [CharZero F] {f : F} (hf : f ≠ 0) {K K' : List ℕ+}
    (h : K.Perm K') :
    framedProduct f (K.map fun k : ℕ+ => (k : ℤ)) =
      framedProduct f (K'.map fun k : ℕ+ => (k : ℤ)) := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, framedProduct_cons, ih]
  | swap x y l =>
    simp only [List.map_cons, framedProduct_cons, vertexOp_C_mul]
    rw [vertexOp_framing_comm hf (by have := x.pos; have := y.pos; omega)]
    ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- The map of Laurent series given by a map of coefficients. -/
def laurentMap (φ : R →+* S) : LaurentSeries R →+* LaurentSeries S where
  toFun x := x.map φ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one, apply_ite φ, map_one, map_zero]
    congr
  map_zero' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_zero, map_zero]
  map_add' x y := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_add, map_add]
  map_mul' x y := HahnSeries.map_mul (φ : R →ₙ+* S)

/-- The map of symmetric functions given by a map of coefficients. -/
def mapCoeff (φ : R →+* S) :
    MvPolynomial ℕ (LaurentSeries R) →+* MvPolynomial ℕ (LaurentSeries S) :=
  MvPolynomial.map (laurentMap φ)

/-- A map of coefficients carries `ς` to `ς`. -/
theorem laurentMap_varsigma (φ : R →+* S) (a : R) :
    laurentMap φ (varsigma a) = varsigma (φ a) := by
  have hq : ∀ q : ℚ, φ (algebraMap ℚ R q) = algebraMap ℚ S q := fun q =>
    RingHom.congr_fun (Subsingleton.elim (φ.comp (algebraMap ℚ R)) (algebraMap ℚ S)) q
  have h : ∀ b : R, laurentMap φ (expPow b) = expPow (φ b) := fun b => by
    ext n
    change φ ((expPow b).coeff n) = _
    rcases lt_or_ge n 0 with hn | hn
    · rw [expPow, expPow, HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
        HahnSeries.embDomain_of_notMem_range, HahnSeries.embDomain_of_notMem_range, map_zero] <;>
      · rintro ⟨j, hj⟩
        simp at hj
        omega
    · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
      rw [coeff_expPow, coeff_expPow, map_mul, map_pow, hq]
  rw [varsigma, varsigma, map_sub, h, h, map_neg, Algebra.smul_def, Algebra.smul_def, map_mul, hq]

/-- A map of coefficients commutes with the shift. -/
theorem map_shift (φ : R →+* S) (a : R) (H : MvPolynomial ℕ (LaurentSeries R)) :
    (shift a H).map (mapCoeff φ) = shift (φ a) (mapCoeff φ H) := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [shift, mapCoeff]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Polynomial.map_mul, hp]
    congr 1
    simp [shift, mapCoeff, laurentMap_varsigma]

/-- A map of coefficients commutes with the operators. -/
theorem mapCoeff_vertexOp (φ : R →+* S) (a : R) (m : ℤ) (H : MvPolynomial ℕ (LaurentSeries R)) :
    mapCoeff φ (vertexOp a m H) = vertexOp (φ a) m (mapCoeff φ H) := by
  have hv : ∀ n, mapCoeff φ (vertexCoeffInt a n) = vertexCoeffInt (φ a) n := fun n => by
    rw [vertexCoeffInt, vertexCoeffInt]
    split_ifs
    · rw [vertexCoeff, vertexCoeff, ringHom_completeOfPowerSum (K := MvPolynomial ℕ (LaurentSeries R))
        (L := MvPolynomial ℕ (LaurentSeries S)) (mapCoeff φ)]
      refine completeOfPowerSum_congr (fun k _ => ?_) _
      simp [mapCoeff, laurentMap_varsigma]
    · exact map_zero _
  show mapCoeff φ (contract a m (shift a H)) = contract (φ a) m (shift (φ a) (mapCoeff φ H))
  rw [← map_shift]
  induction shift a H using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Polynomial.map_add, map_add, hp, hq]
  | monomial j x =>
    rw [Polynomial.map_monomial]
    show mapCoeff φ (Polynomial.sum _ _) = Polynomial.sum _ _
    rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp),
      map_mul, hv]

/-- A map of coefficients commutes with the framed products. -/
theorem mapCoeff_framedProduct {E : Type*} [Field E] [Algebra ℚ E] (φ : F →+* E) (f : F)
    (K : List ℤ) : mapCoeff φ (framedProduct f K) = framedProduct (φ f) K := by
  induction K with
  | nil => exact map_one _
  | cons m K ih =>
    rw [framedProduct_cons, framedProduct_cons, map_mul, mapCoeff_vertexOp, ih, map_mul,
      map_intCast]
    congr 1
    simp [mapCoeff, map_inv₀, laurentMap_varsigma]

end Homfly.TorusKnot
