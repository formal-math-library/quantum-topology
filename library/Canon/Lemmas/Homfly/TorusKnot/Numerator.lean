/-
The coefficients of the expansion as values of polynomials in the argument of the vertex.
-/
import Canon.Lemmas.Homfly.TorusKnot.ExpansionCoefficient
import Canon.Lemmas.Homfly.TorusKnot.QSeries

/-!
# The numerator of a connected part

With `a` a variable, the evaluated contraction of a connected part times `a ħ / ς(a)` has
polynomial coefficients in `a`.  When such a coefficient vanishes at `a = 0` its quotient by `a`
gives the coefficient of the expansion at `a = f m`, and its derivative there that of the
insertion.

## Main definitions

* `Homfly.TorusKnot.evalScaledMap`, `Homfly.TorusKnot.polyPart`, `Homfly.TorusKnot.numerator`.

## Main results

* `Homfly.TorusKnot.expansionCoeff_eq`, `Homfly.TorusKnot.insertionCoeff_eq`.
* `Homfly.TorusKnot.eval_numerator`: the numerator at a number.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

/-- The evaluation `p_k ↦ (l^k - l^(-k)) / ς(k)` over a ring receiving the complex numbers. -/
def evalScaledMap (l : ℂˣ) (lam : ℂ) (φ : ℂ →+* R) :
    MvPolynomial ℕ (LaurentSeries R) →+* LaurentSeries R :=
  MvPolynomial.eval fun j => laurentMap φ (evalScaled l lam (MvPolynomial.X j))

omit [Algebra ℚ R] [Algebra ℚ S] in
/-- Composite maps of Laurent series. -/
theorem laurentMap_laurentMap {T : Type*} [CommRing T] (φ : T →+* R) (ψ : R →+* S)
    (x : LaurentSeries T) : laurentMap ψ (laurentMap φ x) = laurentMap (ψ.comp φ) x :=
  HahnSeries.ext rfl

omit [Algebra ℚ R] [Algebra ℚ S] in
/-- A map of coefficients carries one evaluation to the other. -/
theorem laurentMap_evalScaledMap (l : ℂˣ) (lam : ℂ) (φ : ℂ →+* R) (ψ : R →+* S)
    (H : MvPolynomial ℕ (LaurentSeries R)) :
    laurentMap ψ (evalScaledMap l lam φ H) = evalScaledMap l lam (ψ.comp φ) (mapCoeff ψ H) := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [evalScaledMap, mapCoeff]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp]
    congr 1
    simp [evalScaledMap, mapCoeff, laurentMap_laurentMap]

/-- Over the complex numbers it is the evaluation. -/
theorem evalScaledMap_id (l : ℂˣ) (lam : ℂ) (H : MvPolynomial ℕ (LaurentSeries ℂ)) :
    evalScaledMap l lam (RingHom.id ℂ) H = evalScaled l lam H := by
  induction H using MvPolynomial.induction_on with
  | C r => simp [evalScaledMap, evalScaled]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp]
    congr 1
    simp only [evalScaledMap, MvPolynomial.eval_X]
    rfl

/-- The evaluation commutes with the parts in `u`. -/
theorem lcoeff_evalScaledMap (n : ℤ) (l : ℂˣ) (lam : ℂ)
    (H : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ))) :
    lcoeff n (evalScaledMap l lam uConst H) = evalScaled l lam (uPart n H) := by
  induction H using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial ν x =>
    have h : MvPolynomial.monomial ν x =
        MvPolynomial.C x * mapCoeff uConst (MvPolynomial.monomial ν (1 : LaurentSeries ℂ)) := by
      rw [mapCoeff, MvPolynomial.map_monomial, map_one, MvPolynomial.C_mul_monomial]
      exact congrArg _ (mul_one x).symm
    have e : evalScaledMap l lam uConst (mapCoeff uConst (MvPolynomial.monomial ν 1)) =
        laurentMap uConst (evalScaled l lam (MvPolynomial.monomial ν 1)) := by
      rw [← evalScaledMap_id, laurentMap_evalScaledMap, RingHom.comp_id]
    rw [h, map_mul (evalScaledMap l lam uConst), uPart_C_mul_map, e,
      mul_comm (evalScaledMap l lam uConst _), lcoeff_map_mul]
    simp [evalScaledMap, evalScaled, mul_comm]

/-- A map of coefficients commutes with connected parts of shifts. -/
theorem map_shiftPart (φ : R →+* S) (a : R) (G : List ℤ → MvPolynomial ℕ (LaurentSeries R))
    (hG : G [] = 1) (K : List ℤ) :
    (shiftPart a G K).map (mapCoeff φ) = shiftPart (φ a) (fun U => mapCoeff φ (G U)) K := by
  refine eq_connectedPart (A := Polynomial (MvPolynomial ℕ (LaurentSeries S)))
    (X := fun U => (shiftPart a G U).map (mapCoeff φ)) (by simp [hG])
    (fun U => ?_) K
  rw [← map_shift, ← sum_splits_shiftPart G hG a U]
  simp only [← Polynomial.map_C, ← Polynomial.map_mul]
  exact (map_splitSum (Polynomial.mapRingHom (mapCoeff φ)).toAddMonoidHom U _).symm

/-- A map of coefficients commutes with contraction. -/
theorem mapCoeff_contract (φ : R →+* S) (a : R) (m : ℤ)
    (P : Polynomial (MvPolynomial ℕ (LaurentSeries R))) :
    mapCoeff φ (contract a m P) = contract (φ a) m (P.map (mapCoeff φ)) := by
  have hv : ∀ n, mapCoeff φ (vertexCoeffInt a n) = vertexCoeffInt (φ a) n := fun n => by
    rw [vertexCoeffInt, vertexCoeffInt]
    split_ifs
    · rw [vertexCoeff, vertexCoeff, ringHom_completeOfPowerSum
        (K := MvPolynomial ℕ (LaurentSeries R)) (L := MvPolynomial ℕ (LaurentSeries S)) (mapCoeff φ)]
      refine completeOfPowerSum_congr (fun k _ => ?_) _
      simp [mapCoeff, laurentMap_varsigma]
    · exact map_zero _
  induction P using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, Polynomial.map_add, map_add, hp, hq]
  | monomial j x =>
    rw [Polynomial.map_monomial]
    show mapCoeff φ (Polynomial.sum _ _) = Polynomial.sum _ _
    rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp),
      map_mul, hv]

/-- The series `a ħ / ς(a)`. -/
def invSinh (a : R) : PowerSeries R :=
  PowerSeries.rescale a (PowerSeries.map (algebraMap ℚ R) (sinhSeries (1 : ℚ))⁻¹)

/-- A map of coefficients carries one series to the other. -/
theorem laurentMap_ofPowerSeries_invSinh (φ : R →+* S) (a : R) :
    laurentMap φ (HahnSeries.ofPowerSeries ℤ R (invSinh a)) =
      HahnSeries.ofPowerSeries ℤ S (invSinh (φ a)) := by
  ext n
  show φ ((HahnSeries.ofPowerSeries ℤ R (invSinh a)).coeff n) = _
  rcases lt_or_ge n 0 with hn | hn
  · rw [HahnSeries.ofPowerSeries_apply, HahnSeries.ofPowerSeries_apply,
      HahnSeries.embDomain_of_notMem_range, HahnSeries.embDomain_of_notMem_range, map_zero] <;>
    · rintro ⟨j, hj⟩
      simp at hj
      omega
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    rw [HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff, invSinh,
      invSinh, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale, PowerSeries.coeff_map,
      PowerSeries.coeff_map, map_mul, map_pow, ← RingHom.comp_apply φ,
      Subsingleton.elim (φ.comp (algebraMap ℚ R)) (algebraMap ℚ S)]

/-- The inverse of `ς(a)`. -/
theorem inv_varsigma_eq {F : Type*} [Field F] [Algebra ℚ F] {a : F} (ha : a ≠ 0) :
    (varsigma a)⁻¹ = HahnSeries.single (-1) a⁻¹ *
      HahnSeries.ofPowerSeries ℤ F (invSinh a) := by
  refine inv_eq_of_mul_eq_one_right ?_
  have h1 : PowerSeries.map (algebraMap ℚ F) (sinhSeries (1 : ℚ)) = sinhSeries (1 : F) := by
    simpa using map_sinhSeries (Algebra.ofId ℚ F) 1
  have hs : sinhSeries a * invSinh a = PowerSeries.C a := by
    conv_lhs => arg 1; rw [← mul_one a, sinhSeries_mul, ← h1]
    rw [invSinh, mul_assoc, ← map_mul, ← map_mul, PowerSeries.mul_inv_cancel _ sinhSeries_one_ne,
      map_one, map_one, mul_one]
  rw [varsigma_eq, map_mul, HahnSeries.ofPowerSeries_X, mul_mul_mul_comm,
    HahnSeries.single_mul_single, one_mul, ← map_mul, hs, HahnSeries.ofPowerSeries_C,
    HahnSeries.C_apply, HahnSeries.single_mul_single]
  simp [ha]

variable (f : ℂ) (l : ℂˣ) (lam : ℂ)

/-- The connected part of the shift by a variable. -/
def polyPart (K : List ℕ+) :
    Polynomial (MvPolynomial ℕ (LaurentSeries (Polynomial ℂ))) :=
  shiftPart Polynomial.X (fun U => mapCoeff Polynomial.C (framedProduct f U)) (toInts K)

/-- The evaluated contraction times `a ħ / ς(a)`, with `a` a variable. -/
def numerator (m : ℤ) (K : List ℕ+) : LaurentSeries (Polynomial ℂ) :=
  evalScaledMap l lam Polynomial.C (contract Polynomial.X m (polyPart f K)) *
    HahnSeries.ofPowerSeries ℤ (Polynomial ℂ) (invSinh Polynomial.X)

/-- The connected part at an element of a field. -/
theorem map_polyPart {F : Type*} [Field F] [Algebra ℚ F] (ψ : Polynomial ℂ →+* F)
    (K : List ℕ+) :
    (polyPart f K).map (mapCoeff ψ) = shiftPart (ψ Polynomial.X)
      (framedProduct (ψ.comp Polynomial.C f)) (toInts K) := by
  rw [polyPart, map_shiftPart _ _ _ (by rw [framedProduct_nil, map_one])]
  congr 1
  funext U
  rw [← mapCoeff_framedProduct (ψ.comp Polynomial.C)]
  rw [mapCoeff, mapCoeff, mapCoeff, MvPolynomial.map_map]
  congr 2

/-- The numerator at an element of a field. -/
theorem laurentMap_numerator {F : Type*} [Field F] [Algebra ℚ F] (ψ : Polynomial ℂ →+* F)
    (m : ℤ) (K : List ℕ+) :
    laurentMap ψ (numerator f l lam m K) = evalScaledMap l lam (ψ.comp Polynomial.C)
        (contract (ψ Polynomial.X) m (shiftPart (ψ Polynomial.X)
          (framedProduct (ψ.comp Polynomial.C f)) (toInts K))) *
      HahnSeries.ofPowerSeries ℤ F (invSinh (ψ Polynomial.X)) := by
  rw [numerator, map_mul, laurentMap_evalScaledMap, laurentMap_ofPowerSeries_invSinh,
    mapCoeff_contract, map_polyPart]

/-- The numerator at a number. -/
theorem eval_numerator (m : ℤ) (K : List ℕ+) (a : ℂ) :
    laurentMap (Polynomial.evalRingHom a) (numerator f l lam m K) =
      evalScaled l lam (contract a m (shiftPart a (framedProduct f) (toInts K))) *
        HahnSeries.ofPowerSeries ℤ ℂ (invSinh a) := by
  have h : (Polynomial.evalRingHom a).comp Polynomial.C = RingHom.id ℂ := by
    ext
    simp
  rw [laurentMap_numerator, h, evalScaledMap_id, Polynomial.coe_evalRingHom, Polynomial.eval_X,
    RingHom.id_apply]

/-- The substitution `a ↦ f m + u`. -/
def taylorHom (m : ℤ) : Polynomial ℂ →+* LaurentSeries ℂ :=
  Polynomial.eval₂RingHom uConst (uArg f m)

/-- The first coefficients of the substitution. -/
theorem coeff_taylorHom (m : ℤ) (p : Polynomial ℂ) :
    (∀ n < 0, (taylorHom f m p).coeff n = 0) ∧
      (taylorHom f m p).coeff 0 = p.eval (f * m) ∧
      (taylorHom f m p).coeff 1 = p.derivative.eval (f * m) := by
  induction p using Polynomial.induction_on with
  | C a =>
    simp only [taylorHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C, uConst,
      HahnSeries.C_apply]
    refine ⟨fun n hn => HahnSeries.coeff_single_of_ne hn.ne, by simp, ?_⟩
    rw [HahnSeries.coeff_single_of_ne one_ne_zero]
    simp
  | add p q hp hq =>
    simp only [map_add, HahnSeries.coeff_add, Polynomial.eval_add, hp.2.1, hq.2.1, hp.2.2, hq.2.2]
    exact ⟨fun n hn => by rw [hp.1 n hn, hq.1 n hn, add_zero], trivial, trivial⟩
  | monomial k a ih =>
    obtain ⟨q, hq⟩ : ∃ q, q = Polynomial.C a * Polynomial.X ^ k := ⟨_, rfl⟩
    rw [← hq] at ih
    have e : taylorHom f m (Polynomial.C a * Polynomial.X ^ (k + 1)) =
        uConst (f * m) * taylorHom f m q + uVar * taylorHom f m q := by
      rw [pow_succ, ← mul_assoc, ← hq, map_mul]
      show _ * Polynomial.eval₂ uConst (uArg f m) Polynomial.X = _
      rw [Polynomial.eval₂_X, uArg]
      ring
    have ec : ∀ n, (taylorHom f m (Polynomial.C a * Polynomial.X ^ (k + 1))).coeff n =
        f * m * (taylorHom f m q).coeff n + (taylorHom f m q).coeff (n - 1) := fun n => by
      rw [e, HahnSeries.coeff_add, uConst, HahnSeries.C_apply, uVar, HahnSeries.coeff_single_mul,
        HahnSeries.coeff_single_mul, sub_zero, one_mul]
    rw [show Polynomial.C a * Polynomial.X ^ (k + 1) = q * Polynomial.X by
      rw [hq, pow_succ, mul_assoc]] at ec ⊢
    refine ⟨fun n hn => ?_, ?_, ?_⟩
    · rw [ec, ih.1 n hn, ih.1 (n - 1) (by omega)]
      ring
    · rw [ec, ih.2.1, ih.1 (0 - 1) (by omega), Polynomial.eval_mul, Polynomial.eval_X]
      ring
    · rw [ec, ih.2.2, sub_self, ih.2.1, Polynomial.derivative_mul, Polynomial.derivative_X]
      simp
      ring

/-- The evaluated connected part at the displaced argument, coefficient by coefficient. -/
theorem coeff_evalScaledMap_connShifted (m : ℤ) (K : List ℕ+) (e : ℤ)
    (h0 : ((numerator f l lam m K).coeff (e + 1)).eval 0 = 0) :
    (evalScaledMap l lam uConst (connShifted f m K)).coeff e =
      taylorHom f m ((numerator f l lam m K).coeff (e + 1)).divX := by
  set φ := taylorHom f m with hφ
  have hX : φ Polynomial.X = uArg f m := Polynomial.eval₂_X _ _
  have hC : φ.comp Polynomial.C = uConst := RingHom.ext fun x => Polynomial.eval₂_C _ _
  have h1 : evalScaledMap l lam uConst (connShifted f m K) =
      HahnSeries.single (-1) (uArg f m)⁻¹ * laurentMap φ (numerator f l lam m K) := by
    rw [laurentMap_numerator, hX, hC, connShifted, map_mul,
      inv_varsigma_eq (uArg_ne_zero f m)]
    simp only [evalScaledMap, MvPolynomial.eval_C]
    ring
  rw [h1, HahnSeries.coeff_single_mul, sub_neg_eq_add]
  show _ * φ ((numerator f l lam m K).coeff (e + 1)) = _
  set N := (numerator f l lam m K).coeff (e + 1)
  conv_lhs => arg 2; rw [← Polynomial.X_mul_divX_add N, Polynomial.coeff_zero_eq_eval_zero, h0,
    map_zero, add_zero, map_mul, hX]
  rw [← mul_assoc, inv_mul_cancel₀ (uArg_ne_zero f m), one_mul]

/-- A part of a connected part through the numerator. -/
theorem genusCoeff_uPart_connShifted (n : ℤ) (g : ℕ) (m : ℤ) (K : List ℕ+)
    (h0 : ((numerator f l lam m K).coeff (2 * (g : ℤ) + K.length)).eval 0 = 0) :
    genusCoeff l lam g m K (uPart n (connShifted f m K)) = (l : ℂ) ^ (m + exponentSum K) *
      (taylorHom f m ((numerator f l lam m K).coeff (2 * (g : ℤ) + K.length)).divX).coeff n := by
  have e : 2 * (g : ℤ) + K.length = 2 * (g : ℤ) - 1 + K.length + 1 := by ring
  rw [genusCoeff, ← lcoeff_evalScaledMap, coeff_lcoeff, e,
    ← coeff_evalScaledMap_connShifted f l lam m K _ (e ▸ h0)]

/-- The expansion coefficient is the quotient by `a` at `f m`. -/
theorem expansionCoeff_eq {f : ℂ} (hb : IsInsertionBase f) (hf : f ≠ 0) (g : ℕ) (m : ℤ)
    (K : List ℕ+) (h0 : ((numerator f l lam m K).coeff (2 * (g : ℤ) + K.length)).eval 0 = 0) :
    expansionCoeff f l lam g m K = (l : ℂ) ^ (m + exponentSum K) *
      ((numerator f l lam m K).coeff (2 * (g : ℤ) + K.length)).divX.eval (f * m) := by
  rw [expansionCoeff, ← hb.uPart_zero_connShifted hf,
    genusCoeff_uPart_connShifted f l lam 0 g m K h0, (coeff_taylorHom f m _).2.1]

/-- The insertion coefficient is its derivative at `f m`. -/
theorem insertionCoeff_eq (g : ℕ) (m : ℤ) (K : List ℕ+)
    (h0 : ((numerator f l lam m K).coeff (2 * (g : ℤ) + K.length)).eval 0 = 0) :
    insertionCoeff f l lam g m K = (l : ℂ) ^ (m + exponentSum K) *
      ((numerator f l lam m K).coeff (2 * (g : ℤ) + K.length)).divX.derivative.eval (f * m) := by
  rw [insertionCoeff, genusCoeff_uPart_connShifted f l lam 1 g m K h0, (coeff_taylorHom f m _).2.2]

/-- At `a = 0` the numerator vanishes in every genus and arity but the disc. -/
theorem eval_zero_coeff_numerator (g : ℕ) (m : ℤ) (K : List ℕ+) (h : g ≠ 0 ∨ K ≠ []) :
    ((numerator f l lam m K).coeff (2 * (g : ℤ) + K.length)).eval 0 = 0 := by
  show (laurentMap (Polynomial.evalRingHom (0 : ℂ)) (numerator f l lam m K)).coeff _ = 0
  rw [eval_numerator, shiftPart_zero _ (framedProduct_nil f)]
  rcases eq_or_ne K [] with rfl | hK
  · rw [if_pos (by rfl)]
    have hc : contract (0 : ℂ) m (1 : Polynomial (MvPolynomial ℕ (LaurentSeries ℂ))) =
        vertexCoeffInt 0 m := by
      show Polynomial.sum _ _ = _
      rw [← Polynomial.C_1, Polynomial.sum_C_index] <;> simp
    have hv : vertexCoeffInt (0 : ℂ) m = if m = 0 then 1 else 0 := by
      rw [vertexCoeffInt]
      rcases lt_or_ge m 0 with hm | hm
      · rw [if_neg (not_le.2 hm), if_neg hm.ne]
      · rw [if_pos hm, vertexCoeff, completeOfPowerSum_congr (p' := fun _ => 0)
          (fun k _ => by simp), completeOfPowerSum_zero_fun]
        simp [Int.toNat_eq_zero]
        split_ifs <;> first | rfl | omega
    have hi : invSinh (0 : ℂ) = 1 := by
      rw [invSinh, PowerSeries.rescale_zero_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_inv, constantCoeff_sinhSeries]
      simp
    rw [hc, hv, hi, map_one, mul_one]
    have hg : 0 < g := Nat.pos_of_ne_zero (h.resolve_right (by simp))
    split_ifs
    · rw [map_one, HahnSeries.coeff_one, if_neg (by simp; omega)]
    · rw [map_zero, HahnSeries.coeff_zero]
  · rw [if_neg (by simpa [toInts] using hK), map_zero, map_zero, zero_mul, HahnSeries.coeff_zero]

end Homfly.TorusKnot
