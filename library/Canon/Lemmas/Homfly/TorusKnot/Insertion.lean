/-
A vertex operator with a displaced argument in front of a framed product.
-/
import Canon.Lemmas.Homfly.TorusKnot.UParts

/-!
# The insertion

`shifted f m K` is `E_m(f m + u)` applied to the framed product of `K`.  The recursion from the
commutator gives its parts of degree `-1`, `0`, `1` in `u` from those of `shifted f m []`, and
passing to connected parts gives the insertion identity of the cumulants.

## Main definitions

* `Homfly.TorusKnot.shifted`, `Homfly.TorusKnot.connShifted`.
* `Homfly.TorusKnot.IsInsertionBase`: the parts of `shifted f m []`.
* `Homfly.TorusKnot.fullCumulant`: the cumulants extended to all exponents.

## Main results

* `Homfly.TorusKnot.IsInsertionBase.uPart_zero_connShifted`: the
  part of degree `0` is the extended cumulant.
* `Homfly.TorusKnot.IsInsertionBase.two_mul_uPart_one_connShifted`: the insertion identity.
-/

noncomputable section

namespace Homfly.TorusKnot

open SymmetricFunction

/-- The exponents as integers. -/
def toInts (K : List ℕ+) : List ℤ :=
  K.map fun k : ℕ+ => (k : ℤ)

/-- The framed product at positive exponents. -/
def gPos (f : ℂ) (K : List ℕ+) : MvPolynomial ℕ (LaurentSeries ℂ) :=
  framedProduct f (toInts K)

/-- The product of no operators. -/
theorem gPos_nil (f : ℂ) : gPos f [] = 1 := rfl

/-- Framed products at positive exponents are symmetric. -/
theorem gPos_perm {f : ℂ} (hf : f ≠ 0) {K K' : List ℕ+} (h : K.Perm K') : gPos f K = gPos f K' :=
  framedProduct_perm hf h

variable {R : Type*} [Field R] [Algebra ℚ R]

/-- The vertex operator divided by `ς(a)`. -/
def opE (a : R) (m : ℤ) :
    MvPolynomial ℕ (LaurentSeries R) →+ MvPolynomial ℕ (LaurentSeries R) :=
  (AddMonoidHom.mulLeft (MvPolynomial.C (varsigma a)⁻¹)).comp (vertexOp a m)

/-- The value of the divided operator. -/
theorem opE_apply (a : R) (m : ℤ) (H : MvPolynomial ℕ (LaurentSeries R)) :
    opE a m H = MvPolynomial.C (varsigma a)⁻¹ * vertexOp a m H := rfl

/-- Constants pass through the divided operator. -/
theorem opE_C_mul (a : R) (m : ℤ) (c : LaurentSeries R) (H : MvPolynomial ℕ (LaurentSeries R)) :
    opE a m (MvPolynomial.C c * H) = MvPolynomial.C c * opE a m H := by
  rw [opE_apply, opE_apply, vertexOp_C_mul, mul_left_comm]

/-- The commutation relation of the divided operators. -/
theorem opE_commutator {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a + b ≠ 0) (m k : ℤ)
    (H : MvPolynomial ℕ (LaurentSeries R)) :
    opE a m (opE b k H) = opE b k (opE a m H) +
      MvPolynomial.C (varsigma ((k : R) * a - (m : R) * b)) * opE (a + b) (m + k) H := by
  simp only [opE_apply, vertexOp_C_mul]
  set A := varsigma a
  set B := varsigma b
  set S := varsigma (a + b)
  set w := varsigma ((k : R) * a - (m : R) * b)
  set x := vertexOp a m (vertexOp b k H)
  set y := vertexOp b k (vertexOp a m H)
  set z := vertexOp (a + b) (m + k) H
  have h : MvPolynomial.C S * (x - y) = MvPolynomial.C (A * B * w) * z :=
    varsigma_mul_commutator a b m k H
  have e : ∀ c : LaurentSeries R, c ≠ 0 →
      MvPolynomial.C (σ := ℕ) c⁻¹ * MvPolynomial.C c = 1 := fun c hc => by
    rw [← map_mul, inv_mul_cancel₀ hc, map_one]
  have eA := e A (varsigma_ne_zero ha)
  have eB := e B (varsigma_ne_zero hb)
  have eS := e S (varsigma_ne_zero hab)
  simp only [map_mul] at h ⊢
  linear_combination (MvPolynomial.C S⁻¹ * MvPolynomial.C A⁻¹ * MvPolynomial.C B⁻¹) * h -
    (MvPolynomial.C A⁻¹ * MvPolynomial.C B⁻¹ * (x - y)) * eS +
    (MvPolynomial.C w * MvPolynomial.C S⁻¹ * z * MvPolynomial.C B⁻¹ * MvPolynomial.C B) * eA +
    (MvPolynomial.C w * MvPolynomial.C S⁻¹ * z) * eB

variable (f : ℂ)

/-- The argument `f m + u`. -/
def uArg (m : ℤ) : LaurentSeries ℂ :=
  uConst (f * (m : ℂ)) + uVar

/-- The displaced argument does not vanish. -/
theorem uArg_ne_zero (m : ℤ) : uArg f m ≠ 0 := fun h => by
  have h1 := congrArg (fun x : LaurentSeries ℂ => x.coeff 1) h
  simp [uArg, uVar, uConst] at h1

/-- The operator at the displaced argument applied to a framed product. -/
def shifted (m : ℤ) (K : List ℕ+) : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ)) :=
  opE (uArg f m) m (framedProduct (uConst f) (toInts K))

/-- The connected part of `shifted`. -/
def connShifted (m : ℤ) (K : List ℕ+) : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ)) :=
  MvPolynomial.C (varsigma (uArg f m))⁻¹ *
    contract (uArg f m) m (shiftPart (uArg f m) (framedProduct (uConst f)) (toInts K))

/-- One more exponent: the commutator moves the displaced operator to the right. -/
theorem shifted_cons (hf : f ≠ 0) (m : ℤ) (k : ℕ+) (K : List ℕ+) :
    shifted f m (k :: K) = opE (uConst (f * (k : ℕ))) (k : ℤ) (shifted f m K) +
      MvPolynomial.C (varsigma (uConst ((k : ℕ) : ℂ) * uVar)) * shifted f (m + k) K := by
  have hb : uConst (f * ((k : ℕ) : ℂ)) ≠ 0 :=
    (map_ne_zero uConst).2 (mul_ne_zero hf (by exact_mod_cast k.pos.ne'))
  have hab : uArg f m + uConst (f * ((k : ℕ) : ℂ)) = uArg f (m + k) := by
    simp only [uArg]
    push_cast
    rw [mul_add, map_add]
    ring
  have hk : uConst f * (((k : ℕ) : ℤ) : LaurentSeries ℂ) = uConst (f * ((k : ℕ) : ℂ)) := by
    rw [map_mul, Int.cast_natCast, map_natCast]
  have hG : framedProduct (uConst f) (toInts (k :: K)) =
      opE (uConst (f * ((k : ℕ) : ℂ))) (k : ℤ) (framedProduct (uConst f) (toInts K)) := by
    rw [toInts, List.map_cons, framedProduct_cons, hk]
    rfl
  rw [shifted, hG, opE_commutator (uArg_ne_zero f m) hb (hab ▸ uArg_ne_zero f (m + k)), hab]
  refine congrArg₂ _ rfl (congrArg₂ _ (congrArg _ (congrArg _ ?_)) rfl)
  simp only [uArg, map_mul, map_intCast, map_natCast, Int.cast_natCast]
  ring

/-- Divided operators with constant arguments commute with the parts. -/
theorem uPart_opE (n : ℤ) (a : ℂ) (m : ℤ)
    (X : MvPolynomial ℕ (LaurentSeries (LaurentSeries ℂ))) :
    uPart n (opE (uConst a) m X) = opE a m (uPart n X) := by
  have e : MvPolynomial.C (varsigma (uConst a))⁻¹ =
      mapCoeff uConst (MvPolynomial.C (σ := ℕ) (varsigma a)⁻¹) := by
    rw [mapCoeff, MvPolynomial.map_C, map_inv₀, laurentMap_varsigma]
  rw [opE_apply, e, uPart_mul_map, uPart_vertexOp, opE_apply]

/-- One more exponent in a framed product. -/
theorem gPos_cons (k : ℕ+) (K : List ℕ+) :
    gPos f (k :: K) = opE (f * (k : ℕ)) (k : ℤ) (gPos f K) := by
  rw [gPos, toInts, List.map_cons, framedProduct_cons, Int.cast_natCast]
  rfl

/-- The operator of a positive exponent on a symmetric framed product with one member in front. -/
theorem opE_gPos_cons (hf : f ≠ 0) (k x : ℕ+) (K : List ℕ+) :
    opE (f * (k : ℕ)) (k : ℤ) (gPos f (x :: K)) = gPos f (x :: k :: K) := by
  rw [← gPos_cons, gPos_perm hf (List.Perm.swap x k K)]

/-- The positive exponent given by a positive integer. -/
def posPart (m : ℤ) : ℕ+ := m.toNat.toPNat'

/-- The weight of a list in the part of degree `0`. -/
def negWeight (m : ℤ) : List ℕ+ → LaurentSeries ℂ
  | [k] => if m = -((k : ℕ) : ℤ) then HahnSeries.C ((k : ℕ) : ℂ) else 0
  | _ => 0

/-- The weight of a pair in the part of degree `1`. -/
def pairWeight (m : ℤ) : List ℕ+ → LaurentSeries ℂ
  | [k, l] => if m + (k : ℕ) + (l : ℕ) = 0 then HahnSeries.C (2 * (k : ℕ) * (l : ℕ) : ℂ) else 0
  | _ => 0

/-- The term of one exponent moved into the inserted one. -/
def moveTerm (G : ℕ+ → List ℕ+ → MvPolynomial ℕ (LaurentSeries ℂ)) (m : ℤ) :
    List ℕ+ → List ℕ+ → MvPolynomial ℕ (LaurentSeries ℂ)
  | [k], W => if 0 < m + (k : ℕ) then
      MvPolynomial.C (HahnSeries.C ((k : ℕ) : ℂ)) * G (posPart (m + (k : ℕ))) W else 0
  | _, _ => 0

/-- The part of degree `1` before connected parts are taken, up to the factor `ħ / 2`. -/
def insertionSum (m : ℤ) (K : List ℕ+) : MvPolynomial ℕ (LaurentSeries ℂ) :=
  ∑ i ∈ Finset.Icc 1 (m - 1), gPos f (posPart i :: posPart (m - i) :: K) +
    2 * splitSum K (moveTerm (fun x W => gPos f (x :: W)) m) +
    splitSum K (fun A T => MvPolynomial.C (pairWeight m A) * gPos f T) -
    (if m = 0 then MvPolynomial.C (HahnSeries.C (1 / 12 : ℂ)) else 0) * gPos f K

/-- The parts of the displaced operator applied to `1`. -/
structure IsInsertionBase (f : ℂ) : Prop where
  bound : ∀ m, UBound (-1) (shifted f m [])
  neg_one : ∀ m, uPart (-1) (shifted f m []) =
    if m = 0 then MvPolynomial.C (HahnSeries.single (-1) 1) else 0
  zero : ∀ m, uPart 0 (shifted f m []) = if 0 < m then gPos f [posPart m] else 0
  one : ∀ m, 2 * uPart 1 (shifted f m []) =
    MvPolynomial.C (HahnSeries.single 1 1) * insertionSum f m []

variable {f}

/-- The parts below `-1` vanish. -/
theorem IsInsertionBase.ubound (hb : IsInsertionBase f) (hf : f ≠ 0) :
    ∀ (K : List ℕ+) (m : ℤ), UBound (-1) (shifted f m K)
  | [], m => hb.bound m
  | k :: K, m => fun n hn => by
    rw [shifted_cons f hf, map_add, uPart_opE, IsInsertionBase.ubound hb hf K m n hn, map_zero,
      zero_add, uPart_varsigma_mul _ (IsInsertionBase.ubound hb hf K _) (by omega),
      IsInsertionBase.ubound hb hf K _ _ (by omega), mul_zero]

/-- The part of degree `-1`. -/
theorem IsInsertionBase.uPart_neg_one (hb : IsInsertionBase f) (hf : f ≠ 0) :
    ∀ (K : List ℕ+) (m : ℤ), uPart (-1) (shifted f m K) =
      if m = 0 then MvPolynomial.C (HahnSeries.single (-1) 1) * gPos f K else 0
  | [], m => by rw [hb.neg_one, gPos_nil, mul_one]
  | k :: K, m => by
    rw [shifted_cons f hf, map_add, uPart_opE, IsInsertionBase.uPart_neg_one hb hf K m,
      uPart_varsigma_mul _ (hb.ubound hf K _) (by omega), hb.ubound hf K _ (-1 - 1) (by omega),
      mul_zero, add_zero]
    split_ifs
    · rw [opE_C_mul, gPos_cons]
    · exact map_zero _

/-- The part of degree `0`. -/
theorem IsInsertionBase.uPart_zero (hb : IsInsertionBase f) (hf : f ≠ 0) :
    ∀ (K : List ℕ+) (m : ℤ), uPart 0 (shifted f m K) =
      (if 0 < m then gPos f (posPart m :: K) else 0) +
        splitSum K fun A T => MvPolynomial.C (negWeight m A) * gPos f T
  | [], m => by simp [hb.zero, negWeight]
  | k :: K, m => by
    rw [shifted_cons f hf, map_add, uPart_opE, IsInsertionBase.uPart_zero hb hf K m,
      uPart_varsigma_mul _ (hb.ubound hf K _) (by omega), show (0 : ℤ) - 1 = -1 by rfl,
      hb.uPart_neg_one hf K, map_add, map_splitSum, splitSum_cons, apply_ite (opE _ _), map_zero,
      opE_gPos_cons f hf]
    rw [splitSum_left_nil K (fun A T => MvPolynomial.C (negWeight m (k :: A)) * gPos f T)
      fun A T hA => by
        obtain ⟨x, A, rfl⟩ := List.exists_cons_of_ne_nil hA
        simp [negWeight]]
    simp only [opE_C_mul, ← gPos_cons, negWeight]
    rw [mul_ite, mul_zero, ← mul_assoc, ← map_mul, HahnSeries.single_mul_single]
    simp only [mul_one, show (1 : ℤ) + -1 = 0 from rfl, ← HahnSeries.C_apply]
    split_ifs <;> first | omega | (simp only [map_zero, zero_mul, zero_add, add_zero] <;> ring)

/-- The moved term under an operator of positive exponent. -/
theorem opE_moveTerm (hf : f ≠ 0) (m : ℤ) (k : ℕ+) (A T : List ℕ+) :
    opE (f * (k : ℕ)) (k : ℤ) (moveTerm (fun x W => gPos f (x :: W)) m A T) =
      moveTerm (fun x W => gPos f (x :: W)) m A (k :: T) := by
  unfold moveTerm
  split
  · rw [apply_ite (opE _ _), map_zero, opE_C_mul, opE_gPos_cons f hf]
  · exact map_zero _

/-- The insertion sum under an operator of positive exponent. -/
theorem opE_insertionSum (hf : f ≠ 0) (m : ℤ) (k : ℕ+) (K : List ℕ+) :
    opE (f * (k : ℕ)) (k : ℤ) (insertionSum f m K) =
      ∑ i ∈ Finset.Icc 1 (m - 1), gPos f (posPart i :: posPart (m - i) :: k :: K) +
      2 * splitSum K (fun A T => moveTerm (fun x W => gPos f (x :: W)) m A (k :: T)) +
      splitSum K (fun A T => MvPolynomial.C (pairWeight m A) * gPos f (k :: T)) -
      (if m = 0 then MvPolynomial.C (HahnSeries.C (1 / 12 : ℂ)) else 0) * gPos f (k :: K) := by
  set φ := opE (f * ((k : ℕ) : ℂ)) (k : ℤ) with hφ
  have hs : φ (∑ i ∈ Finset.Icc 1 (m - 1), gPos f (posPart i :: posPart (m - i) :: K)) =
      ∑ i ∈ Finset.Icc 1 (m - 1), gPos f (posPart i :: posPart (m - i) :: k :: K) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hφ, ← gPos_cons]
    exact gPos_perm hf ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _))
  have hmv : φ (2 * splitSum K (moveTerm (fun x W => gPos f (x :: W)) m)) =
      2 * splitSum K (fun A T => moveTerm (fun x W => gPos f (x :: W)) m A (k :: T)) := by
    rw [two_mul, two_mul, map_add, map_splitSum, hφ]
    simp only [opE_moveTerm hf]
  have hp : φ (splitSum K fun A T => MvPolynomial.C (pairWeight m A) * gPos f T) =
      splitSum K fun A T => MvPolynomial.C (pairWeight m A) * gPos f (k :: T) := by
    rw [map_splitSum, hφ]
    exact splitSum_congr fun A T _ => by rw [opE_C_mul, gPos_cons]
  have hd : φ ((if m = 0 then MvPolynomial.C (HahnSeries.C (1 / 12 : ℂ)) else 0) * gPos f K) =
      (if m = 0 then MvPolynomial.C (HahnSeries.C (1 / 12 : ℂ)) else 0) * gPos f (k :: K) := by
    split_ifs
    · rw [hφ, opE_C_mul, gPos_cons]
    · rw [zero_mul, zero_mul, map_zero]
  rw [insertionSum, map_sub, map_add, map_add, hs, hmv, hp, hd]

/-- The moved terms with the first exponent moved. -/
theorem splitSum_moveTerm_cons (m : ℤ) (k : ℕ+) (K : List ℕ+) :
    splitSum K (fun A T => moveTerm (fun x W => gPos f (x :: W)) m (k :: A) T) =
      if 0 < m + (k : ℕ) then MvPolynomial.C (HahnSeries.C ((k : ℕ) : ℂ)) *
        gPos f (posPart (m + (k : ℕ)) :: K) else 0 := by
  rw [splitSum_left_nil K _ fun A T hA => ?_]
  · rfl
  · obtain ⟨x, A, rfl⟩ := List.exists_cons_of_ne_nil hA
    rfl

/-- The weight of a pair with a given first member. -/
theorem pairWeight_cons (m : ℤ) (k : ℕ+) (A : List ℕ+) :
    pairWeight m (k :: A) =
      2 * HahnSeries.C ((k : ℕ) : ℂ) * negWeight (m + (k : ℕ)) A := by
  rcases A with _ | ⟨l, _ | ⟨x, A⟩⟩
  · simp [pairWeight, negWeight]
  · simp only [pairWeight, negWeight, eq_neg_iff_add_eq_zero]
    split_ifs
    · rw [map_mul, map_mul, map_ofNat]
    · rw [mul_zero]
  · simp [pairWeight, negWeight]

/-- The part of degree `1`. -/
theorem IsInsertionBase.uPart_one (hb : IsInsertionBase f) (hf : f ≠ 0) :
    ∀ (K : List ℕ+) (m : ℤ), 2 * uPart 1 (shifted f m K) =
      MvPolynomial.C (HahnSeries.single 1 1) * insertionSum f m K
  | [], m => hb.one m
  | k :: K, m => by
    set φ := opE (f * ((k : ℕ) : ℂ)) (k : ℤ) with hφ
    have hX : uPart 1 (shifted f m (k :: K)) = φ (uPart 1 (shifted f m K)) +
        MvPolynomial.C (HahnSeries.single 1 1) * MvPolynomial.C (HahnSeries.C ((k : ℕ) : ℂ)) *
          uPart 0 (shifted f (m + (k : ℕ)) K) := by
      rw [shifted_cons f hf, map_add, uPart_opE,
        uPart_varsigma_mul _ (hb.ubound hf K _) (by omega), sub_self,
        show HahnSeries.single (1 : ℤ) ((k : ℕ) : ℂ) =
          HahnSeries.single 1 1 * HahnSeries.C ((k : ℕ) : ℂ) by
            rw [HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul], map_mul]
    have h2 : φ (2 * uPart 1 (shifted f m K)) = 2 * φ (uPart 1 (shifted f m K)) := by
      rw [two_mul, two_mul, map_add]
    rw [hX, mul_add, ← h2, IsInsertionBase.uPart_one hb hf K m, hb.uPart_zero hf K, hφ, opE_C_mul,
      opE_insertionSum hf, insertionSum, splitSum_cons, splitSum_cons, splitSum_moveTerm_cons]
    simp only [pairWeight_cons, map_mul, map_ofNat, mul_assoc, ← mul_splitSum]
    split_ifs <;> ring

/-- The displaced operator splits by connected parts. -/
theorem shifted_eq_splitSum (m : ℤ) (K : List ℕ+) :
    shifted f m K = splitSum (toInts K) fun A T =>
      (MvPolynomial.C (varsigma (uArg f m))⁻¹ *
        contract (uArg f m) m (shiftPart (uArg f m) (framedProduct (uConst f)) A)) *
          framedProduct (uConst f) T := by
  rw [shifted, opE_apply, vertexOp_splitSum _ (framedProduct_nil _), mul_splitSum]
  exact splitSum_congr fun A T _ => (mul_assoc _ _ _).symm

/-- The connected parts of `shifted` recover its parts. -/
theorem sum_uPart_connShifted (n m : ℤ) (K : List ℕ+) :
    splitSum K (fun A T => uPart n (connShifted f m A) * gPos f T) = uPart n (shifted f m K) := by
  rw [shifted_eq_splitSum, toInts, splitSum_map, map_splitSum]
  refine splitSum_congr fun A T _ => ?_
  have h : framedProduct (uConst f) (T.map fun k : ℕ+ => (k : ℤ)) =
      mapCoeff uConst (gPos f T) := by rw [gPos, mapCoeff_framedProduct, toInts]
  rw [h, mul_comm _ (mapCoeff uConst _), uPart_mul_map, mul_comm]
  rfl

variable (f) in
/-- The cumulant extended to all exponents. -/
def fullCumulant (m : ℤ) (A : List ℕ+) : MvPolynomial ℕ (LaurentSeries ℂ) :=
  (if 0 < m then cumulant (gPos f) (posPart m) A else 0) + MvPolynomial.C (negWeight m A)

/-- The part of degree `0` of a connected part is the extended cumulant. -/
theorem IsInsertionBase.uPart_zero_connShifted (hb : IsInsertionBase f) (hf : f ≠ 0) (m : ℤ)
    (K : List ℕ+) : uPart 0 (connShifted f m K) = fullCumulant f m K := by
  refine (eq_connectedPart (D := fun L => uPart 0 (shifted f m L)) (M := gPos f)
    (X := fun A => uPart 0 (connShifted f m A)) (gPos_nil f)
    (fun L => sum_uPart_connShifted 0 m L) K).trans
    (eq_connectedPart (X := fullCumulant f m) (gPos_nil f) (fun L => ?_) K).symm
  rw [hb.uPart_zero hf L]
  simp only [fullCumulant, add_mul, splitSum_add]
  refine congrArg₂ _ ?_ rfl
  split_ifs
  · exact sum_splits_cumulant (gPos f) (gPos_nil f) _ L
  · simp only [zero_mul]
    exact splitSum_right_nil L _ fun _ _ _ => rfl

variable (f) in
/-- The connected insertion, up to the factor `ħ / 2`. -/
def connInsertion (m : ℤ) (A : List ℕ+) : MvPolynomial ℕ (LaurentSeries ℂ) :=
  ∑ i ∈ Finset.Icc 1 (m - 1), (cumulant (gPos f) (posPart i) (posPart (m - i) :: A) +
      splitSum A fun U W =>
        cumulant (gPos f) (posPart i) U * cumulant (gPos f) (posPart (m - i)) W) +
    2 * splitSum A (moveTerm (cumulant (gPos f)) m) + MvPolynomial.C (pairWeight m A) -
    (if A = [] ∧ m = 0 then MvPolynomial.C (HahnSeries.C (1 / 12 : ℂ)) else 0)

/-- The connected insertion recovers the insertion sum. -/
theorem sum_connInsertion (m : ℤ) (K : List ℕ+) :
    splitSum K (fun A T => connInsertion f m A * gPos f T) = insertionSum f m K := by
  simp only [connInsertion, add_mul, Finset.sum_mul, sub_eq_add_neg, splitSum_add,
    splitSum_finset, insertionSum]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) rfl) ?_
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sum_splits_cumulant_two (gPos f) (gPos_nil f) (posPart i) (posPart (m + -i)) K]
    simp only [add_mul, splitSum_add]
  · simp only [mul_assoc, ← mul_splitSum]
    refine congrArg _ ?_
    simp only [splitSum_mul]
    rw [← sum_splits_assoc K fun U W T => moveTerm (cumulant (gPos f)) m U W * gPos f T]
    refine splitSum_congr fun U R _ => ?_
    unfold moveTerm
    split
    · split_ifs
      · simp only [mul_assoc, ← mul_splitSum]
        rw [sum_splits_cumulant (gPos f) (gPos_nil f)]
      · simp only [zero_mul]
        exact splitSum_right_nil R _ fun _ _ _ => rfl
    · simp only [zero_mul]
      exact splitSum_right_nil R _ fun _ _ _ => rfl
  · rw [splitSum_left_nil K _ fun A T hA => by rw [if_neg (fun h => hA h.1)]; ring]
    simp only [true_and]
    ring

/-- **The insertion identity**: the part of degree `1` of a connected part. -/
theorem IsInsertionBase.two_mul_uPart_one_connShifted (hb : IsInsertionBase f) (hf : f ≠ 0)
    (m : ℤ) (K : List ℕ+) :
    2 * uPart 1 (connShifted f m K) =
      MvPolynomial.C (HahnSeries.single 1 1) * connInsertion f m K := by
  refine (eq_connectedPart (D := fun L => 2 * uPart 1 (shifted f m L)) (M := gPos f)
    (X := fun A => 2 * uPart 1 (connShifted f m A)) (gPos_nil f) (fun L => ?_) K).trans
    (eq_connectedPart (X := fun A => MvPolynomial.C (HahnSeries.single 1 1) *
      connInsertion f m A) (gPos_nil f) (fun L => ?_) K).symm
  · simp only [mul_assoc, ← mul_splitSum, sum_uPart_connShifted]
  · simp only [mul_assoc, ← mul_splitSum, sum_connInsertion, hb.uPart_one hf L]

end Homfly.TorusKnot
