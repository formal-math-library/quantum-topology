/-
Connected correlators as cumulants of iterated derivatives.
-/
import Canon.Lemmas.Homfly.TorusKnot.OrderedCorrelator
import Canon.Lemmas.Homfly.TorusKnot.Splittings
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.MvPowerSeries.Derivative

/-!
# The coefficients of a logarithm as cumulants

The iterated derivatives at the origin of a product are sums over splittings, so those of the
logarithm of a series with constant term `1` are the cumulants of those of the series.

## Main results

* `Homfly.TorusKnot.splitSum_map`, `Homfly.TorusKnot.cumulant_map`: change of index.
* `Homfly.TorusKnot.cumulant_mul_prod`: a multiplicative factor passes through cumulants.
* `Homfly.TorusKnot.derivAt_eq`: iterated derivatives as coefficients.
* `Homfly.TorusKnot.derivAt_mul`: the rule of Leibniz.
* `Homfly.TorusKnot.orderedCorrelator_eq_cumulant`: correlators as cumulants.
-/

noncomputable section

open MvPowerSeries

namespace Homfly.TorusKnot

section Splittings

variable {α β : Type*}

/-- A multiplicative factor of the lists passes through sums over splittings. -/
theorem splitSum_mul_prod {A : Type*} [CommSemiring A] (g : α → A) (L : List α)
    (F : List α → List α → A) :
    splitSum L (fun S T => (S.map g).prod * (T.map g).prod * F S T) =
      (L.map g).prod * splitSum L F := by
  induction L generalizing F with
  | nil => simp
  | cons x L ih =>
    rw [splitSum_cons, splitSum_cons, List.map_cons, List.prod_cons, mul_add, mul_assoc, mul_assoc,
      ← ih, ← ih, mul_splitSum, mul_splitSum]
    refine congrArg₂ _ (splitSum_congr fun S T _ => ?_) (splitSum_congr fun S T _ => ?_) <;>
    · simp only [List.map_cons, List.prod_cons]
      ring

/-- Cumulants of the image of a list. -/
theorem cumulant_map {A : Type*} [CommRing A] (φ : β → α) (G : List α → A) (hG : G [] = 1) (m : β)
    (K : List β) :
    cumulant G (φ m) (K.map φ) = cumulant (fun S => G (S.map φ)) m K := by
  refine eq_connectedPart (X := fun S => cumulant G (φ m) (S.map φ)) (by simpa) (fun L => ?_) K
  exact (splitSum_map φ L fun S T => cumulant G (φ m) S * G T).symm.trans
    (sum_splits_cumulant G hG (φ m) (L.map φ))

/-- A multiplicative factor of the lists passes through cumulants. -/
theorem cumulant_mul_prod {A : Type*} [CommRing A] (g : α → A) (G : List α → A) (hG : G [] = 1)
    (m : α) (K : List α) :
    cumulant (fun L => (L.map g).prod * G L) m K =
      ((m :: K).map g).prod * cumulant G m K := by
  refine (eq_connectedPart (X := fun S => ((m :: S).map g).prod * cumulant G m S) (by simpa)
    (fun L => ?_) K).symm
  rw [splitSum_congr fun S T _ => show ((m :: S).map g).prod * cumulant G m S *
      ((T.map g).prod * G T) = g m * ((S.map g).prod * (T.map g).prod * (cumulant G m S * G T)) by
    simp only [List.map_cons, List.prod_cons]; ring]
  rw [← mul_splitSum, splitSum_mul_prod, sum_splits_cumulant G hG]
  simp only [List.map_cons, List.prod_cons, mul_assoc]

end Splittings

/-- The exponents of the monomial of a list of variables. -/
def listExponent (L : List ℕ) : ℕ →₀ ℕ :=
  (L.map fun j => Finsupp.single j 1).sum

/-- One more variable raises the factorial of the multiplicities by its multiplicity. -/
theorem prod_factorial_add_single (μ : ℕ →₀ ℕ) (j : ℕ) :
    ((μ + Finsupp.single j 1).prod fun _ k => k.factorial) =
      (μ j + 1) * μ.prod fun _ k => k.factorial := by
  classical
  rw [← Finsupp.mul_prod_erase' (μ + Finsupp.single j 1) j _ (fun _ => rfl),
    ← Finsupp.mul_prod_erase' μ j _ (fun _ => rfl), Finsupp.erase_add, Finsupp.erase_single,
    add_zero, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, mul_assoc]

variable {K : Type*} [CommRing K]

/-- The iterated derivative at the origin along the variables of a list. -/
def derivAt : List ℕ → MvPowerSeries ℕ K →ₗ[K] K
  | [] => MvPowerSeries.coeff 0
  | j :: L => (derivAt L).comp (pderiv K j).toLinearMap

/-- The derivative along no variable is the constant term. -/
@[simp]
theorem derivAt_nil (F : MvPowerSeries ℕ K) : derivAt [] F = constantCoeff F :=
  coeff_zero_eq_constantCoeff_apply F

/-- The first variable first. -/
@[simp]
theorem derivAt_cons (j : ℕ) (L : List ℕ) (F : MvPowerSeries ℕ K) :
    derivAt (j :: L) F = derivAt L (pderiv K j F) :=
  rfl

/-- Iterated derivatives are coefficients times the order of the symmetries. -/
theorem derivAt_eq (L : List ℕ) (F : MvPowerSeries ℕ K) :
    derivAt L F =
      ((listExponent L).prod fun _ k => k.factorial) • coeff (listExponent L) F := by
  induction L generalizing F with
  | nil => simp [listExponent, coeff_zero_eq_constantCoeff_apply]
  | cons j L ih =>
    rw [derivAt_cons, ih, coeff_pderiv,
      show listExponent (j :: L) = listExponent L + Finsupp.single j 1 by
        simp [listExponent, add_comm],
      prod_factorial_add_single, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    ring

/-- **The rule of Leibniz** for iterated derivatives. -/
theorem derivAt_mul (L : List ℕ) (F G : MvPowerSeries ℕ K) :
    derivAt L (F * G) = splitSum L fun S T => derivAt S F * derivAt T G := by
  induction L generalizing F G with
  | nil => simp
  | cons j L ih =>
    rw [derivAt_cons, Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul,
      mul_comm G, ih, ih, splitSum_cons, add_comm]
    rfl

/-- A power of a series without constant term has no derivatives of lower order. -/
theorem derivAt_pow_eq_zero {F : MvPowerSeries ℕ K} (hF : constantCoeff F = 0) {L : List ℕ}
    {k : ℕ} (h : L.length < k) : derivAt L (F ^ k) = 0 := by
  induction k generalizing L with
  | zero => omega
  | succ k ih =>
    rw [pow_succ', derivAt_mul]
    refine (splitSum_congr (G := fun _ _ => (0 : K)) fun S T hl => ?_).trans ?_
    · rcases eq_or_ne S [] with rfl | hS
      · rw [derivAt_nil, hF, zero_mul]
      · rw [ih (by have := List.length_pos_iff.2 hS; omega), mul_zero]
    · simp [splitSum]

/-- A series of high order absorbs a factor. -/
theorem derivAt_mul_pow_eq_zero {F : MvPowerSeries ℕ K} (hF : constantCoeff F = 0)
    (G : MvPowerSeries ℕ K) {L : List ℕ} {k : ℕ} (h : L.length < k) :
    derivAt L (G * F ^ k) = 0 := by
  rw [derivAt_mul]
  refine (splitSum_congr (G := fun _ _ => (0 : K)) fun S T hl => ?_).trans (by simp [splitSum])
  rw [derivAt_pow_eq_zero hF (by omega), mul_zero]

variable [Algebra ℚ K]

/-- The derivative of the logarithm of a series with constant term `1`, truncated. -/
theorem pderiv_logSum_mul (Z : MvPowerSeries ℕ K) (j N : ℕ) :
    pderiv K j (∑ k ∈ Finset.Icc 1 N, algebraMap ℚ K ((-1) ^ (k + 1) / k) • (Z - 1) ^ k) * Z =
      pderiv K j Z - pderiv K j Z * (1 - Z) ^ N := by
  have hterm : ∀ i : ℕ, pderiv K j
      (algebraMap ℚ K ((-1) ^ (i + 1 + 1) / (i + 1 : ℕ)) • (Z - 1) ^ (i + 1)) =
        pderiv K j Z * (1 - Z) ^ i := fun i => by
    rw [Derivation.map_smul, pderiv_pow, map_sub, pderiv_one, sub_zero, add_tsub_cancel_right,
      MvPowerSeries.smul_eq_C_mul, ← mul_assoc, ← mul_assoc,
      ← map_natCast (MvPowerSeries.C (σ := ℕ) (R := K)), ← map_mul,
      ← map_natCast (algebraMap ℚ K), ← map_mul,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero i)), map_pow, map_neg, map_one,
      map_pow, map_neg, map_one, pow_add, pow_add, ← neg_sub Z, neg_pow (Z - 1)]
    ring
  rw [map_sum, show Finset.Icc 1 N = (Finset.range N).map (addRightEmbedding 1) by
    rw [Finset.range_eq_Ico, Finset.map_add_right_Ico, zero_add]; rfl, Finset.sum_map]
  simp only [addRightEmbedding_apply, hterm]
  have hg := geom_sum_mul_neg (1 - Z) N
  rw [sub_sub_cancel] at hg
  rw [← Finset.mul_sum, mul_assoc, hg, mul_sub, mul_one]

/-- **The correlators are the cumulants** of the iterated derivatives of the generating series. -/
theorem orderedCorrelator_eq_cumulant (W : YoungDiagram → K)
    (hW : constantCoeff (generatingFunction W) = 1) {n : ℕ} (w₀ : ℕ+) (w : Fin n → ℕ+) :
    orderedCorrelator W (Fin.cons w₀ w) =
      cumulant (fun L => derivAt L (generatingFunction W)) ((w₀ : ℕ) - 1)
        (List.ofFn fun i => (w i : ℕ) - 1) := by
  classical
  set Z := generatingFunction W with hZ
  have h0 : constantCoeff (Z - 1) = 0 := by rw [map_sub, hW, map_one, sub_self]
  set j := (w₀ : ℕ) - 1
  let X : List ℕ → K := fun S => ∑ k ∈ Finset.Icc 1 (S.length + 1),
    algebraMap ℚ K ((-1) ^ (k + 1) / k) * derivAt (j :: S) ((Z - 1) ^ k)
  have hX : ∀ L : List ℕ, splitSum L (fun S T => X S * derivAt T Z) = derivAt (j :: L) Z := by
    intro L
    set N := L.length + 1 with hN
    have hstep : ∀ S T : List ℕ, S.length + T.length = L.length → X S * derivAt T Z =
        derivAt S (pderiv K j (∑ k ∈ Finset.Icc 1 N,
          algebraMap ℚ K ((-1) ^ (k + 1) / k) • (Z - 1) ^ k)) * derivAt T Z := fun S T hl => by
      simp only [← derivAt_cons, map_sum, map_smul, smul_eq_mul, X]
      refine congrArg (· * _) (Finset.sum_subset (Finset.Icc_subset_Icc le_rfl (by omega))
        fun k hk hk' => ?_)
      rw [derivAt_pow_eq_zero h0 (by simp at hk hk' ⊢; omega), mul_zero]
    rw [splitSum_congr hstep, ← derivAt_mul, pderiv_logSum_mul, map_sub,
      derivAt_mul_pow_eq_zero (by rw [← neg_sub, map_neg, h0, neg_zero]) _
        (show L.length < N by omega), sub_zero, derivAt_cons]
  rw [cumulant, ← eq_connectedPart (X := X) (by rw [derivAt_nil, hW]) hX]
  simp only [X, List.length_ofFn, orderedCorrelator, derivAt_eq, ← hZ]
  have he : listExponent (j :: List.ofFn fun i => (w i : ℕ) - 1) =
      ∑ i, Finsupp.single (((Fin.cons w₀ w : Fin (n + 1) → ℕ+) i : ℕ) - 1) 1 := by
    simp [listExponent, List.map_ofFn, List.sum_ofFn, Fin.sum_univ_succ, j]
  rw [he, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Algebra.smul_def, smul_comm]

end Homfly.TorusKnot
