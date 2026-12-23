/-
The correlators of a torus knot as polynomials in the Kähler parameter.
-/
import Canon.Lemmas.Homfly.TorusKnot.ExpansionFields
import Canon.Lemmas.Homfly.TorusKnot.FramedValue
import Canon.Lemmas.Homfly.TorusKnot.Homogeneous
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The correlators as polynomials in the Kähler parameter

Gluing two vertices evaluates a framed cumulant at `p_k ↦ (1 - q^k) / ς(k)` with a formal `q`.  A
cumulant is homogeneous, so in each order of the coupling the result is a polynomial in `q` of at
most the degree of the cumulant, and a number `q` with `λ q = 1` gives the correlator of the torus
knot at `λ` up to a power of `l`, the square root of `λ`.

## Main definitions

* `Homfly.TorusKnot.evalSigma φ x`: the evaluation `p_k ↦ x_k / ς(k)` over any ring under `ℂ`.
* `Homfly.TorusKnot.gluedPoly f g m K`: the polynomial in `q`.

## Main results

* `Homfly.TorusKnot.eval_gluedPoly`: its values are expansion coefficients.
* `Homfly.TorusKnot.natDegree_gluedPoly_le`: the degree.
* `Homfly.TorusKnot.coeff_connectedCorrelator_eq_eval_gluedPoly`: the correlators.
* `Homfly.TorusKnot.hasSum_eval_gluedPoly`: a formal series in `q` with the glued value sums to
  the value at every number.
-/

noncomputable section

open MvPolynomial SymmetricFunction

namespace Homfly.TorusKnot

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The evaluation `p_k ↦ x_k / ς(k)` over a ring receiving the complex numbers, the variable
with index `j` being `p_(j+1)`. -/
def evalSigma (φ : ℂ →+* R) (x : ℕ → R) :
    MvPolynomial ℕ (LaurentSeries ℂ) →+* LaurentSeries R :=
  eval₂Hom (laurentMap φ) fun j =>
    HahnSeries.C (x j) * laurentMap φ (varsigma ((j + 1 : ℕ) : ℂ))⁻¹

/-- The scaled evaluation is such an evaluation. -/
theorem evalScaled_eq_evalSigma (l : ℂˣ) (lam : ℂ) :
    evalScaled l lam =
      evalSigma (RingHom.id ℂ) fun j => ((l⁻¹ : ℂˣ) : ℂ) ^ (j + 1) * (lam ^ (j + 1) - 1) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_
  · rw [evalScaled, evalSigma, eval_C, eval₂Hom_C]
    exact (HahnSeries.ext rfl : laurentMap (RingHom.id ℂ) c = c).symm
  · rw [evalScaled, evalSigma, eval_X, eval₂Hom_X', div_eq_mul_inv]
    exact congrArg _ (HahnSeries.ext rfl :
      laurentMap (RingHom.id ℂ) (varsigma ((j + 1 : ℕ) : ℂ))⁻¹ = _).symm

/-- A map of coefficients carries one evaluation to the other. -/
theorem laurentMap_evalSigma (φ : ℂ →+* R) (ψ : R →+* S) (x : ℕ → R)
    (G : MvPolynomial ℕ (LaurentSeries ℂ)) :
    laurentMap ψ (evalSigma φ x G) = evalSigma (ψ.comp φ) (fun j => ψ (x j)) G := by
  refine RingHom.congr_fun (f := (laurentMap ψ).comp (evalSigma φ x))
    (MvPolynomial.ringHom_ext (fun c => ?_) fun j => ?_) G
  · simp only [RingHom.comp_apply, evalSigma, eval₂Hom_C]
    exact HahnSeries.ext rfl
  · simp only [RingHom.comp_apply, evalSigma, eval₂Hom_X', map_mul]
    exact congrArg₂ (· * ·) (by
      ext n
      show ψ ((HahnSeries.C (x j)).coeff n) = (HahnSeries.C (ψ (x j))).coeff n
      simp only [HahnSeries.C_apply, HahnSeries.coeff_single, apply_ite ψ, map_zero]
      congr)
      (HahnSeries.ext rfl)

/-- A monomial is evaluated to one series times a constant. -/
theorem evalSigma_monomial (φ : ℂ →+* R) (x : ℕ → R) (μ : ℕ →₀ ℕ) (c : LaurentSeries ℂ) :
    evalSigma φ x (monomial μ c) = HahnSeries.C (μ.prod fun j k => x j ^ k) *
      laurentMap φ (c * μ.prod fun j k => (varsigma ((j + 1 : ℕ) : ℂ))⁻¹ ^ k) := by
  rw [evalSigma, eval₂Hom_monomial, map_mul, map_finsuppProd, map_finsuppProd]
  simp only [mul_pow, Finsupp.prod_mul, map_pow]
  ring

/-- On a homogeneous function a rescaling of the power sums is a power of the scale. -/
theorem evalSigma_scale (φ : ℂ →+* R) (t : R) (x : ℕ → R)
    {G : MvPolynomial ℕ (LaurentSeries ℂ)} {n : ℕ} (hG : IsWeightedHomogeneous partWeight G n) :
    evalSigma φ (fun j => t ^ (j + 1) * x j) G = HahnSeries.C (t ^ n) * evalSigma φ x G := by
  rw [G.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ hμ => ?_
  have hw : (μ.prod fun j k => (t ^ (j + 1)) ^ k) = t ^ n := by
    rw [← hG (mem_support_iff.1 hμ), Finsupp.weight_apply, Finsupp.prod, Finsupp.sum,
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← pow_mul, smul_eq_mul, mul_comm]
    rfl
  rw [evalSigma_monomial, evalSigma_monomial]
  simp only [mul_pow, Finsupp.prod_mul, hw, map_mul, mul_assoc]

/-- A coefficient of the evaluation at `p_k ↦ (1 - q^k) / ς(k)` has at most the degree of the
function in `q`. -/
theorem natDegree_coeff_evalSigma_le {G : MvPolynomial ℕ (LaurentSeries ℂ)} {n : ℕ}
    (hG : IsWeightedHomogeneous partWeight G n) (e : ℤ) :
    ((evalSigma Polynomial.C (fun j => 1 - Polynomial.X ^ (j + 1)) G).coeff e).natDegree ≤ n := by
  rw [G.as_sum, map_sum, HahnSeries.coeff_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun μ hμ => ?_
  rw [evalSigma_monomial, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [show (laurentMap (Polynomial.C : ℂ →+* Polynomial ℂ) _).coeff e = Polynomial.C _ from rfl,
    Polynomial.natDegree_C, add_zero, ← hG (mem_support_iff.1 hμ), Finsupp.weight_apply,
    Finsupp.prod, Finsupp.sum]
  refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  refine Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ ?_)
  exact (Polynomial.natDegree_sub_le _ _).trans (by simp [partWeight])

/-- At a number `q` with `λ q = 1` the evaluation is the scaled one times `(l q)^n`. -/
theorem eval_coeff_evalSigma {G : MvPolynomial ℕ (LaurentSeries ℂ)} {n : ℕ}
    (hG : IsWeightedHomogeneous partWeight G n) (l : ℂˣ) {lam q : ℂ} (h : lam * q = 1) (e : ℤ) :
    ((evalSigma Polynomial.C (fun j => 1 - Polynomial.X ^ (j + 1)) G).coeff e).eval q =
      ((l : ℂ) * q) ^ n * (evalScaled l lam G).coeff e := by
  have h1 := laurentMap_evalSigma Polynomial.C (Polynomial.evalRingHom q)
    (fun j => 1 - Polynomial.X ^ (j + 1)) G
  have h2 : evalSigma (RingHom.id ℂ) (fun j => 1 - q ^ (j + 1)) G =
      HahnSeries.C (((l : ℂ) * q) ^ n) * evalScaled l lam G := by
    rw [evalScaled_eq_evalSigma, ← evalSigma_scale _ _ _ hG]
    congr 2
    funext j
    rw [← mul_assoc, ← mul_pow, mul_comm (l : ℂ), mul_assoc q, Units.mul_inv, mul_one, mul_sub,
      ← mul_pow, mul_comm q, h, one_pow, mul_one]
  have hid : (Polynomial.evalRingHom q).comp Polynomial.C = RingHom.id ℂ :=
    RingHom.ext fun c => Polynomial.eval_C
  rw [hid] at h1
  simp only [map_sub, map_one, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_X] at h1
  rw [h2] at h1
  have := congrArg (fun s : LaurentSeries ℂ => s.coeff e) h1
  simp only [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul] at this
  exact this

/-- The value in genus `g` of the cumulant of the exponents `m :: K` with two vertices glued, as
a polynomial in the Kähler parameter `q`. -/
def gluedPoly (f : ℂ) (g : ℕ) (m : ℕ+) (K : List ℕ+) : Polynomial ℂ :=
  (evalSigma Polynomial.C (fun j => 1 - Polynomial.X ^ (j + 1)) (cumulant (gPos f) m K)).coeff
    (2 * (g : ℤ) - 1 + K.length)

/-- The degree of the polynomial. -/
theorem natDegree_gluedPoly_le (f : ℂ) (g : ℕ) (m : ℕ+) (K : List ℕ+) :
    (gluedPoly f g m K).natDegree ≤ (m : ℕ) + (K.map PNat.val).sum :=
  natDegree_coeff_evalSigma_le (isWeightedHomogeneous_cumulant_gPos f m K) _

/-- The sum of the exponents as a natural number. -/
theorem exponentSum_eq_natCast_sum (K : List ℕ+) :
    exponentSum K = (((K.map PNat.val).sum : ℕ) : ℤ) := by
  induction K with
  | nil => simp [exponentSum]
  | cons k K ih =>
    rw [exponentSum_cons, ih, List.map_cons, List.sum_cons]
    push_cast
    rfl

/-- **The values of the polynomial** are expansion coefficients at `λ = 1 / q`. -/
theorem eval_gluedPoly (f : ℂ) (l : ℂˣ) {lam q : ℂ} (h : lam * q = 1) (g : ℕ) (m : ℕ+)
    (K : List ℕ+) :
    (gluedPoly f g m K).eval q =
      q ^ ((m : ℕ) + (K.map PNat.val).sum) * expansionCoeff f l lam g ((m : ℕ) : ℤ) K := by
  have hm : (0 : ℤ) < ((m : ℕ) : ℤ) := Int.natCast_pos.2 m.pos
  have hneg : negWeight ((m : ℕ) : ℤ) K = 0 := by
    rcases K with _ | ⟨k, _ | ⟨k', A⟩⟩
    · rfl
    · exact if_neg (by omega)
    · rfl
  have hfull : fullCumulant f ((m : ℕ) : ℤ) K = cumulant (gPos f) m K := by
    rw [fullCumulant, if_pos hm, hneg, map_zero, add_zero]
    congr 1
    rw [posPart, Int.toNat_natCast]
    exact PNat.coe_toPNat' m
  rw [gluedPoly, eval_coeff_evalSigma (isWeightedHomogeneous_cumulant_gPos f m K) l h,
    expansionCoeff, genusCoeff, hfull, exponentSum_eq_natCast_sum, ← Nat.cast_add, zpow_natCast,
    mul_pow]
  ring

/-- **The correlators of the torus knot** at `λ = 1 / q` are values of the polynomial. -/
theorem coeff_connectedCorrelator_eq_eval_gluedPoly {P Q : ℕ} (hP : 0 < P) (hQ : 0 < Q) (l : ℂˣ)
    {q : ℂ} (hq : (l : ℂ) ^ 2 * q = 1) (g : ℕ) {h : ℕ} (w : Fin (h + 1) → ℕ+) :
    (connectedCorrelator (colouredTorusKnot P Q l) w).coeff (2 * (g : ℤ) - 2 + (h + 1 : ℕ)) =
      (l : ℂ) ^ ((P + Q) * ∑ i, (w i : ℕ)) *
        (gluedPoly ((Q : ℂ) / P) g (P.toPNat hP * w 0)
          (List.ofFn fun i => P.toPNat hP * w i.succ)).eval q := by
  obtain ⟨w₀, w, rfl⟩ : ∃ (w₀ : ℕ+) (v : Fin h → ℕ+), w = Fin.cons w₀ v :=
    ⟨w 0, Fin.tail w, (Fin.cons_self_tail w).symm⟩
  simp only [Fin.cons_zero, Fin.cons_succ]
  set K := List.ofFn fun i => P.toPNat hP * w i with hK
  set N := P * ∑ i, ((Fin.cons w₀ w : Fin (h + 1) → ℕ+) i : ℕ) with hNdef
  have hmul : ∀ x : ℕ+, ((P.toPNat hP * x : ℕ+) : ℕ) = P * (x : ℕ) := fun x => PNat.mul_coe _ _
  have hN : ((P.toPNat hP * w₀ : ℕ+) : ℕ) + (K.map PNat.val).sum = N := by
    rw [hNdef, Fin.sum_univ_succ, Nat.mul_add, Finset.mul_sum, hK, List.map_ofFn, List.sum_ofFn]
    simp only [Fin.cons_zero, Fin.cons_succ]
    exact congrArg₂ (· + ·) (hmul _) (Finset.sum_congr rfl fun i _ => hmul _)
  have hexp : (P : ℤ) * (w₀ : ℕ) + ∑ i, (P : ℤ) * (w i : ℕ) = (N : ℤ) := by
    rw [hNdef, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    push_cast
    rw [mul_add, Finset.mul_sum]
  have hprod : (∏ i, ((Fin.cons w₀ w : Fin (h + 1) → ℕ+) i : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => Nat.cast_ne_zero.2 (PNat.ne_zero _)
  have hcast : (P : ℤ) * (w₀ : ℕ) = (((P.toPNat hP * w₀ : ℕ+) : ℕ) : ℤ) := by
    rw [hmul]
    push_cast
    rfl
  rw [coeff_connectedCorrelator_eq_mul, coeff_orderedCorrelator hP hQ, hexp,
    eval_gluedPoly _ l hq, hN, hcast, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum,
    ← Finset.mul_sum, zpow_neg, zpow_natCast, add_mul, pow_add, ← hNdef]
  have hlN : ((l : ℂ) ^ N)⁻¹ = (l : ℂ) ^ N * q ^ N :=
    inv_eq_of_mul_eq_one_right (by rw [← mul_assoc, ← mul_pow, ← mul_pow, ← sq, hq, one_pow])
  rw [hlN]
  field_simp
  ring

/-- **Formal and numerical `q`**: a formal series in `q` with the glued value has at every
number the sum that is the value of the polynomial. -/
theorem hasSum_eval_gluedPoly {f : ℂ} {g : ℕ} {m : ℕ+} {K : List ℕ+} {a : ℕ → ℂ}
    (ha : PowerSeries.mk a =
      (evalSigma ((PowerSeries.C : ℂ →+* PowerSeries ℂ)) (fun j => 1 - PowerSeries.X ^ (j + 1))
        (cumulant (gPos f) m K)).coeff (2 * (g : ℤ) - 1 + K.length)) (q : ℂ) :
    HasSum (fun d => a d * q ^ d) ((gluedPoly f g m K).eval q) := by
  have hmap := laurentMap_evalSigma Polynomial.C (Polynomial.coeToPowerSeries.ringHom (R := ℂ))
    (fun j => 1 - Polynomial.X ^ (j + 1)) (cumulant (gPos f) m K)
  have hC : (Polynomial.coeToPowerSeries.ringHom (R := ℂ)).comp Polynomial.C = PowerSeries.C :=
    RingHom.ext fun c => by simp
  rw [hC] at hmap
  simp only [map_sub, map_one, map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X] at hmap
  rw [← hmap] at ha
  have hcoe : PowerSeries.mk a = ((gluedPoly f g m K : Polynomial ℂ) : PowerSeries ℂ) := ha
  have hcoeff : ∀ d, a d = (gluedPoly f g m K).coeff d := fun d => by
    simpa using congrArg (PowerSeries.coeff d) hcoe
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  simp only [hcoeff]
  exact hasSum_sum_of_ne_finset_zero fun d hd => by
    rw [Polynomial.notMem_support_iff.1 hd, zero_mul]

end Homfly.TorusKnot
