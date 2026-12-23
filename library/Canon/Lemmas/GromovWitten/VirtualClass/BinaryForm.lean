/-
Points of the sphere as the zeros of a polynomial.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPolynomial
import Canon.Lemmas.GromovWitten.VirtualClass.FormSpace
import Canon.Lemmas.GromovWitten.VirtualClass.Moebius
import Mathlib.Algebra.Polynomial.Homogenize
import Mathlib.Data.Sym.Basic

/-!
# Points of the sphere as zeros

Any `r` points of the sphere are the zeros of a polynomial of degree at most `r`, with `∞` for the
missing degree: the product of the `X - b` over the finite points `b`.  So they are a point of the
projective space `FormSpace r`.

## Main definitions

* `GromovWitten.rootPolynomial`: the product of the `X - b`.
* `GromovWitten.FormSpace.ofPoints`: the point of the projective space.

## Main results

* `GromovWitten.FormSpace.smul_ofPoints`: the multiplicative group moves the points by `z ↦ t z`.
* `GromovWitten.FormSpace.tendsto_ofPoints`: points converge when a Möbius transformation moves them
  to finite points whose power sums converge.
-/

open Polynomial Filter Topology OnePoint
open Finset.HasAntidiagonal (antidiagonal)

noncomputable section

namespace GromovWitten

/-- The linear polynomial with a zero at a point of the sphere, constant if the point is `∞`. -/
def rootFactor (b : OnePoint ℂ) : ℂ[X] :=
  b.elim 1 fun z => X - C z

@[simp]
theorem rootFactor_coe (z : ℂ) : rootFactor z = X - C z :=
  rfl

@[simp]
theorem rootFactor_infty : rootFactor ∞ = 1 :=
  rfl

/-- The factors are monic. -/
theorem monic_rootFactor (b : OnePoint ℂ) : (rootFactor b).Monic := by
  induction b using OnePoint.rec
  exacts [monic_one, monic_X_sub_C _]

/-- The factors are linear. -/
theorem natDegree_rootFactor_le (b : OnePoint ℂ) : (rootFactor b).natDegree ≤ 1 := by
  induction b using OnePoint.rec <;> simp

/-- The **polynomial with given zeros** on the sphere. -/
def rootPolynomial (B : Multiset (OnePoint ℂ)) : ℂ[X] :=
  (B.map rootFactor).prod

@[simp]
theorem rootPolynomial_zero : rootPolynomial 0 = 1 := by
  simp [rootPolynomial]

@[simp]
theorem rootPolynomial_cons (b : OnePoint ℂ) (B : Multiset (OnePoint ℂ)) :
    rootPolynomial (b ::ₘ B) = rootFactor b * rootPolynomial B := by
  simp [rootPolynomial]

/-- The polynomial is monic. -/
theorem monic_rootPolynomial (B : Multiset (OnePoint ℂ)) : (rootPolynomial B).Monic :=
  monic_multiset_prod_of_monic _ _ fun b _ => monic_rootFactor b

/-- The degree is at most the number of points. -/
theorem natDegree_rootPolynomial_le (B : Multiset (OnePoint ℂ)) :
    (rootPolynomial B).natDegree ≤ Multiset.card B := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons b B ih =>
    rw [rootPolynomial_cons, Multiset.card_cons, add_comm]
    exact natDegree_mul_le.trans (add_le_add (natDegree_rootFactor_le b) ih)

/-! ### Möbius transformations -/

/-- The polynomial `P((a z + b) / (c z + d)) (c z + d)^r`. -/
def substituted (A : GL (Fin 2) ℂ) (r : ℕ) (P : ℂ[X]) : ℂ[X] :=
  MvPolynomial.aeval ![C (A 0 0) * X + C (A 0 1), C (A 1 0) * X + C (A 1 1)] (P.homogenize r)

/-- The coefficients after a substitution. -/
theorem coeff_substituted (A : GL (Fin 2) ℂ) (r : ℕ) (P : ℂ[X]) (j : ℕ) :
    (substituted A r P).coeff j = ∑ k ∈ antidiagonal r, P.coeff k.1 *
      ((C (A 0 0) * X + C (A 0 1)) ^ k.1 * (C (A 1 0) * X + C (A 1 1)) ^ k.2 : ℂ[X]).coeff j := by
  rw [substituted, homogenize, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two,
    ← C_eq_algebraMap, coeff_C_mul]
  simp

/-- The substitution in one factor. -/
theorem exists_substituted_rootFactor (A : GL (Fin 2) ℂ) (b : OnePoint ℂ) :
    ∃ c : ℂ, c ≠ 0 ∧ substituted A 1 (rootFactor (A • b)) = C c * rootFactor b := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 ≠ 0 := by
    have := A.det_ne_zero
    rwa [Matrix.det_fin_two] at this
  have hX : ∀ z : ℂ, substituted A 1 (rootFactor (z : OnePoint ℂ)) =
      C (A 0 0 - z * A 1 0) * X + C (A 0 1 - z * A 1 1) := fun z => by
    have h := (homogenizeLM (R := ℂ) 1).map_sub X (C z)
    simp only [homogenizeLM_apply] at h
    rw [substituted, rootFactor_coe, h]
    simp
    ring
  have hY : substituted A 1 (rootFactor ∞) = C (A 1 0) * X + C (A 1 1) := by simp [substituted]
  have hlin : ∀ c z α β : ℂ, α = c → β = -(c * z) →
      (C α * X + C β : ℂ[X]) = C c * rootFactor (z : OnePoint ℂ) := fun c z α β hα hβ => by
    rw [hα, hβ, rootFactor_coe, C_neg, C_mul]
    ring
  induction b using OnePoint.rec with
  | infty =>
    rw [smul_infty_eq_ite]
    split_ifs with h
    · exact ⟨A 1 1, fun h' => hdet (by simp [h, h']), hY.trans (by simp [h])⟩
    · refine ⟨A 0 1 - A 0 0 / A 1 0 * A 1 1, fun h' => hdet ?_, ?_⟩
      · field_simp at h'
        linear_combination -h'
      · rw [hX]
        simp [h]
  | coe z =>
    rw [smul_some_eq_ite]
    split_ifs with h
    · refine ⟨A 1 0, fun h' => hdet ?_, hY.trans (hlin _ _ _ _ rfl ?_)⟩
      · simp only [h', zero_mul, zero_add] at h
        simp [h, h']
      · linear_combination h
    · obtain ⟨D, hD⟩ : ∃ D, A 1 0 * z + A 1 1 = D := ⟨_, rfl⟩
      rw [hD] at h ⊢
      refine ⟨(A 0 0 * A 1 1 - A 0 1 * A 1 0) / D, div_ne_zero hdet h,
        (hX _).trans (hlin _ _ _ _ ?_ ?_)⟩
      · field_simp
        linear_combination -A 0 0 * hD
      · field_simp
        linear_combination -A 0 1 * hD

/-- **Möbius transformations**: the polynomial with the moved zeros, after the substitution, is a
multiple of the polynomial. -/
theorem exists_substituted_rootPolynomial (A : GL (Fin 2) ℂ) (B : Multiset (OnePoint ℂ)) :
    ∃ c : ℂ, c ≠ 0 ∧ substituted A (Multiset.card B) (rootPolynomial (B.map (A • ·))) =
      C c * rootPolynomial B := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp [substituted]⟩
  | cons b B ih =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨c', hc', h'⟩ := exists_substituted_rootFactor A b
    refine ⟨c' * c, mul_ne_zero hc' hc, ?_⟩
    rw [substituted] at h h'
    rw [Multiset.map_cons, rootPolynomial_cons, rootPolynomial_cons, Multiset.card_cons, add_comm,
      substituted, homogenize_mul _ _ (natDegree_rootFactor_le _)
        ((natDegree_rootPolynomial_le _).trans_eq (Multiset.card_map _ _)), map_mul, h, h', C_mul]
    ring

/-- The polynomial with zeros that are moved by `z ↦ t z`. -/
theorem exists_rootPolynomial_dilation (t : ℂˣ) (B : Multiset (OnePoint ℂ)) :
    ∃ c : ℂ, c ≠ 0 ∧ rootPolynomial (B.map (FixedMaps.dilation t • ·)) =
      C c * (rootPolynomial B).comp (C (t : ℂ)⁻¹ * X) := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp⟩
  | cons b B ih =>
    obtain ⟨c, hc, h⟩ := ih
    obtain ⟨c', hc', h'⟩ : ∃ c' : ℂ, c' ≠ 0 ∧ rootFactor (FixedMaps.dilation t • b) =
        C c' * (rootFactor b).comp (C (t : ℂ)⁻¹ * X) := by
      induction b using OnePoint.rec with
      | infty => exact ⟨1, one_ne_zero, by simp⟩
      | coe z =>
        refine ⟨t, t.ne_zero, ?_⟩
        rw [FixedMaps.dilation_smul_coe, rootFactor_coe, rootFactor_coe, sub_comp, X_comp, C_comp,
          mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ t.ne_zero, C_1, one_mul, C_mul]
    refine ⟨c' * c, mul_ne_zero hc' hc, ?_⟩
    rw [Multiset.map_cons, rootPolynomial_cons, rootPolynomial_cons, h, h', mul_comp, C_mul]
    ring

namespace FormSpace

variable {r : ℕ}

/-- The coefficients of the polynomial with `r` given zeros. -/
def coeffs (B : Sym (OnePoint ℂ) r) : NonzeroForm r :=
  ⟨fun j => (rootPolynomial B.1).coeff j, fun h => one_ne_zero
    ((monic_rootPolynomial B.1).symm.trans (congrFun h ⟨(rootPolynomial B.1).natDegree,
      Nat.lt_succ_of_le ((natDegree_rootPolynomial_le B.1).trans_eq B.2)⟩))⟩

/-- **The divisor** of `r` points of the sphere. -/
def ofPoints (B : Sym (OnePoint ℂ) r) : FormSpace r :=
  mk (coeffs B)

/-- Two polynomials that differ by a factor have the same zeros. -/
theorem mk_eq_mk_of_smul {a b : NonzeroForm r} {c : ℂ} (h : a.1 = c • b.1) : mk a = mk b :=
  (Projectivization.mk_eq_mk_iff' ℂ a.1 b.1 a.2 b.2).2 ⟨c, h.symm⟩

/-- **The multiplicative group** moves the points by `z ↦ t z`. -/
theorem smul_ofPoints (t : Unit → ℂˣ) (B : Sym (OnePoint ℂ) r) :
    t • ofPoints B = ofPoints (B.map (FixedMaps.dilation (t ()) • ·)) := by
  obtain ⟨c, hc, h⟩ := exists_rootPolynomial_dilation (t ()) B.1
  refine (smul_mk (t, 1) (coeffs B)).trans (mk_eq_mk_of_smul (c := c⁻¹) (funext fun j => ?_))
  have h1 := congrArg (fun P : ℂ[X] => P.coeff j) h
  simp only [coeff_C_mul, comp_C_mul_X_coeff] at h1
  rw [Pi.smul_apply, smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hc]
  refine (congrArg (c * ·) ?_).trans h1.symm
  simp [NonzeroForm.smul_val, Units.smul_def, coeffs, mul_comm]

/-- The divisor `j [0] + (r - j) [∞]`. -/
theorem ofPoints_eq_point {B : Sym (OnePoint ℂ) r} {j : Fin (r + 1)}
    (h : B.1 = .replicate j ((0 : ℂ) : OnePoint ℂ) + .replicate (r - j) ∞) :
    ofPoints B = point j := by
  have h1 : rootPolynomial B.1 = X ^ (j : ℕ) := by
    rw [h]
    simp [rootPolynomial]
  refine congrArg mk (Subtype.ext (funext fun i => ?_))
  change (rootPolynomial B.1).coeff i = _
  rw [h1, coeff_X_pow]
  simp [Pi.single_apply, Fin.ext_iff]

/-- **Convergence.**  If a Möbius transformation moves all points to finite ones and the power sums
of these converge, then so do the divisors. -/
theorem tendsto_ofPoints {α : Type*} {l : Filter α} (A : GL (Fin 2) ℂ) {B : α → Sym (OnePoint ℂ) r}
    {B₀ : Sym (OnePoint ℂ) r} {D : α → Multiset ℂ} {D₀ : Multiset ℂ}
    (hD : ∀ a, (B a).1.map (A • ·) = (D a).map (↑)) (hD₀ : B₀.1.map (A • ·) = D₀.map (↑))
    (h : ∀ m, Tendsto (fun a => powerSum m (D a)) l (𝓝 (powerSum m D₀))) :
    Tendsto (fun a => ofPoints (B a)) l (𝓝 (ofPoints B₀)) := by
  have key : ∀ (S : Sym (OnePoint ℂ) r) (T : Multiset ℂ), S.1.map (A • ·) = T.map (↑) →
      ∃ hne, ofPoints S = mk ⟨fun j => ∑ k ∈ antidiagonal r,
        (∑ i ∈ Finset.range (r + 1), rootCoeff T i * (X ^ (r - i) : ℂ[X]).coeff k.1) *
          ((C (A 0 0) * X + C (A 0 1)) ^ k.1 * (C (A 1 0) * X + C (A 1 1)) ^ k.2 : ℂ[X]).coeff j,
        hne⟩ := fun S T hS => by
    have hcard : Multiset.card T = r := by
      rw [← Multiset.card_map ((↑) : ℂ → OnePoint ℂ) T, ← hS, Multiset.card_map, S.2]
    obtain ⟨c, hc, h⟩ := exists_substituted_rootPolynomial A S.1
    have h1 : rootPolynomial (T.map (↑)) = (T.map fun b => X - C b).prod := by
      rw [rootPolynomial, Multiset.map_map]
      rfl
    rw [S.2, hS, h1, prod_X_sub_C_eq_sum_rootCoeff, hcard] at h
    have h2 : (fun j : Fin (r + 1) => ∑ k ∈ antidiagonal r,
        (∑ i ∈ Finset.range (r + 1), rootCoeff T i * (X ^ (r - i) : ℂ[X]).coeff k.1) *
          ((C (A 0 0) * X + C (A 0 1)) ^ k.1 * (C (A 1 0) * X + C (A 1 1)) ^ k.2 : ℂ[X]).coeff j) =
        c • (coeffs S).1 := funext fun j => by
      have h3 := congrArg (fun P : ℂ[X] => P.coeff j) h
      simp only [coeff_substituted, finsetSum_coeff, coeff_C_mul] at h3
      exact h3
    exact ⟨h2.trans_ne (smul_ne_zero hc (coeffs S).2), (mk_eq_mk_of_smul h2).symm⟩
  choose hne hB using fun a => key (B a) (D a) (hD a)
  obtain ⟨hne₀, hB₀⟩ := key B₀ D₀ hD₀
  simp only [hB, hB₀]
  refine (mk.continuous.tendsto _).comp (tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun j => ?_))
  dsimp only
  exact tendsto_finsetSum _ fun k _ => (tendsto_finsetSum _ fun i _ =>
    (tendsto_rootCoeff fun m _ _ => h m).mul_const _).mul_const _

end FormSpace

end GromovWitten
