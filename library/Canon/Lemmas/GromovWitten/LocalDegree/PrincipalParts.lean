/-
The coefficients of principal parts as coordinates of the vectors of polar parts.
-/
import Canon.Lemmas.GromovWitten.BranchMap.PolarVector
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Coefficients of principal parts

The polar parts `Q (u / z)` at the marks are linear in the coefficients of the powers of `1 / z`.
These coefficients are local coordinates for the numbers `u` and the polynomials `Q` where the
numbers are not zero.

## Main definitions

* `GromovWitten.principalParts`: the functions with given coefficients.
* `GromovWitten.polarCoordinates`: the coefficients for a vector of polar parts.

## Main results

* `GromovWitten.polarParts_eq_principalParts`.
* `GromovWitten.exists_hasStrictFDerivAt_polarCoordinates`,
  `GromovWitten.exists_inverse_polarCoordinates`.
-/

open Set Filter Topology Function Module Polynomial

noncomputable section

namespace GromovWitten

variable {n : ℕ} {μ : Fin n → ℕ} {S : Type*}

/-- The functions with the coefficients `p i` of the powers of `1 / z i`. -/
def principalParts (p : ∀ i, Fin (μ i) → ℂ) (z : Fin n → S → ℂ) (i : Fin n) (y : S) : ℂ :=
  ∑ j, p i j * (z i y ^ (j.1 + 1))⁻¹

/-- The coefficients for the polar parts described by a vector. -/
def polarCoordinates (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)) (i : Fin n) (j : Fin (μ i)) : ℂ :=
  (if h : j.1 < μ i - 1 then (x i).2 ⟨j, h⟩ else 1) * (x i).1 ^ (j.1 + 1)

/-- The polar parts are given by the coefficients. -/
theorem polarParts_eq_principalParts (hμ : ∀ i, 0 < μ i) (x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ))
    (z : Fin n → S → ℂ) : polarParts x z = principalParts (polarCoordinates x) z := by
  funext i y
  rw [polarParts, polarPart, eval_eq_sum_range, natDegree_polarPolynomial, Finset.sum_range_succ',
    coeff_polarPolynomial, if_neg (hμ i).ne, dif_neg (by omega), zero_mul, add_zero,
    Finset.sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj := j.2
  rw [coeff_polarPolynomial, polarCoordinates, div_pow, div_eq_mul_inv, ← mul_assoc]
  congr 2
  by_cases h : j.1 < μ i - 1
  · rw [if_neg (by omega), dif_pos (by omega), dif_pos h]
    rfl
  · rw [if_pos (by omega), dif_neg h]

/-- Principal parts as polar parts with polynomials. -/
theorem principalParts_eq_polarPart (p : ∀ i, Fin (μ i) → ℂ) (z : Fin n → S → ℂ) (i : Fin n) :
    principalParts p z i = polarPart (∑ j, C (p i j) * X ^ (j.1 + 1)) 1 (z i) := by
  funext y
  simp [principalParts, polarPart, eval_finsetSum]

/-- The degree of the polynomial. -/
theorem natDegree_sum_le {d : ℕ} (p : Fin d → ℂ) :
    (∑ j : Fin d, C (p j) * X ^ (j.1 + 1)).natDegree ≤ d :=
  natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_X_pow_le _ _).trans j.2

/-- The number at a mark, as a linear map. -/
private def number (i : Fin n) : (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) →L[ℂ] ℂ :=
  (ContinuousLinearMap.fst ℂ ℂ _).comp (ContinuousLinearMap.proj i)

/-- A coefficient at a mark, as a linear map. -/
private def coefficientAt (i : Fin n) (j : Fin (μ i - 1)) :
    (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) →L[ℂ] ℂ :=
  (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℂ ℂ (Fin (μ i - 1) → ℂ)).comp
    (ContinuousLinearMap.proj i))

/-- **The coefficients are local coordinates** where the numbers are not zero. -/
theorem exists_hasStrictFDerivAt_polarCoordinates (hμ : ∀ i, 0 < μ i)
    {x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)} (hx : ∀ i, (x i).1 ≠ 0) :
    ∃ M : (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) ≃L[ℂ] ∀ i, Fin (μ i) → ℂ,
      HasStrictFDerivAt polarCoordinates (M : _ →L[ℂ] ∀ i, Fin (μ i) → ℂ) x := by
  have hlt : ∀ i (j : Fin (μ i)) (h : j.1 < μ i - 1), (fun x => polarCoordinates (μ := μ) x i j) =
      fun x => coefficientAt i ⟨j, h⟩ x * number i x ^ (j.1 + 1) := fun i j h => funext fun x => by
    rw [polarCoordinates, dif_pos h]
    rfl
  have heq : ∀ i (j : Fin (μ i)) (_ : ¬j.1 < μ i - 1),
      (fun x => polarCoordinates (μ := μ) x i j) = fun x => number i x ^ (j.1 + 1) :=
    fun i j h => funext fun x => by
      rw [polarCoordinates, dif_neg h, one_mul]
      rfl
  have hc : ContDiff ℂ 1 (polarCoordinates (μ := μ)) := by
    refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    by_cases h : j.1 < μ i - 1
    · rw [hlt i j h]
      exact (coefficientAt i _).contDiff.mul ((number i).contDiff.pow _)
    · rw [heq i j h]
      exact (number i).contDiff.pow _
  have hd := hc.contDiffAt.hasStrictFDerivAt (x := x) one_ne_zero
  set D := fderiv ℂ (polarCoordinates (μ := μ)) x
  have hcoord : ∀ i (j : Fin (μ i)), ∃ L : (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) →L[ℂ] ℂ,
      HasFDerivAt (fun x => polarCoordinates (μ := μ) x i j) L x ∧ ∀ v, L v = D v i j :=
    fun i j => ⟨_, hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hd.hasFDerivAt i) j, fun v => rfl⟩
  have hinj : Injective D := (injective_iff_map_eq_zero _).2 fun v hv => by
    have h1 : ∀ i, (v i).1 = 0 := fun i => by
      have hi := hμ i
      obtain ⟨L, hL, hLv⟩ := hcoord i ⟨μ i - 1, by omega⟩
      rw [heq i _ (by simp)] at hL
      have h2 := DFunLike.congr_fun (hL.unique ((number i).hasFDerivAt.pow (μ i - 1 + 1))) v
      rw [hLv, hv] at h2
      have h3 : ((μ i - 1 : ℕ) : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero _
      have h4 : number i x ≠ 0 := hx i
      have h5 : number i v = 0 := by simpa [h3, h4] using h2.symm
      exact h5
    refine funext fun i => Prod.ext (h1 i) (funext fun j => ?_)
    obtain ⟨L, hL, hLv⟩ := hcoord i ⟨j, by omega⟩
    rw [hlt i _ j.2] at hL
    have h2 := DFunLike.congr_fun (hL.unique ((coefficientAt i j).hasFDerivAt.mul
      ((number i).hasFDerivAt.pow (j.1 + 1)))) v
    rw [hLv, hv] at h2
    have h3 : number i v = 0 := h1 i
    have h4 : number i x ≠ 0 := hx i
    have h5 : coefficientAt i j v = 0 := by simpa [h3, h4] using h2.symm
    exact h5
  have hdim : finrank ℂ (∀ i, ℂ × (Fin (μ i - 1) → ℂ)) = finrank ℂ (∀ i, Fin (μ i) → ℂ) := by
    rw [finrank_pi_fintype, finrank_pi_fintype]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hμ i
    rw [finrank_prod, finrank_self, finrank_fin_fun, finrank_fin_fun]
    omega
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq D.toLinearMap hinj hdim).toContinuousLinearEquiv, hd⟩

/-- The coefficients of principal parts are continuous. -/
theorem continuous_polarCoordinates : Continuous (polarCoordinates (μ := μ)) :=
  continuous_pi fun i => continuous_pi fun j => by
    unfold polarCoordinates
    split_ifs <;> fun_prop

/-- The coefficients of principal parts have a continuous inverse near a vector whose numbers are
not zero. -/
theorem exists_inverse_polarCoordinates (hμ : ∀ i, 0 < μ i) {x₀ : ∀ i, ℂ × (Fin (μ i - 1) → ℂ)}
    (hx : ∀ i, (x₀ i).1 ≠ 0) : ∃ ι : (∀ i, Fin (μ i) → ℂ) → ∀ i, ℂ × (Fin (μ i - 1) → ℂ),
      (∀ᶠ x in 𝓝 x₀, ι (polarCoordinates x) = x) ∧ ∀ᶠ p in 𝓝 (polarCoordinates x₀),
        ContinuousAt ι p ∧ polarCoordinates (ι p) = p ∧ ∀ i, (ι p i).1 ≠ 0 := by
  obtain ⟨M, hM⟩ := exists_hasStrictFDerivAt_polarCoordinates hμ hx
  set h := hM.toOpenPartialHomeomorph polarCoordinates
  have h1 : x₀ ∈ h.source := hM.mem_toOpenPartialHomeomorph_source
  have h2 : polarCoordinates x₀ ∈ h.target := hM.image_mem_toOpenPartialHomeomorph_target
  have h3 := (h.continuousAt_symm h2).tendsto
  rw [show h.symm (polarCoordinates x₀) = x₀ from h.left_inv h1] at h3
  refine ⟨h.symm, h.eventually_left_inverse h1, ?_⟩
  have h4 : ∀ᶠ x in 𝓝 x₀, ∀ i, (x i).1 ≠ 0 := eventually_all.2 fun i =>
    (by fun_prop : Continuous fun x : ∀ i, ℂ × (Fin (μ i - 1) → ℂ) =>
      (x i).1).continuousAt.eventually_ne (hx i)
  filter_upwards [h.open_target.mem_nhds h2, h3.eventually h4] with p h5 h6
  exact ⟨h.continuousAt_symm h5, h.right_inv h5, h6⟩

end GromovWitten
