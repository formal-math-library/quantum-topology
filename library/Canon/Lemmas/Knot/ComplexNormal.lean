/-
The smooth unit normal field of a level set of a complex function on Euclidean three-space.
-/
import Canon.Lemmas.Knot.RayLevelCharts
import Canon.Lemmas.Knot.SpanBoundaryOrientation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The unit normal of a level set of a complex function

Let `Φ` be a smooth complex function on `ℝ³` and `u` a complex number of modulus one.  The set
where `Φ` takes its values on the ray `ℝ_{≥0} u` lies in the zero set of the real function
`im (conj u * Φ)`, so where the differential of this function does not vanish its normalised
gradient is a field of unit normals of that set.

## Main results

* `Knot.exists_contDiff_normal_of_complex`: a smooth vector field on `ℝ³` that restricts to this
  field of unit normals on a compact part `G` of the set, is orthogonal to the curves of `G`, and
  is on the positive side of the curves that leave the zero set of `Φ`.
-/

open scoped ContDiff Topology ComplexConjugate
open Set

namespace Knot

/-- A smooth vector field without zeros on a closed set has a smooth normalisation on that set. -/
theorem exists_contDiff_normalize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : E → E} (hN : ContDiff ℝ ∞ N) {G : Set E} (hG : IsClosed G)
    (hN0 : ∀ p ∈ G, N p ≠ 0) :
    ∃ ν : E → E, ContDiff ℝ ∞ ν ∧ ∀ p ∈ G, ν p = ‖N p‖⁻¹ • N p := by
  obtain ⟨d, hdsupp, hds, hdr⟩ := hG.isOpen_compl.exists_contDiff_support_eq (n := ⊤)
  have hd0 : ∀ p ∈ G, d p = 0 := fun p hp => by
    by_contra h
    have : p ∈ Function.support d := h
    rw [hdsupp] at this
    exact this hp
  have hdnn : ∀ x, 0 ≤ d x := fun x => (hdr ⟨x, rfl⟩).1
  have hpos : ∀ x, 0 < ‖N x‖ ^ 2 + d x := fun x => by
    by_cases hx : x ∈ G
    · have : 0 < ‖N x‖ := norm_pos_iff.2 (hN0 x hx)
      have := hdnn x
      positivity
    · have h1 : x ∈ Function.support d := by
        rw [hdsupp]
        exact hx
      have h2 : 0 < d x := lt_of_le_of_ne (hdnn x) (Ne.symm h1)
      positivity
  refine ⟨fun x => (Real.sqrt (‖N x‖ ^ 2 + d x))⁻¹ • N x, ?_, fun p hp => ?_⟩
  · exact ((((hN.norm_sq ℝ).add hds).sqrt fun x => (hpos x).ne').inv
      fun x => (Real.sqrt_pos.2 (hpos x)).ne').smul hN
  · simp only
    rw [hd0 p hp, add_zero, Real.sqrt_sq (norm_nonneg _)]

/-- **The smooth unit normal of a level set of a complex function.**  Let `Φ` be a smooth complex
function on `ℝ³`, `u` a complex number of modulus one and `G` a compact set on which `Φ` takes
its values on the closed ray `ℝ_{≥0} u` and the function `im (conj u * Φ)`, which vanishes on
`G`, has non-zero differential.  Then there is a smooth vector field `ν` on `ℝ³`, of length one
on `G`, in the direction of which that function increases, orthogonal at every point of `G` to the velocity `w` of every curve that starts there and
stays in `G`; and if the curve starts at a zero of `Φ`, the differential of `Φ` carries the pair
`(w, ν)` to a pair of complex numbers that is not negatively oriented. -/
theorem exists_contDiff_normal_of_complex {Φ : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hΦ : ContDiff ℝ ∞ Φ) {u : ℂ} (hu : ‖u‖ = 1) {G : Set (EuclideanSpace ℝ (Fin 3))}
    (hG : IsCompact G) (hGu : ∀ x ∈ G, ∃ r : ℝ, 0 ≤ r ∧ Φ x = r • u)
    (hreg : ∀ p ∈ G, fderiv ℝ (fun x => (conj u * Φ x).im) p ≠ 0) :
    ∃ ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ ν ∧
      (∀ p ∈ G, ‖ν p‖ = 1) ∧
      (∀ p ∈ G, 0 < fderiv ℝ (fun x => (conj u * Φ x).im) p (ν p)) ∧
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (w : EuclideanSpace ℝ (Fin 3)),
        (∀ s, 0 ≤ s → γ s ∈ G) → HasDerivWithinAt γ w (Ici 0) 0 →
          inner ℝ (ν (γ 0)) w = 0 ∧ (Φ (γ 0) = 0 →
            0 ≤ (conj (fderiv ℝ Φ (γ 0) w) * fderiv ℝ Φ (γ 0) (ν (γ 0))).im) := by
  -- the real function whose zero set contains `G`, and its gradient
  have hfs : ContDiff ℝ ∞ fun x => (conj u * Φ x).im :=
    Complex.imCLM.contDiff.comp (contDiff_const.mul hΦ)
  have hNs : ContDiff ℝ ∞ fun x => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      (fderiv ℝ (fun x => (conj u * Φ x).im) x) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.contDiff.comp
      (hfs.fderiv_right (m := ∞) (by simp))
  have hNinner : ∀ x a : EuclideanSpace ℝ (Fin 3),
      inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
        (fderiv ℝ (fun x => (conj u * Φ x).im) x)) a = (conj u * fderiv ℝ Φ x a).im :=
    fun x a => by
      rw [InnerProductSpace.toDual_symm_apply,
        fderiv_im_const_mul (hΦ.differentiable (by simp) x)]
  have hN0 : ∀ p ∈ G, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
      (fderiv ℝ (fun x => (conj u * Φ x).im) p) ≠ 0 := fun p hp h =>
    hreg p hp (by simpa using h)
  obtain ⟨ν, hνs, hν⟩ := exists_contDiff_normalize hNs hG.isClosed hN0
  refine ⟨ν, hνs, fun p hp => ?_, fun p hp => ?_, fun γ w hγ hw => ?_⟩
  · rw [hν p hp, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hN0 p hp))]
  · rw [fderiv_im_const_mul (hΦ.differentiable (by simp) p), ← hNinner, hν p hp, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have := norm_pos_iff.2 (hN0 p hp)
    positivity
  · have hγ0 : γ 0 ∈ G := hγ 0 le_rfl
    -- the values of `conj u * Φ` along the curve are nonnegative reals
    have hval : ∀ s, 0 ≤ s → ∃ r : ℝ, 0 ≤ r ∧ conj u * Φ (γ s) = (r : ℂ) := fun s hs => by
      obtain ⟨r, hr, hΦr⟩ := hGu _ (hγ s hs)
      exact ⟨r, hr, (eq_smul_iff_conj_mul_eq hu).1 hΦr⟩
    -- the derivative of `conj u * Φ` along the curve
    have hd : HasDerivWithinAt (fun s => conj u * Φ (γ s))
        (conj u * fderiv ℝ Φ (γ 0) w) (Ici 0) 0 :=
      ((hΦ.differentiable (by simp) (γ 0)).hasFDerivAt.comp_hasDerivWithinAt 0 hw).const_mul _
    have hdim : HasDerivWithinAt (fun s => (conj u * Φ (γ s)).im)
        ((conj u * fderiv ℝ Φ (γ 0) w).im) (Ici 0) 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hd
    have hdre : HasDerivWithinAt (fun s => (conj u * Φ (γ s)).re)
        ((conj u * fderiv ℝ Φ (γ 0) w).re) (Ici 0) 0 :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hd
    -- the imaginary part vanishes along the curve
    have him : (conj u * fderiv ℝ Φ (γ 0) w).im = 0 := by
      have hz : HasDerivWithinAt (fun s => (conj u * Φ (γ s)).im) 0 (Ici 0) 0 := by
        refine (hasDerivWithinAt_const (0 : ℝ) (Ici (0 : ℝ)) (0 : ℝ)).congr (fun s hs => ?_) ?_
        · obtain ⟨r, -, hr⟩ := hval s hs
          rw [hr, Complex.ofReal_im]
        · obtain ⟨r, -, hr⟩ := hval 0 le_rfl
          rw [hr, Complex.ofReal_im]
      exact (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ hdim hz
    have hinner : inner ℝ (ν (γ 0)) w = 0 := by
      rw [hν _ hγ0, inner_smul_left, hNinner, him, mul_zero]
    refine ⟨hinner, fun hΦ0 => ?_⟩
    -- the real part is nonnegative along the curve and vanishes at the start
    have hre : 0 ≤ (conj u * fderiv ℝ Φ (γ 0) w).re := by
      refine nonneg_of_hasDerivWithinAt_Ici hdre (by rw [hΦ0, mul_zero, Complex.zero_re])
        (eventually_mem_nhdsWithin.mono fun s hs => ?_)
      obtain ⟨r, hr0, hr⟩ := hval s hs
      rw [hr, Complex.ofReal_re]
      exact hr0
    -- the derivative in the direction of the normal
    have hB : (conj u * fderiv ℝ Φ (γ 0) (ν (γ 0))).im =
        ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm
          (fderiv ℝ (fun x => (conj u * Φ x).im) (γ 0))‖ := by
      rw [← hNinner, hν _ hγ0, inner_smul_right, real_inner_self_eq_norm_sq, pow_two,
        ← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hN0 _ hγ0)), one_mul]
    have huu : u * conj u = 1 := by
      rw [Complex.mul_conj', hu]
      simp
    have hprod : conj (fderiv ℝ Φ (γ 0) w) * fderiv ℝ Φ (γ 0) (ν (γ 0)) =
        conj (conj u * fderiv ℝ Φ (γ 0) w) * (conj u * fderiv ℝ Φ (γ 0) (ν (γ 0))) := by
      rw [map_mul, Complex.conj_conj]
      linear_combination (-(conj (fderiv ℝ Φ (γ 0) w) * fderiv ℝ Φ (γ 0) (ν (γ 0)))) * huu
    rw [hprod, Complex.mul_im, Complex.conj_re, Complex.conj_im, him, hB, neg_zero, zero_mul,
      add_zero]
    exact mul_nonneg hre (norm_nonneg _)

end Knot
