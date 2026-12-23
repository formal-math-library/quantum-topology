/-
The local coordinates of the curve of a torus knot.
-/
import Canon.Lemmas.Homfly.TorusKnot.Curve
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# The branches of the coordinate at the centre of the curve of a torus knot

The coordinate `ξ = X^(1/P)` of the curve of a torus knot exists, and its branches differ by the
`P`-th roots of unity.

## Main results

* `Homfly.TorusKnot.exists_isLocalCoordinate_iff`: all coordinates come from one.
-/

open Filter
open scoped Topology

namespace Homfly.TorusKnot

variable {P : ℕ}

/-- A function whose `P`-th power is `z ^ P` near `0` is the multiplication by a root of unity. -/
private theorem eventually_eq_mul {g : ℂ → ℂ} (hP : 0 < P) (hg : DifferentiableAt ℂ g 0)
    (h₀ : g 0 = 0) (h : ∀ᶠ z in 𝓝 0, g z ^ P = z ^ P) :
    deriv g 0 ^ P = 1 ∧ ∀ᶠ z in 𝓝 0, g z = deriv g 0 * z := by
  have hs : Tendsto (fun z => z⁻¹ * g z) (𝓝[≠] 0) (𝓝 (deriv g 0)) := by
    exact (hasDerivAt_iff_tendsto_slope.1 hg.hasDerivAt).congr fun z => by simp [slope, h₀]
  have hr : ∀ᶠ z in 𝓝[≠] 0, (z⁻¹ * g z) ^ P = 1 := by
    filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hz'
    rw [mul_pow, hz, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hz')]
  have hω : deriv g 0 ^ P = 1 :=
    tendsto_nhds_unique ((hs.pow P).congr' hr) tendsto_const_nhds
  refine ⟨hω, ?_⟩
  have hf : ({w : ℂ | w ^ P = 1} \ {deriv g 0}).Finite :=
    ((Polynomial.nthRoots P (1 : ℂ)).toFinset.finite_toSet.subset fun w hw => by
      simpa [Polynomial.mem_nthRoots hP] using hw).sdiff
  have he := hs.eventually (hf.isClosed.isOpen_compl.mem_nhds (by simp))
  rw [eventually_nhdsWithin_iff] at he hr
  filter_upwards [he, hr] with z hz hz'
  by_cases h : z = 0
  · simp [h, h₀]
  · have h' : z⁻¹ * g z = deriv g 0 := by
      by_contra hne
      exact hz h ⟨hz' h, hne⟩
    rw [← h', mul_comm, mul_inv_cancel_left₀ h]

/-- **The coordinates of the curve of a torus knot**: there is one, and the others come from it when
its argument is multiplied by a `P`-th root of unity. -/
theorem exists_isLocalCoordinate_iff (hP : 0 < P) (Q : ℤ) (l : ℂˣ) :
    ∃ S, IsLocalCoordinate P Q l S ∧ ∀ T, IsLocalCoordinate P Q l T ↔
      ∃ ω : ℂ, ω ^ P = 1 ∧ T =ᶠ[𝓝 0] fun z => S (ω * z) := by
  obtain ⟨S, hS⟩ := exists_isLocalCoordinate (l := l) (Q := Q) hP
  have h₀ (R : ℂ → ℂ) (h : ContinuousAt R 0) (h' : R 0 = 0) : Tendsto R (𝓝 0) (𝓝 0) := by
    simpa [ContinuousAt, h'] using h
  refine ⟨S, hS, fun T => ⟨fun hT => ?_, fun ⟨ω, hω, hT⟩ => ?_⟩⟩
  · have hs := hS.2.1.hasStrictDerivAt.hasStrictFDerivAt_equiv hS.2.2.2.1
    have hσ := hS.2.1.hasStrictDerivAt.to_localInverse hS.2.2.2.1
    set σ := hS.2.1.hasStrictDerivAt.localInverse S _ 0 hS.2.2.2.1
    have hσ₀ : σ 0 = 0 := by simpa [hS.2.2.1] using hs.localInverse_apply_image
    have hg : DifferentiableAt ℂ (σ ∘ T) 0 := by
      refine DifferentiableAt.comp 0 ?_ hT.2.1.differentiableAt
      rw [hT.2.2.1, ← hS.2.2.1]
      exact hσ.hasDerivAt.differentiableAt
    have hT₀ := h₀ T hT.2.1.continuousAt hT.2.2.1
    have hg₀ : (σ ∘ T) 0 = 0 := by simp [hT.2.2.1, hσ₀]
    have hST : ∀ᶠ z in 𝓝 0, S ((σ ∘ T) z) = T z :=
      hT₀.eventually (by simpa [hS.2.2.1] using hs.eventually_right_inverse)
    obtain ⟨hω, he⟩ := eventually_eq_mul hP hg hg₀ (by
      filter_upwards [(h₀ _ hg.continuousAt hg₀).eventually hS.2.2.2.2, hT.2.2.2.2, hST]
        with z h₁ h₂ h₃
      rw [← h₁, h₃, h₂])
    refine ⟨_, hω, ?_⟩
    filter_upwards [hST, he] with z h₁ h₂
    rw [← h₁, h₂]
  · have hω₀ : ω ≠ 0 := by
      rintro rfl
      simp [hP.ne'] at hω
    have hm : AnalyticAt ℂ (fun z => ω * z) 0 := analyticAt_const.mul analyticAt_id
    have hc : AnalyticAt ℂ (fun z => S (ω * z)) 0 := AnalyticAt.fun_comp (by simpa using hS.2.1) hm
    have hd : HasDerivAt (fun z => S (ω * z)) (deriv S 0 * ω) 0 := by
      have h := (hasDerivAt_id (0 : ℂ)).const_mul ω
      rw [mul_one] at h
      exact HasDerivAt.comp 0 (by simpa using hS.2.1.differentiableAt.hasDerivAt) h
    refine ⟨hP, hc.congr hT.symm, by simpa [hS.2.2.1] using hT.eq_of_nhds, ?_, ?_⟩
    · rw [hT.deriv_eq, hd.deriv]
      exact mul_ne_zero hS.2.2.2.1 hω₀
    · filter_upwards [hT, (h₀ _ hm.continuousAt (mul_zero ω)).eventually hS.2.2.2.2] with z h₁ h₂
      rw [h₁, h₂, mul_pow, hω, one_mul]

end Homfly.TorusKnot
