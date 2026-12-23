/-
Contact of two branches of a smooth curve in terms of its derivatives.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Contact of two branches of a smooth curve

Two branches of a curve have contact of order `n` when suitable regular parameters make their
derivatives of orders `0, …, n` agree.  For `n = 1` and `n = 2` this is put in terms of the
derivatives in one given parameter.
-/

namespace Published3.PlaneCurve

open scoped Manifold ContDiff

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The differential of a map of normed spaces, as a map of manifolds, is its derivative. -/
theorem mvfderiv_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → F)
    (x : E) : mvfderiv 𝓘(ℝ, E) f x = fderiv ℝ f x := by
  rw [mvfderiv, mfderiv_eq_fderiv]; rfl

/-- The differential of a curve on the line vanishes exactly when its derivative does. -/
theorem mvfderiv_eq_zero_iff {γ : ℝ → F} {t : ℝ} :
    mvfderiv 𝓘(ℝ, ℝ) γ t = 0 ↔ deriv γ t = 0 := by
  rw [mvfderiv_eq_fderiv, ← fderiv_apply_one_eq_deriv]
  exact ⟨fun h => by rw [h]; rfl, fun h => ContinuousLinearMap.ext_ring h⟩

/-- The first two derivatives of a smooth curve in a new parameter. -/
theorem derivs_comp {γ : ℝ → F} {φ : ℝ → ℝ} (hγ : ContDiff ℝ ∞ γ) (hφ : ContDiffAt ℝ ∞ φ 0) :
    deriv (γ ∘ φ) 0 = deriv φ 0 • deriv γ (φ 0) ∧
    iteratedDeriv 2 (γ ∘ φ) 0 =
      deriv φ 0 ^ 2 • iteratedDeriv 2 γ (φ 0) + iteratedDeriv 2 φ 0 • deriv γ (φ 0) :=
  ⟨deriv.scomp 0 (hγ.contDiffAt.differentiableAt (by simp)) (hφ.differentiableAt (by simp)),
    iteratedDeriv_scomp_two (hγ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
      (hφ.of_le (WithTop.coe_le_coe.2 le_top))⟩

/-- There is a parameter with prescribed value and derivatives. -/
theorem exists_parameter (s c e : ℝ) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ φ 0 = s ∧ deriv φ 0 = c ∧ iteratedDeriv 2 φ 0 = e := by
  have h1 : ∀ u, HasDerivAt (fun u : ℝ => s + c * u + e / 2 * u ^ 2) (c + e * u) u := fun u => by
    refine ((((hasDerivAt_id' u).const_mul c).const_add s).fun_add
      ((hasDerivAt_pow 2 u).const_mul (e / 2))).congr_deriv ?_
    norm_num
    ring
  have h2 : HasDerivAt (fun u : ℝ => c + e * u) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul e).const_add c
  refine ⟨fun u => s + c * u + e / 2 * u ^ 2, by fun_prop, by simp, by simpa using (h1 0).deriv, ?_⟩
  rw [iteratedDeriv_succ, iteratedDeriv_one, funext fun u => (h1 u).deriv, h2.deriv]

/-- Two curves have regular parametrisations at given points that agree to first order exactly when
these are one point of the target and the velocities there are parallel and do not vanish. -/
theorem exists_contact_one_iff {γ δ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) (hδ : ContDiff ℝ ∞ δ) {s t : ℝ} :
    (∃ φ ψ : ℝ → ℝ, φ 0 = s ∧ ψ 0 = t ∧ ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ 0 ∧
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ψ 0 ∧ ContDiffAt ℝ ∞ (γ ∘ φ) 0 ∧ ContDiffAt ℝ ∞ (δ ∘ ψ) 0 ∧
      deriv (γ ∘ φ) 0 ≠ 0 ∧ deriv (δ ∘ ψ) 0 ≠ 0 ∧
      ∀ m ≤ 1, iteratedDeriv m (γ ∘ φ) 0 = iteratedDeriv m (δ ∘ ψ) 0) ↔
      γ s = δ t ∧ deriv γ s ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ deriv δ t = c • deriv γ s := by
  constructor
  · rintro ⟨φ, ψ, rfl, rfl, hφ, hψ, -, -, h1, h2, h⟩
    rw [contMDiffAt_iff_contDiffAt] at hφ hψ
    have h0 := h 0 (Nat.zero_le _)
    have h1' := h 1 le_rfl
    rw [iteratedDeriv_one, iteratedDeriv_one, (derivs_comp hγ hφ).1, (derivs_comp hδ hψ).1] at h1'
    rw [(derivs_comp hγ hφ).1] at h1
    rw [(derivs_comp hδ hψ).1] at h2
    have ha : deriv φ 0 ≠ 0 := fun h => h1 (by rw [h, zero_smul])
    have hb : deriv ψ 0 ≠ 0 := fun h => h2 (by rw [h, zero_smul])
    refine ⟨by simpa using h0, fun h => h1 (by rw [h, smul_zero]), (deriv ψ 0)⁻¹ * deriv φ 0,
      mul_ne_zero (inv_ne_zero hb) ha, ?_⟩
    rw [mul_smul, h1', inv_smul_smul₀ hb]
  · rintro ⟨h0, h1, c, hc, h2⟩
    obtain ⟨φ, hφ, rfl, rfl, -⟩ := exists_parameter s c 0
    obtain ⟨ψ, hψ, rfl, hψ1, -⟩ := exists_parameter t 1 0
    have e1 := (derivs_comp hγ hφ.contDiffAt).1
    have e2 := (derivs_comp hδ hψ.contDiffAt).1
    rw [hψ1, one_smul, h2] at e2
    refine ⟨φ, ψ, rfl, rfl, hφ.contDiffAt.contMDiffAt, hψ.contDiffAt.contMDiffAt,
      (hγ.comp hφ).contDiffAt, (hδ.comp hψ).contDiffAt, ?_, ?_, fun m hm => ?_⟩
    · rw [e1]; exact smul_ne_zero hc h1
    · rw [e2]; exact smul_ne_zero hc h1
    · interval_cases m
      · simpa using h0
      · rw [iteratedDeriv_one, iteratedDeriv_one, e1, e2]

/-- They have regular parametrisations that agree to second order exactly when, moreover, the second
derivatives agree up to the change of the parameter that makes the velocities agree. -/
theorem exists_contact_two_iff {γ δ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) (hδ : ContDiff ℝ ∞ δ) {s t : ℝ} :
    (∃ φ ψ : ℝ → ℝ, φ 0 = s ∧ ψ 0 = t ∧ ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ 0 ∧
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ψ 0 ∧ ContDiffAt ℝ ∞ (γ ∘ φ) 0 ∧ ContDiffAt ℝ ∞ (δ ∘ ψ) 0 ∧
      deriv (γ ∘ φ) 0 ≠ 0 ∧ deriv (δ ∘ ψ) 0 ≠ 0 ∧
      ∀ m ≤ 2, iteratedDeriv m (γ ∘ φ) 0 = iteratedDeriv m (δ ∘ ψ) 0) ↔
      γ s = δ t ∧ deriv γ s ≠ 0 ∧ ∃ c d : ℝ, c ≠ 0 ∧ deriv δ t = c • deriv γ s ∧
        iteratedDeriv 2 δ t = c ^ 2 • iteratedDeriv 2 γ s + d • deriv γ s := by
  constructor
  · rintro ⟨φ, ψ, rfl, rfl, hφ, hψ, -, -, h1, h2, h⟩
    rw [contMDiffAt_iff_contDiffAt] at hφ hψ
    have h0 := h 0 (Nat.zero_le _)
    have h1' := h 1 one_le_two
    have h2' := h 2 le_rfl
    rw [iteratedDeriv_one, iteratedDeriv_one, (derivs_comp hγ hφ).1, (derivs_comp hδ hψ).1] at h1'
    rw [(derivs_comp hγ hφ).2, (derivs_comp hδ hψ).2] at h2'
    rw [(derivs_comp hγ hφ).1] at h1
    rw [(derivs_comp hδ hψ).1] at h2
    have ha : deriv φ 0 ≠ 0 := fun h => h1 (by rw [h, zero_smul])
    have hb : deriv ψ 0 ≠ 0 := fun h => h2 (by rw [h, zero_smul])
    have hd : deriv δ (ψ 0) = ((deriv ψ 0)⁻¹ * deriv φ 0) • deriv γ (φ 0) := by
      rw [mul_smul, h1', inv_smul_smul₀ hb]
    refine ⟨by simpa using h0, fun h => h1 (by rw [h, smul_zero]), (deriv ψ 0)⁻¹ * deriv φ 0,
      (deriv ψ 0)⁻¹ ^ 2 * (iteratedDeriv 2 φ 0 - iteratedDeriv 2 ψ 0 * ((deriv ψ 0)⁻¹ * deriv φ 0)),
      mul_ne_zero (inv_ne_zero hb) ha, hd, ?_⟩
    rw [hd] at h2'
    have : iteratedDeriv 2 δ (ψ 0) =
        (deriv ψ 0)⁻¹ ^ 2 • (deriv ψ 0 ^ 2 • iteratedDeriv 2 δ (ψ 0)) := by
      rw [smul_smul, ← mul_pow, inv_mul_cancel₀ hb, one_pow, one_smul]
    rw [this, ← sub_eq_of_eq_add h2']
    module
  · rintro ⟨h0, h1, c, d, hc, h2, h3⟩
    obtain ⟨φ, hφ, rfl, rfl, rfl⟩ := exists_parameter s c d
    obtain ⟨ψ, hψ, rfl, hψ1, hψ2⟩ := exists_parameter t 1 0
    have e1 := derivs_comp hγ hφ.contDiffAt
    have e2 := derivs_comp hδ hψ.contDiffAt
    rw [hψ1, hψ2, one_smul, h2, one_pow, one_smul, zero_smul, add_zero, h3] at e2
    refine ⟨φ, ψ, rfl, rfl, hφ.contDiffAt.contMDiffAt, hψ.contDiffAt.contMDiffAt,
      (hγ.comp hφ).contDiffAt, (hδ.comp hψ).contDiffAt, ?_, ?_, fun m hm => ?_⟩
    · rw [e1.1]; exact smul_ne_zero hc h1
    · rw [e2.1]; exact smul_ne_zero hc h1
    · interval_cases m
      · simpa using h0
      · rw [iteratedDeriv_one, iteratedDeriv_one, e1.1, e2.1]
      · rw [e1.2, e2.2]

/-- Two points of a smooth curve have regular parametrisations that agree to first order exactly
when they are one point of the target and the velocities there are parallel and do not vanish. -/
theorem exists_agree_one_iff {γ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) {s t : ℝ} :
    (∃ φ ψ : ℝ → ℝ, φ 0 = s ∧ ψ 0 = t ∧ ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ 0 ∧
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ψ 0 ∧ ContDiffAt ℝ ∞ (γ ∘ φ) 0 ∧ ContDiffAt ℝ ∞ (γ ∘ ψ) 0 ∧
      deriv (γ ∘ φ) 0 ≠ 0 ∧ deriv (γ ∘ ψ) 0 ≠ 0 ∧
      ∀ m ≤ 1, iteratedDeriv m (γ ∘ φ) 0 = iteratedDeriv m (γ ∘ ψ) 0) ↔
      γ s = γ t ∧ deriv γ s ≠ 0 ∧ ∃ c : ℝ, c ≠ 0 ∧ deriv γ t = c • deriv γ s :=
  exists_contact_one_iff hγ hγ

/-- They have regular parametrisations that agree to second order exactly when, moreover, the second
derivatives agree up to the change of the parameter that makes the velocities agree. -/
theorem exists_agree_two_iff {γ : ℝ → F} (hγ : ContDiff ℝ ∞ γ) {s t : ℝ} :
    (∃ φ ψ : ℝ → ℝ, φ 0 = s ∧ ψ 0 = t ∧ ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ φ 0 ∧
      ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ ψ 0 ∧ ContDiffAt ℝ ∞ (γ ∘ φ) 0 ∧ ContDiffAt ℝ ∞ (γ ∘ ψ) 0 ∧
      deriv (γ ∘ φ) 0 ≠ 0 ∧ deriv (γ ∘ ψ) 0 ≠ 0 ∧
      ∀ m ≤ 2, iteratedDeriv m (γ ∘ φ) 0 = iteratedDeriv m (γ ∘ ψ) 0) ↔
      γ s = γ t ∧ deriv γ s ≠ 0 ∧ ∃ c d : ℝ, c ≠ 0 ∧ deriv γ t = c • deriv γ s ∧
        iteratedDeriv 2 γ t = c ^ 2 • iteratedDeriv 2 γ s + d • deriv γ s :=
  exists_contact_two_iff hγ hγ

end Published3.PlaneCurve
