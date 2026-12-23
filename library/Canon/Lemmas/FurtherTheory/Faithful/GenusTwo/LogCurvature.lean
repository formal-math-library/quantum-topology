/-
Logarithmic derivatives have no curvature.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.HiggsFrame
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Holomorphic

/-!
# Logarithmic derivatives have no curvature

A one-form on the irreducible locus of the moduli space and its sum with the logarithmic derivative
of a smooth function have the same curvature.

## Main result

* `FurtherTheory.Faithful.HasBundleCurvature.of_log`
-/

open Filter FlatConnection QuantumRep.SUn Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.Faithful

/-- The logarithmic derivative of a function is differentiable, with symmetric derivative. -/
theorem exists_hasFDerivAt_inv_smul_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℂ} {x : E} (hφ : ContDiffAt ℝ ∞ φ x) (h0 : φ x ≠ 0) :
    ∃ L : E →L[ℝ] E →L[ℝ] ℂ, HasFDerivAt (fun y => (φ y)⁻¹ • fderiv ℝ φ y) L x ∧
      ∀ u v, L u v = L v u := by
  have h1 : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) x) x :=
    ((hφ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have h2 := (hasFDerivAt_inv' (𝕜 := ℝ) h0).comp x (hφ.differentiableAt (by simp)).hasFDerivAt
  refine ⟨_, h2.smul h1, fun u v => ?_⟩
  have h3 := (hφ.of_le (by norm_cast) : ContDiffAt ℝ 2 φ x).isSymmSndFDerivAt (by simp) u v
  simp [h3]
  ring

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d)

/-- **Logarithmic derivatives have no curvature**: with the one-form `β` its sum with the
logarithmic derivative of a function has the curvature of the prequantum line bundle. -/
theorem HasBundleCurvature.of_log
    {β β' : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ}
    {f : irreducibleModuli g n d → ℂ} {m : irreducibleModuli g n d}
    (hβ : HasBundleCurvature Q β m)
    (hd : ∀ (F : EuclideanSpace ℝ (Fin (moduliDim g n)) → IrreducibleRep g n d) x,
      (∀ᶠ y in 𝓝 x, IsSmoothFamilyAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) F y) →
      (F x).toModuli = m → DifferentiableAt ℝ (formAlong Q β F) x)
    (hf : letI := Q.charted; ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ f m) (h0 : f m ≠ 0)
    (h : letI := Q.charted; ∀ᶠ y in 𝓝 m, ∀ X,
      β' y X = β y X + (f y)⁻¹ * dComplex (𝓡 (moduliDim g n)) f y X) :
    HasBundleCurvature Q β' m := by
  let := Q.charted
  have := Q.isManifold
  intro F x hF hx u v
  have hM : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n)))
      (𝓡 (moduliDim g n)) ∞ (fun y => (F y).toModuli) y := hF.mono fun y hy =>
    IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff (two_pos.trans_le Q.two_le_genus) hy
  have hf1 : ∀ᶠ y in 𝓝 m, MDifferentiableAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) f y :=
    (((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 (hf.of_le (m := 1) (by simp))).mono
      fun y hy => hy.mdifferentiableAt (by simp))
  subst hx
  have hφ : ContDiffAt ℝ ∞ (fun y => f (F y).toModuli) x :=
    (hf.comp x hM.self_of_nhds).contDiffAt
  obtain ⟨L, hL, hLs⟩ := exists_hasFDerivAt_inv_smul_fderiv hφ h0
  have h1 : formAlong Q β' F =ᶠ[𝓝 x] formAlong Q β F +
      fun y => (f (F y).toModuli)⁻¹ • fderiv ℝ (fun y => f (F y).toModuli) y := by
    have hc := hM.self_of_nhds.continuousAt
    filter_upwards [hM, hc.eventually h, hc.eventually hf1] with y hy h1 h2
    have h3 := mfderiv_comp y h2 (hy.mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at h3
    ext w
    exact (h1 _).trans
      (congrArg (fun L => formAlong Q β F y w + (f (F y).toModuli)⁻¹ * L w) h3.symm)
  rw [h1.fderiv_eq, fderiv_add (hd F x hF rfl) hL.differentiableAt, hL.fderiv]
  simp only [_root_.add_apply]
  rw [← hβ F x hF rfl u v, hLs u v]
  ring

end FurtherTheory.Faithful
