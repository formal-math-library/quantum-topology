/-
The logarithm of the norm of a section of a power of the prequantum line bundle along families.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Atlas
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.Lemmas.Manifold.SubmersionChart

/-!
# The logarithm of the norm of a section

The differential of the logarithm of the norm of a section of a power of the prequantum line bundle
is the real part of its connection form.

## Main result

* `FurtherTheory.Faithful.hasFDerivAt_log_norm_section`
-/

open FlatConnection QuantumRep.SUn Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.Faithful

/-- The differential of the logarithm of the norm of a complex function. -/
theorem hasFDerivAt_log_norm {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {w : P → ℂ}
    {w' : P →L[ℝ] ℂ} {y : P} (hw : HasFDerivAt w w' y) (h0 : w y ≠ 0) :
    HasFDerivAt (fun q => Real.log ‖w q‖) (Complex.reCLM.comp ((w y)⁻¹ • w')) y := by
  have h1 := (Complex.hasStrictDerivAt_log (x := 1) (by simp)).hasDerivAt.comp_hasFDerivAt_of_eq y
    (hw.const_mul (w y)⁻¹) (inv_mul_cancel₀ h0).symm
  refine (((Complex.reCLM.hasFDerivAt.comp y h1).const_add
    (Real.log ‖w y‖)).congr_of_eventuallyEq ?_).congr_fderiv (by simp)
  filter_upwards [hw.continuousAt.eventually_ne h0] with q hq
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.log_re, norm_mul, norm_inv]
  rw [Real.log_mul (inv_ne_zero (norm_ne_zero_iff.2 h0)) (norm_ne_zero_iff.2 hq), Real.log_inv,
    add_neg_cancel_left]

/-- **The differential of the logarithm of the norm** of a section `s` of the `k`-th power of the
prequantum line bundle along a family of representations: the real part of `b` when the covariant
derivatives of `s` along the family are the multiples `b v * s`. -/
theorem hasFDerivAt_log_norm_section {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
    {s : IrrTotal Q → ℂ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → IrreducibleRep g n d} {y : P} (hF : IsSmoothFamilyAt 𝓘(ℝ, P) F y) {b : P →L[ℝ] ℂ}
    (hs : letI := Q.charted; ∀ p, Q.projIrr p = (F y).toModuli →
      MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p ∧ s p ≠ 0 ∧
        ∀ u v, Q.dproj p u = mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun x => (F x).toModuli) y v →
          Q.cov k s p u = b v * s p)
    {ψ : P → ℝ} (hψ : ∀ᶠ q in 𝓝 y, ∀ p, Q.projIrr p = (F q).toModuli → ψ q = Real.log ‖s p‖) :
    HasFDerivAt ψ (Complex.reCLM.comp b) y := by
  let := Q.charted
  have := Q.isManifold
  obtain ⟨p, hp⟩ : ∃ p, Q.projIrr p = (F y).toModuli := by
    obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective (F y).toModuli.1
    exact ⟨⟨p, hp ▸ (F y).toModuli.2⟩, Subtype.ext hp⟩
  obtain ⟨hsd, h0, hcov⟩ := hs p hp
  obtain ⟨σ, hσp, hσ, hπσ⟩ := Manifold.exists_contMDiffAt_section_of_surjective_mfderiv
    (f := Q.projIrr) Q.contMDiff_proj (Q.surjective_mfderiv_proj p)
  rw [hp] at hσp hσ hπσ
  subst hσp
  have hFd := IsModuliAtlas.contMDiffAt_toModuli Q.smooth_iff (two_pos.trans_le Q.two_le_genus) hF
  have hσm := (hσ.self_of_nhds.mdifferentiableAt (by simp)).hasMFDerivAt
  -- the section of the circle bundle splits the differential of the projection
  have h1 := hasMFDerivAt_unique ((((Q.contMDiff_proj.mdifferentiableAt (by simp)).hasMFDerivAt
    (x := σ (F y).toModuli)).comp (F y).toModuli hσm).congr_of_eventuallyEq
      (f₁ := id) (hπσ.mono fun m hm => hm.symm)) (hasMFDerivAt_id (F y).toModuli)
  have hw := (hsd.hasMFDerivAt.comp y
    (hσm.comp y (hFd.mdifferentiableAt (by simp)).hasMFDerivAt)).hasFDerivAt
  refine ((hasFDerivAt_log_norm hw h0).congr_of_eventuallyEq ?_).congr_fderiv ?_
  · filter_upwards [hψ, hFd.continuousAt.eventually hπσ] with q hq hq' using hq _ hq'
  · ext v
    set m := (F y).toModuli with hm
    let X : EuclideanSpace ℝ (Fin (moduliDim g n)) :=
      mfderiv 𝓘(ℝ, P) (𝓡 (moduliDim g n)) (fun x => (F x).toModuli) y v
    let u : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) :=
      mfderiv (𝓡 (moduliDim g n)) (𝓡 (moduliDim g n + 1)) σ m X
    have h2 := hcov u v (DFunLike.congr_fun h1 X)
    rw [QuantumModuli.cov, covDeriv] at h2
    change ((s (σ m))⁻¹ * (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s (σ m) u) : ℂ)).re =
      (b v).re
    rw [eq_sub_of_add_eq h2, mul_sub, mul_comm _ (s (σ m)), inv_mul_cancel_left₀ h0,
      mul_comm _ (s (σ m)), inv_mul_cancel_left₀ h0, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.I_re, mul_zero, sub_zero]

end FurtherTheory.Faithful
