/-
Smooth families of Szegő kernels.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HarmonicVariation
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Symmetry

/-!
# Families of Szegő kernels

## Main definition

* `FurtherTheory.Faithful.IsSzegoFamily`: a family of Szegő kernels that is smooth in the parameter
  and the two points together.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {q₀ : P} {z : ℂ}

section Parameter

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {u : P × ℂ → V}

/-- The derivative of a smooth family of functions in the parameter is a smooth function. -/
theorem contDiffAt_fderiv_param (hu : ContDiffAt ℝ ∞ u (q₀, z)) (v : P) :
    ContDiffAt ℝ ∞ (fun x => fderiv ℝ (fun q => u (q, x)) q₀ v) z := by
  have h : ContDiffAt ℝ ∞ (Function.uncurry fun (x : ℂ) (q : P) => u (q, x)) (z, q₀) :=
    ContDiffAt.comp (g := u) (f := fun p : ℂ × P => (p.2, p.1)) (z, q₀) hu
      (contDiffAt_snd.prodMk contDiffAt_fst)
  exact (h.fderiv contDiffAt_const (by simp)).clm_apply contDiffAt_const

/-- The derivatives `∂` and `∂̄` commute with those in a parameter. -/
theorem fderiv_dz_comm (hu : ContDiffAt ℝ ∞ u (q₀, z)) (v : P) :
    fderiv ℝ (fun q => dz (fun x => u (q, x)) z) q₀ v =
        dz (fun x => fderiv ℝ (fun q => u (q, x)) q₀ v) z ∧
      fderiv ℝ (fun q => dzbar (fun x => u (q, x)) z) q₀ v =
        dzbar (fun x => fderiv ℝ (fun q => u (q, x)) q₀ v) z := by
  obtain ⟨h1, e1⟩ := fderiv_fderiv_comm hu v 1
  obtain ⟨h2, e2⟩ := fderiv_fderiv_comm hu v I
  refine ⟨?_, ?_⟩
  · have h := ((h1.hasFDerivAt.sub (h2.hasFDerivAt.const_smul I)).const_smul (2⁻¹ : ℂ)).fderiv
    exact (congrArg (fun T : P →L[ℝ] V => T v) h).trans (by simp [dz, e1, e2])
  · have h := ((h1.hasFDerivAt.add (h2.hasFDerivAt.const_smul I)).const_smul (2⁻¹ : ℂ)).fderiv
    exact (congrArg (fun T : P →L[ℝ] V => T v) h).trans (by simp [dzbar, e1, e2])

end Parameter

/-- A family of Szegő kernels, for groups `ι q` of transformations and representations `F q`, near
the parameter `q₀`: it is smooth in the parameter and two inequivalent points together, and so is
what remains on the diagonal without the pole. -/
structure IsSzegoFamily (ι : P → Γ →* SL(2, ℝ))
    (F : P → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (S : P → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ) (q₀ : P) : Prop where
  isSzegoKernel : ∀ᶠ q in 𝓝 q₀, IsSzegoKernel (ι q) (F q) (S q)
  contDiffAt : ∀ z ∈ upperHalfPlaneSet, ∀ w ∈ upperHalfPlaneSet, (∀ γ, moebius (ι q₀ γ) w ≠ z) →
    ContDiffAt ℝ ∞ (fun p : P × ℂ × ℂ => S p.1 p.2.1 p.2.2) (q₀, z, w)
  pole : ∀ x ∈ upperHalfPlaneSet, ∃ B : P → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ,
    ContDiffAt ℝ ∞ (fun p : P × ℂ × ℂ => B p.1 p.2.1 p.2.2) (q₀, x, x) ∧
      ∀ᶠ p : P × ℂ × ℂ in 𝓝 (q₀, x, x), p.2.1 ≠ p.2.2 →
        S p.1 p.2.1 p.2.2 = (p.2.1 - p.2.2)⁻¹ • 1 + B p.1 p.2.1 p.2.2

end FurtherTheory.Faithful
