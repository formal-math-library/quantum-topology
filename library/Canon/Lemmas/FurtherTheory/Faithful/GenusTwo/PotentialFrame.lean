/-
Frames of the prequantum line bundle with a given connection form.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic

/-!
# Frames with a given connection form

A complex one-form `β` on the irreducible locus with the curvature of the prequantum line bundle is
locally the connection form of a frame: a section `s` without zeros with `∇ s = β s`.

## Main definitions

* `FurtherTheory.Faithful.IsPotentialFrame`: such a frame over an open set of the moduli space.
* `FurtherTheory.Faithful.IsFrameFamily`: smooth families of such frames.
-/

open FlatConnection QuantumRep.SUn
open scoped Manifold ContDiff

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- Over the open set `O` of the moduli space the function `s` on the circle bundle is a continuous
section of the line bundle without zeros, smooth over the irreducible locus, where its covariant
derivative is `β` times itself. -/
structure IsPotentialFrame (Q : QuantumModuli g n d) (O : Set (SpecialUnitaryModuli g n d))
    (β : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ)
    (s : Q.Total → ℂ) : Prop where
  continuousOn : ContinuousOn s (Q.proj ⁻¹' O)
  ne_zero : ∀ p, Q.proj p ∈ O → s p ≠ 0
  smul_mul : ∀ (c : Circle) p, Q.proj p ∈ O → s (c • p) * c = s p
  contMDiffAt : ∀ p : IrrTotal Q, Q.proj p.1 ∈ O →
    ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (fun q : IrrTotal Q => s q.1) p
  cov_eq : ∀ p : IrrTotal Q, Q.proj p.1 ∈ O → ∀ v,
    Q.cov 1 (fun q : IrrTotal Q => s q.1) p v = β (Q.projIrr p) (Q.dproj p v) * s p.1

/-- Frames over the open set `O` of the moduli space with the connection forms `β z`, for the
parameters `z` in `U`, that are smooth over the irreducible locus in the point and the parameter
together. -/
structure IsFrameFamily {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (Q : QuantumModuli g n d) (U : Set T) (O : Set (SpecialUnitaryModuli g n d))
    (β : T → irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) → ℂ)
    (s : T → Q.Total → ℂ) : Prop where
  isPotentialFrame : ∀ z ∈ U, IsPotentialFrame Q O (β z) (s z)
  contMDiffAt : ∀ z ∈ U, ∀ p : IrrTotal Q, Q.proj p.1 ∈ O →
    ContMDiffAt (𝓘(ℝ, T).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      (fun y : T × IrrTotal Q => s y.1 y.2.1) (z, p)

end FurtherTheory.Faithful
