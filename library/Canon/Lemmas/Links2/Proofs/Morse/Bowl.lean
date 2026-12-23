/-
The bowl of a cancelling pair is the unstable manifold of the zero of index two.
-/
import Canon.Lemmas.Links2.Morse.Trajectory
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Bowl
import Canon.Published2.Morse.StableManifold
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# The bowl of a cancelling pair

The proofs call the set of the points whose orbits come from the zero of index two of the model
field of a cancelling pair its bowl.  It is the official unstable manifold of this zero.

## Main results

* `Published2.Links.Morse.bowl_eq_unstableManifold`
-/

open Set Filter Published2.Morse
open scoped Manifold Topology

namespace Published2.Links.Morse

/-- If `φ` is a complete flow of the field `X`, a point lies in the unstable manifold of `p` exactly
if its orbit comes from `p`. -/
private theorem mem_unstableManifold_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M]
    [T2Space M] {X : ∀ x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent 1 fun x => (⟨x, X x⟩ : TangentBundle I M)) {φ : ℝ → M → M}
    (h0 : ∀ x, φ 0 x = x) (hφ : ∀ x, IsMIntegralCurve (fun t => φ t x) X) {p x : M} :
    x ∈ unstableManifold X p ↔ Tendsto (fun t => φ t x) atBot (𝓝 p) := by
  refine ⟨?_, fun h => ⟨fun t => φ t x, h0 x, (hφ x).isMIntegralCurveOn _, h⟩⟩
  rintro ⟨γ, hγ0, hγ, hlim⟩
  -- both trajectories are compared backwards in time
  have h₁ := hγ.comp_mul (-1)
  have h₂ := (hφ x).comp_mul (-1)
  rw [neg_smul, one_smul] at h₁ h₂
  have h := eqOn_Ici_of_isMIntegralCurveOn hX.neg_section
    (h₁.mono fun t ht => by simpa using ht) (h₂.isMIntegralCurveOn _) (by simpa [h0] using hγ0)
  refine hlim.congr' ((eventually_le_atBot 0).mono fun t ht => ?_)
  simpa using h (x := -t) (by simpa using ht)

/-- The bowl of a cancelling pair in the sense of the proofs is the official unstable manifold of
the zero `(-1, 0, 0)` of the model field, for all radii. -/
theorem bowl_eq_unstableManifold (R : ℝ) :
    Canon.DottedBirth.bowl R = unstableManifold (I := 𝓘(ℝ, ℝ × ℝ × ℂ))
      (Canon.DottedBirth.field R) (-1, 0, 0) :=
  ext fun _ => (mem_unstableManifold_iff (I := 𝓘(ℝ, ℝ × ℝ × ℂ)) (φ := Canon.DottedBirth.flow R)
    (contMDiff_vectorSpace_iff_contDiff.2 ((Canon.DottedBirth.contDiff_field R).of_le (by simp)))
    (Canon.DottedBirth.flow_zero R)
    fun x t => (Canon.DottedBirth.hasDerivAt_flow R x t).hasFDerivAt.hasMFDerivAt).symm

end Published2.Links.Morse
