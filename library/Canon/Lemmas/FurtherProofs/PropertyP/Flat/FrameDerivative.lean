import Canon.Manifold.FrameCalculus
import Mathlib.Analysis.Quaternion
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Trivialisations of a flat connection on an invariant set

## Main definitions

* `FurtherProofs.PropertyP.IsTrivialisation`: on the invariant set `O` the rotations `T` of the
  quaternions carry the covariant derivatives of `A` to the derivatives, and twisted functions to
  twisted functions.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]} {O V : Set M}

variable {G : Type*} [CommGroup G] [MulAction G M] {q : G → ℍ[ℝ]} {T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}

variable (I) in
/-- On the invariant set `O` the rotations `T` of the quaternions carry the covariant derivatives of
`A` to the derivatives, and twisted functions to twisted functions. -/
structure IsTrivialisation (e : ι → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ]) (A : ι → M → ℍ[ℝ])
    (O : Set M) (T : M → ℍ[ℝ] →L[ℝ] ℍ[ℝ]) : Prop where
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ T O
  exists_eq : ∀ x ∈ O, ∃ p : ℍ[ℝ], ‖p‖ = 1 ∧ ∀ v, T x v = p * v * p⁻¹
  smul_eq (g : G) : ∀ x ∈ O, ∀ v, T (g • x) (q g * v * (q g)⁻¹) = q g * T x v * (q g)⁻¹
  frameDeriv_eq (i : ι) : ∀ x ∈ O, ∀ v, frameDeriv e i (fun y => T y v) x = T x ⁅A i x, v⁆

end FurtherProofs.PropertyP
