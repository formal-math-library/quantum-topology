/-
Lemmas of `Isotopy`, with lighter imports.
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Moving a filling by an ambient isotopy

The lemmas of `Lasagna.SphereSquare.Position.Isotopy` that the proofs of the Floer groups use.

## Main results

* `Lasagna.IsFixingIsotopy'`
* `Lasagna.IsFixingIsotopy'.refl`
* `Lasagna.IsFixingIsotopy'.trans`
-/

open scoped Manifold ContDiff Topology

open Set Metric Bundle

noncomputable section

namespace Lasagna

universe u v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type u} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W]
  {R : Type w} [CommRing R] {N : ℕ}

/-- A smooth family of diffeomorphisms of `W` which starts at the identity and fixes the
boundary. -/
structure IsFixingIsotopy' (ψ : ℝ → W ≃ₘ^∞⟮I, I⟯ W) : Prop where
  /-- The family is smooth in the time and the point together. -/
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun q : ℝ × W => ψ q.1 q.2
  /-- It starts at the identity. -/
  apply_zero : ∀ x, ψ 0 x = x
  /-- It fixes the boundary. -/
  apply_boundary : ∀ u, ∀ x ∈ I.boundary W, ψ u x = x

namespace IsFixingIsotopy'

variable {ψ ψ' : ℝ → W ≃ₘ^∞⟮I, I⟯ W}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ W] [T2Space W] in
/-- Two isotopies run one after the other. -/
theorem trans (h : IsFixingIsotopy' ψ) (h' : IsFixingIsotopy' ψ') :
    IsFixingIsotopy' fun u => (ψ u).trans (ψ' u) :=
  ⟨h'.contMDiff.comp (contMDiff_fst.prodMk h.contMDiff),
    fun x => by simp [h.apply_zero, h'.apply_zero],
    fun u x hx => by simp [h.apply_boundary u x hx, h'.apply_boundary u x hx]⟩

omit [FiniteDimensional ℝ E] [IsManifold I ∞ W] [T2Space W] in
/-- The constant isotopy. -/
theorem refl : IsFixingIsotopy' fun _ : ℝ => Diffeomorph.refl I W ∞ :=
  ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩

end IsFixingIsotopy'

end Lasagna

end
