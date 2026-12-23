import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

/-!
# Framed links through a covering

Let `π : V → M` be a smooth map from a normed space to a manifold which is an immersion and whose
fibres are the cosets of an additive subgroup `Γ` of `V`, for instance the universal covering of
a thickened torus.  Explicit bands, isotopies of bands and coordinate balls in `M` can then be
written in the linear coordinates of `V`.  This file provides the transfer.

## Main definitions and results

* `Skein.IsLatticeCover I π Γ`: the hypotheses on `π`.
* `Skein.IsBandFamilyMod Γ b`: the maps `b i : ℝ × ℝ → V` satisfy the conditions of a family of
  bands modulo `Γ`.
-/

open scoped Manifold ContDiff

open Set

noncomputable section

namespace FurtherProofs.DInvariant.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `π : V → M` from a normed space to a manifold is smooth, has injective differential
at every point, takes values in the interior of `M`, and two points have the same image exactly
when they differ by an element of the additive subgroup `Γ`.  Coverings of a torus, or of a
thickened torus, by their universal covers are of this kind. -/
def IsLatticeCover (I : ModelWithCorners ℝ E H) (π : V → M) (Γ : AddSubgroup V) : Prop :=
  ContMDiff 𝓘(ℝ, V) I ∞ π ∧ (∀ x, Function.Injective (mfderiv 𝓘(ℝ, V) I π x)) ∧
    (∀ x, I.IsInteriorPoint (π x)) ∧ ∀ x y, π x = π y ↔ x - y ∈ Γ

end FurtherProofs.DInvariant.Skein
