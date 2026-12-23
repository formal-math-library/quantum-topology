/-
The homomorphisms of reduced skein algebras given by the summands of a surface.
-/
import Canon.Lemmas.Skein.MarkedSummandAlgebra
import Canon.Published2.MarkedSkein.Inclusion

/-!
# Reduced skein algebras of summands

A summand of a marked surface, with the marked points that lie on it, is included in the surface in
the official sense.  The homomorphism of reduced skein algebras from the proofs is the official one
that belongs to this inclusion.

## Main results

* `Published2.Links.MarkedSkein.isMarkedInclusion_of_isSummand`: a summand is included in the
  surface.
* `Published2.Links.MarkedSkein.mapSummand_eq`: the homomorphisms agree.
-/

open scoped Manifold ContDiff
open Set Skein

namespace Published2.Links.MarkedSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S₁ : Type*} [TopologicalSpace S₁] [ChartedSpace H S₁] [IsManifold I ∞ S₁]
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  {o₁ : Manifold.Orientation I S₁} {o : Manifold.Orientation I S} {j : S₁ → S} {r : S → S₁}

/-- A summand of a marked surface, with the marked points that lie on it, is included in the
surface. -/
theorem isMarkedInclusion_of_isSummand (h : IsSummand o₁ o j r) (B : Set S) :
    IsMarkedInclusion o₁ o (j ⁻¹' B) B j :=
  have h' := h.isMarkedEmbedding B
  ⟨h'.contMDiff, h'.injective, h'.preserves, h'.mapsTo, fun x _ hx => h'.boundary x hx,
    h'.component⟩

/-- The boundary of a summand lies on the boundary of the surface and has the same marked points
there. -/
theorem mem_boundary_of_isSummand (h : IsSummand o₁ o j r) (B : Set S) (b : S₁) (_ : b ∈ j ⁻¹' B)
    (x : S₁) (hx : x ∈ connectedComponentIn (I.boundary S₁) b) :
    j x ∈ I.boundary S ∧ (j x ∈ B → x ∈ j ⁻¹' B) :=
  ⟨h.boundary x (connectedComponentIn_subset _ _ hx), id⟩

/-- **The homomorphisms of reduced skein algebras agree**: for every summand of every marked
surface, the homomorphism of the proofs is the official one induced by its inclusion. -/
theorem mapSummand_eq [FiniteDimensional ℝ E] [T2Space S₁] [T2Space S] (h : IsSummand o₁ o j r)
    (B : Set S) (R : Type*) [CommRing R] (A : Rˣ) :
    ReducedSkeinAlgebra.mapSummand (B := B) R A h =
      MarkedSkein.reducedInclusionMap (isMarkedInclusion_of_isSummand h B)
        (mem_boundary_of_isSummand h B) R A := by
  refine AlgHom.toLinearMap_injective (ReducedSkeinAlgebra.linearMap_ext R A fun L => ?_)
  have h' := (MarkedSkein.exists_algHom_image (isMarkedInclusion_of_isSummand h B)
    (mem_boundary_of_isSummand h B) R A).choose_spec.1 L (L.extend h) rfl
  rw [AlgHom.toLinearMap_apply, ReducedSkeinAlgebra.mapSummand_proj,
    MarkedSkeinModule.mapSummand_mk]
  exact congrArg (ReducedSkeinAlgebra.proj o B R A) h'.symm

end Published2.Links.MarkedSkein
