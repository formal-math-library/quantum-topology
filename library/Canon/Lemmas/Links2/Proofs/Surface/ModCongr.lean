/-
The isomorphism of mapping class groups along a diffeomorphism, in the proofs and in the library.
-/
import Canon.Bridge.Proofs.Surface.MappingClass
import Canon.Published2.MappingClass.Congr

/-!
# Mapping class groups along a diffeomorphism

The proofs use `Surface.modCongr`, the isomorphism of mapping class groups that an
orientation-preserving diffeomorphism between manifolds without boundary and without marked points
gives.  It is `Published2.MappingClass.congr` for empty sets of marked points.
-/

open scoped Manifold ContDiff

namespace Published2.Links.ModCongr

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {S S' : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [BoundarylessManifold I S] [TopologicalSpace S'] [ChartedSpace H' S'] [IsManifold I' ∞ S']
  [BoundarylessManifold I' S'] {o : Manifold.Orientation I S} {o' : Manifold.Orientation I' S'}

/-- **The isomorphism of mapping class groups along a diffeomorphism.**  For manifolds without
boundary and without marked points the isomorphism `Surface.modCongr` of the proofs is the
isomorphism `Published2.MappingClass.congr` of the library: both send the class of `f` to the class
of `h ∘ f ∘ h⁻¹`. -/
theorem modCongr_eq_congr (h : S ≃ₘ⟮I, I'⟯ S') (ho : o.Preserves o' h) :
    Surface.modCongr h ho = MappingClass.congr h ho (Set.image_empty h) := by
  ext x
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective x
  rfl

end Published2.Links.ModCongr
