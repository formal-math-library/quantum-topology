/-
The perverse sheaf of the framed Lagrangians in the explicit chart.
-/
import Canon.FurtherTheory.LagrangianFloer.FramedIntersection
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LargerManifold

/-!
# The perverse sheaf of the framed Lagrangians

The framed Lagrangians of a Heegaard splitting lie in an explicit chart of the twisted character
variety, so that their perverse sheaf is that of two Lagrangians in this chart.
-/

open Set Topology FarTopology.SkeinFloer FurtherTheory.SkeinFloer Manifold
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.LagrangianFloer.FramedLagrangians

universe u

/-- The preimage of a simply connected set in the range of an embedding. -/
theorem simplyConnectedSpace_preimage {M V : Type*} [TopologicalSpace M] [TopologicalSpace V]
    {m : M → V} (hm : IsEmbedding m) {F : Set V} (hF : F ⊆ range m) (h : SimplyConnectedSpace F) :
    SimplyConnectedSpace ↥(m ⁻¹' F) :=
  ((hm.homeomorphImage _).trans
    (Homeomorph.setCongr (image_preimage_eq_of_subset hF))).toHomotopyEquiv.simplyConnectedSpace

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
  {h : Manifold3.IsHeegaardSplitting g U₀ U₁} (L : FramedLagrangians h)

/-- The framed Lagrangians meet in the trivial representation. -/
theorem nonempty_intersection : Nonempty L.intersection := by
  refine ⟨⟨tupleArray 1, ?_, ?_⟩⟩ <;> rw [factoringTuples_eq_range] <;> exact ⟨1, rfl⟩

/-- **The perverse sheaf of framed Lagrangians** is that of the two Lagrangians of tuples in the
explicit chart. -/
theorem exists_isPerverseSheafOfPair_explicit_iff {A : LagrangianPair (g * 3)}
    {m : A.ambient → SurfaceTuple g}
    (hm : IsSmoothEmbedding 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) 𝓘(ℂ, SurfaceTuple g) ω m)
    (hm' : range m = twistedNeighbourhood g)
    (hf : ∀ (x : A.ambient) (v w : TangentSpace 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) x),
      A.form x ![v, w] = twistedSurfaceForm stabilise (m x)
        (mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) 𝓘(ℂ, SurfaceTuple g) m x v)
        (mfderiv 𝓘(ℂ, Coord (g * 3) × Coord (g * 3)) 𝓘(ℂ, SurfaceTuple g) m x w))
    (h₀ : A.fst.carrier = m ⁻¹' factoringTuples
      ((inclusionMap inter_subset_left _).comp L.generators.toMonoidHom))
    (h₁ : A.snd.carrier = m ⁻¹' factoringTuples
      ((inclusionMap inter_subset_right _).comp L.generators.toMonoidHom)) :
    ∃ (j : L.intersection → A.ambient) (hj : IsIntersection A j), (∀ x, m (j x) = x) ∧
      ∀ (k : Type) [CommRing k] (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))),
        IsPerverseSheafOfPair k L.isIntersection K ↔ IsPerverseSheafOfPair k hj K := by
  obtain ⟨w₀, w₁, hw₀, hw₁⟩ := exists_words h _ L.generators
  have hs₀ := simplyConnectedSpace_preimage hm.isEmbedding (hm' ▸ fun _ hx => hx.1)
    (simplyConnectedSpace_factoringTuples
      ((inclusionMap inter_subset_left _).comp L.generators.toMonoidHom) hw₀).1
  have hs₁ := simplyConnectedSpace_preimage hm.isEmbedding (hm' ▸ fun _ hx => hx.1)
    (simplyConnectedSpace_factoringTuples
      ((inclusionMap inter_subset_right _).comp L.generators.toMonoidHom) hw₁).1
  obtain ⟨j, ι, hj, hmj, hι, ho, hd, hf, hi₀, hi₁⟩ := L.exists_isOpenEmbedding hm hm' hf h₀ h₁
  rw [← h₀] at hs₀
  rw [← h₁] at hs₁
  have hj' : IsIntersection L.toLagrangianPair (ι ∘ j) := hι ▸ L.isIntersection
  refine ⟨j, hj, hmj, fun k _ K => ?_⟩
  rw [isPerverseSheafOfPair_iff_of_isOpenEmbedding ho hd hf hi₀ hi₁ hs₀ hs₁ k hj hj']
  simp only [hι]

end FurtherTheory.LagrangianFloer.FramedLagrangians

end
