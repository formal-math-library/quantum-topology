import Canon.Bridge.Proofs.JSJ.Convert
import Canon.Lemmas.Links2.Proofs.GeometricDecomposition.Family
import Canon.Manifold3.JSJDecomposition

/-!
# Minimal geometric decompositions and JSJ decompositions

`Canon.IsMinimalGeometricDecomposition` is a minimal family of incompressible tori whose pieces are
Seifert fibred or hyperbolic, of any volume. The official notion is `Manifold3.IsJSJDecomposition`.

## Main results

* `Published2.Links.GeometricDecomposition.isIncompressibleTorus_iff`: the tori are the same.
* `Published2.Links.GeometricDecomposition.isGeometricDecomposition_iff_isGeometricFamily`: the
  families are the same, volumes aside.
* `Published2.Links.GeometricDecomposition.isMinimalGeometricDecomposition_iff`: the minimal
  geometric decompositions of a compact orientable irreducible 3-manifold are its JSJ
  decompositions.
-/

open Set Topology
open scoped Manifold ContDiff

namespace Published2.Links.GeometricDecomposition

open Manifold3 Manifold3.GeometricDecompositionReduction

universe u

section Space

variable {M : Type u} [TopologicalSpace M]

/-- In a 3-manifold the incompressible tori of `Canon.IsIncompressibleTorus` are the embedded tori
that are two-sided and incompressible in the official sense. -/
theorem isIncompressibleTorus_iff (hM : TopManifold.IsTopologicalManifold 3 M) {S : Set M} :
    Canon.IsIncompressibleTorus S ↔
      Nonempty (S ≃ₜ Circle × Circle) ∧ IsTwoSided S ∧ IsIncompressible S := by
  refine ⟨fun h => ⟨h.nonempty_homeomorph, h.toManifold3 hM⟩, fun ⟨⟨e⟩, h2, h⟩ => ?_⟩
  have hc : IsConnected S := isConnected_iff_connectedSpace.2
    (e.symm.surjective.connectedSpace e.symm.continuous)
  refine ⟨⟨e⟩, fun x hx => not_not.1 fun hb => ?_, (h.isTwoSided_and_isPi1Injective h2 hc).1,
    (h.toOther h2 hc).isPi1Injective⟩
  obtain ⟨s, hs, -⟩ := (h.toOther h2 hc).properlyEmbedded.boundary_eq.superset ⟨hx, hb⟩
  exact (Canon.manifoldBoundary_eq_empty_of_homeomorph_torus e).subset hs

variable [T2Space M] [LocallyConnectedSpace M]

/-- In an orientable 3-manifold the geometric decompositions of `Canon.IsGeometricDecomposition`
are the geometric families of tori. -/
theorem isGeometricDecomposition_iff_isGeometricFamily (hor : Canon.IsOrientableManifold 3 M)
    (hor' : IsOrientableManifold M) {T : Set (Set M)} :
    Canon.IsGeometricDecomposition T ↔ IsGeometricFamily T := by
  have hM : TopManifold.IsTopologicalManifold 3 M := .ofOther hor.1
  have hpiece : T.Finite → (∀ S ∈ T, Nonempty (S ≃ₜ Circle × Circle)) → ∀ x ∉ ⋃₀ T,
      (Canon.IsSeifertFibred ↥(connectedComponentIn (⋃₀ T)ᶜ x) ∨ Canon.IsHyperbolicThreeManifold
        ↥(Canon.manifoldInterior 3 ↥(connectedComponentIn (⋃₀ T)ᶜ x)) ↔
          IsGeometricAt (⋃₀ T) x) := by
    intro hfin htori x hx
    have hopen := isOpen_of_mem_decompositionPieces hfin htori ⟨x, hx, rfl⟩
    have hor₁ := isOrientableManifold_coe_of_isOpen hor hopen ⟨x, mem_connectedComponentIn hx⟩
    refine or_congr ⟨fun ⟨_, F, hF⟩ => hF.nonempty_seifertFibration (hor'.of_isOpen hopen),
      fun ⟨F⟩ => F.isSeifertFibred hor₁⟩ ?_
    have hint := (TopManifold.IsTopologicalManifold.ofOther hor₁.1).compl_boundary_eq_other
    rw [TopManifold.boundary_subtype_of_isOpen hopen] at hint
    rw [Hyperbolic.isHyperbolicThreeManifold_iff, ← hint]
    exact Hyperbolic.nonempty_completeStructure_congr
      { toFun := fun z => ⟨z.1.1, z.1.2, z.2⟩
        invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
  constructor
  · intro h
    have htori := fun S hS => (isIncompressibleTorus_iff hM).1 (h.isIncompressibleTorus S hS)
    exact ⟨h.finite, h.pairwiseDisjoint, htori, fun x hx =>
      (hpiece h.finite (fun S hS => (htori S hS).1) x hx).1
        (h.isSeifertFibred_or_isHyperbolic _ ⟨x, hx, rfl⟩)⟩
  · rintro ⟨hfin, hd, htori, hgeo⟩
    refine ⟨hfin, hd, fun S hS => (isIncompressibleTorus_iff hM).2 (htori S hS), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (hpiece hfin (fun S hS => (htori S hS).1) x hx).2 (hgeo x hx)

end Space

section Compact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M]

/-- **Minimal geometric decompositions.** In a compact, orientable, irreducible 3-manifold, with or
without boundary, they are the JSJ decompositions. -/
theorem isMinimalGeometricDecomposition_iff (hM : Manifold.IsOrientableB (𝓡∂ 3) M)
    (hirr : IsIrreducible M) {T : Set (Set M)} :
    Canon.IsMinimalGeometricDecomposition T ↔ IsJSJDecomposition T := by
  have : IsManifold (𝓡∂ 3) 1 M := .of_le (n := ∞) (by simp)
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  have h : (Canon.IsGeometricDecomposition : Set (Set M) → Prop) = IsGeometricDecomposition :=
    funext fun T => propext <| (isGeometricDecomposition_iff_isGeometricFamily
      (Bridge.isOrientableManifold_of_isOrientableB_halfSpace hM)
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, hM⟩).trans
        (isGeometricFamily_iff hM hirr)
  rw [Canon.IsMinimalGeometricDecomposition, h, minimal_iff_forall_lt]
  rfl

end Compact

end Published2.Links.GeometricDecomposition
