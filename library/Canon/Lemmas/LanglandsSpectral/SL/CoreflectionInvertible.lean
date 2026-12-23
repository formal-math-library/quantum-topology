import Canon.Lemmas.InfinityCat.Straightening.AssociatedUnique
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraCartesianCriterion
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraCoreflection
import Canon.Lemmas.LanglandsSpectral.SL.CoreflectionConservative

/-!
# Restriction to the ground ring inverts restrictions

Restriction of algebras to the ground ring sends Cartesian edges, those that are
quasi-isomorphisms on underlying modules, to invertible edges.

## Main results

* `LanglandsSpectral.isInvertibleEdge_map_coreflection`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **Restriction to the ground ring sends Cartesian edges to invertible edges.** -/
theorem isInvertibleEdge_map_coreflection
    {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
    {H : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (h₀ : ι₀ ≫ H = U ≫ (groundAlgebras k).ι) (h₁ : ι₁ ≫ H = 𝟙 _)
    (hH : ∀ B, SSet.IsCartesianEdge (algebraFamilyProj k) (homotopyTrace H B))
    {B B' : (algebraFamily k : SSet.{u + 1}) _⦋0⦌} {e : Edge B B'}
    (he : SSet.IsCartesianEdge (algebraFamilyProj k) e.edge) :
    InfinityCat.IsInvertibleEdge (e.map U) := by
  have := quasicategory_algebraFamily k
  have := quasicategory_groundAlgebras k
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_dgAlgebra k
  let C : SSet.QCat.{u + 1} := ⟨(algebraFamily k : SSet.{u + 1}), inferInstance⟩
  let f : C ⟶ C := ObjectProperty.homMk (U ≫ (groundAlgebras k).ι)
  have hnat := HoCat.component_natural (f := f) (g := 𝟙 C) H h₀ h₁ e
  obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq
    (HoCat.component (f := f) (g := 𝟙 C) H h₀ h₁ B ≫
      HomotopyCategory.homMk (e.map (𝟙 C : C ⟶ C).hom).toTruncated)
  have hwc : SSet.IsCartesianEdge (algebraFamilyProj k) w.edge :=
    isCartesianEdge_of_homMk_comp hw.symm (hH B) he
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff _ _ w).2 (hnat.trans hw.symm)
  have hUe : SSet.IsCartesianEdge (algebraFamilyProj k)
      ((groundAlgebras k).ι.app _ (U.app _ e.edge)) := by
    have h := IsCartesianEdge.first_of_triangle inferInstance t.simplex
      (t.d₀.symm ▸ hH B') (t.d₁.symm ▸ hwc)
    rw [t.d₂] at h
    exact h
  have hdeg : (algebraFamilyProj k).app _ ((groundAlgebras k).ι.app _ (U.app _ e.edge)) =
      (DGAlgebra k).σ 0 (algebraVertex (groundSemifree k)) := by
    refine (congrArg (fun φ => φ.app _ (U.app _ e.edge)) (fibre_ι_comp _ _)).trans ?_
    exact const_app_one _ _
  have hinv := IsCartesianEdge.isInvertibleEdge_of_degenerate inferInstance
    (Edge.mk' ((groundAlgebras k).ι.app _ (U.app _ e.edge))) hUe hdeg
  exact InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' (U.app _ e.edge)) rfl
    (Straightening.isInvertibleEdge_fibre (isCoCartesianFibration_algebraFamilyProj k) _
      (isCoCartesianEdge_of_isInvertibleEdge inferInstance (Edge.mk' _)
        ((InfinityCat.isInvertibleEdge_iff_edge _).1 hinv)))

end LanglandsSpectral

end
