/-
The states of a sphere with another triangulation.
-/
import Canon.Lemmas.DefectTQFT.Bord.RenamedCharts
import Canon.Lemmas.DefectTQFT.Bord.StarredEdges
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.CommonStates
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.CommonSubdivision
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.RenamedVertices
import Canon.Lemmas.FurtherNotions.RTDefect.Hubs.StarStep

/-!
# The states of a sphere with another triangulation

Two triangulations of a decorated sphere have a common subdivision. It has the states of each of
them: the edges of a triangulation can be cut, one after the other, like in the subdivision, and the
two spheres then have a common graph.

## Main results

* `FurtherNotions.RTDefect.isStateSpace_of_class_eq`: the space of states of a decorated sphere does not
  depend on the triangulation.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat DefectTQFT DefectTQFT.StratifiedComplex
  DefectTQFT.RTDefect FurtherTheory.RTDefect

noncomputable section

universe u v

namespace FurtherNotions.RTDefect

/-- A subdivision of a decorated sphere is one. -/
theorem isDefectSphere_of_isLinearChart {D : DefectTQFT.DefectData.{u} 3}
    {R S : StratifiedComplex D.Label 1} {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ S.Space}
    (H : IsLinearChart R S g h) (hS : IsDefectSphere D.adjacency (i := 0) S) :
    IsDefectSphere D.adjacency (i := 0) R :=
  let ⟨e, _⟩ := FurtherTheory.PointDefects.exists_iso_of_isLinearChart H
  DefectData.isDefectSphere_of_equivalent ⟨e.symm⟩ hS

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)} {I : Finset ι}
  [LeftRigidCategory (regionProduct E I).carrier] (hθ : IsRibbon (regionProduct E I).twist)
  {S : StratifiedComplex (HigherLabel P E) 1}
  (hS : IsDefectSphere (higherData P E).adjacency (i := 0) S)
  (hI : ∀ s (w : WallLabel P), S.label s = some ⟨2, w⟩ → w.source ∈ I ∧ w.target ∈ I)
  {X : Type v} [AddCommGroup X] [Module k X]
include hθ hS hI

/-- The states remain when edges are cut. -/
theorem isStateSpace_iff_of_isStarring {K : StratifiedComplex (HigherLabel P E) 1}
    (h : Relation.ReflTransGen IsStarring S K) :
    (IsDefectSphere (higherData P E).adjacency (i := 0) K ∧
      ∀ s (w : WallLabel P), K.label s = some ⟨2, w⟩ → w.source ∈ I ∧ w.target ∈ I) ∧
      (IsStateSpace K I X ↔ IsStateSpace S I X) := by
  induction h with
  | refl => exact ⟨⟨hS, hI⟩, .rfl⟩
  | tail _ h ih =>
    obtain ⟨⟨hK, hI⟩, ih⟩ := ih
    obtain ⟨a, b, w, hab, he, hw, rfl⟩ := h
    have H := isLinearChart_starEdge hab hw he
    exact ⟨⟨isDefectSphere_of_isLinearChart H hK, fun s w h => hI _ _ (H.label_imageSimplex h)⟩,
      (isStateSpace_starEdge_iff hab he hw hθ hK hI).trans ih⟩

/-- The states remain in a subdivision that keeps the vertices. -/
theorem isStateSpace_iff_of_isLinearChart {R : StratifiedComplex (HigherLabel P E) 1}
    {g : ℕ → ℕ → ℝ} {h : R.Space ≃ₜ S.Space} (H : IsLinearChart R S g h)
    (hg : ∀ v ∈ S.vertices, v ∈ R.vertices ∧ g v = Pi.single v 1) :
    IsStateSpace R I X ↔ IsStateSpace S I X := by
  obtain ⟨K, g', h', hSK, H', hg', hA⟩ := H.exists_isStarring hg
  obtain ⟨⟨hK, hI'⟩, h⟩ := isStateSpace_iff_of_isStarring (X := X) hθ hS hI hSK
  have hR := isDefectSphere_of_isLinearChart H hS
  rw [← h, isStateSpace_iff_of_haveCommonGraph (haveCommonGraph hA H H' hg hg' hS hR hK) hK hθ hR
    hI']

/-- The states of a sphere do not depend on its triangulation. -/
theorem isStateSpace_of_class_eq {S' : StratifiedComplex (HigherLabel P E) 1}
    (h : Class.mk S = Class.mk S') (hX : IsStateSpace S I X) : IsStateSpace S' I X := by
  obtain ⟨e⟩ := class_mk_eq_mk_iff.1 h
  obtain ⟨A, g, g', C, H, H'⟩ := e.exists_linearCharts
  obtain ⟨f, g₁, h₁, H₁, hg₁⟩ := H.exists_perm
  obtain ⟨h₂, H₂⟩ := H'.exists_map f
  obtain ⟨f', g₃, h₃, H₃, hg₃⟩ := H₂.exists_perm
  refine (isStateSpace_iff_of_isLinearChart hθ (DefectData.isDefectSphere_of_equivalent ⟨e⟩ hS)
    (fun s w hw => ?_) H₃ hg₃).1 (isStateSpace_map f' (isDefectSphere_of_isLinearChart H₁ hS)
      ((isStateSpace_iff_of_isLinearChart hθ hS hI H₁ hg₁).2 hX))
  obtain ⟨r, hr, -⟩ := H'.exists_imageSimplex_eq hw
  exact hI _ _ (H.label_imageSimplex hr)

end FurtherNotions.RTDefect

end
