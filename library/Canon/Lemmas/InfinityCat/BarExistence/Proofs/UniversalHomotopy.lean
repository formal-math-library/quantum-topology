import Canon.Bridge.Proofs.InfinityCat.Presheaves.UniversalLimits
import Canon.Lemmas.InfinityCat.BarExistence.UniversalExtension
import Canon.Lemmas.FurtherNotions.YonedaRigid.Proofs.FreeAgreement

/-!
# Diagrams with universal morphisms out of their values

Let `F` be a simplicial functor between simplicial categories whose mapping objects are Kan
complexes, and let a diagram in the coherent nerve of the target have, at every vertex, a morphism
`ξ` to a value of `F` such that `φ ↦ ξ ≫ F φ` is a weak equivalence on mapping objects. Then these
morphisms are the components of a transformation from the diagram to `F` after another diagram.

## Main results

* `InfinityCat.exists_homotopy_of_universal`: the transformation.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory SSet CoherentNerve Opposite MonoidalCategory

namespace InfinityCat

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D]

/-- The arrow of the edge that a morphism gives by precomposition. -/
theorem arrowOfEdge_precomposedEdge {W m : C} (ξ : W ⟶ m) :
    Straightening.arrowOfEdge (precomposedEdge ξ) = Arrow.mk ξ :=
  (congrArg _ (FurtherNotions.YonedaRigid.precomposedEdge_eq ξ)).trans
    (congrArg Arrow.mk (underlying_ofOrderFunctor_map_edgePath _ _ _ _))

variable [∀ P Q : C, KanComplex (sHom P Q)] [∀ P Q : D, KanComplex (sHom P Q)]

/-- The edge of a universal morphism is a universal arrow. -/
theorem exists_isUniversalArrow_of_universal (F : EnrichedFunctor SSet.{v} C D) {W : D}
    {x : (SimplicialNerve D) _⦋0⦌} (hx : x = CoherentNerve.vertexOf W) {Z : C} (ξ : W ⟶ F.obj Z)
    (h : ∀ S, HigherCat.IsWeakEquivalence (F.map Z S ≫ sPrecomp ξ (F.obj S))) :
    ∃ η : Edge x ((mapOfEnriched F).app _ (CoherentNerve.vertexOf Z)),
      η.edge = precomposedEdge ξ ∧ IsUniversalArrow (mapOfEnriched F) η := by
  subst hx
  obtain ⟨η, hη⟩ := exists_edge_precomposedEdge ξ
  refine ⟨η.ofEq rfl (eq_vertexOf_obj ((mapOfEnriched F).app _ (CoherentNerve.vertexOf Z))).symm,
    hη, isUniversalArrow_mapOfEnriched F ξ _ hη fun S => ?_⟩
  rw [← Functor.map_comp, HigherCat.Bridge.isWeakEquivalence_iff,
    ← SSet.Ulift.isWeakEquivalence_iff_higherCat, SSet.Ulift.isWeakEquivalence_map_iff,
    SSet.Ulift.isWeakEquivalence_iff_higherCat]
  exact h S

/-- **Universal morphisms out of the values of a diagram** are the components of a
transformation. -/
theorem exists_homotopy_of_universal (F : EnrichedFunctor SSet.{v} C D) {L : SSet.{max u v}}
    (χ : L ⟶ SimplicialNerve D) (Z : L _⦋0⦌ → C)
    (ξ : ∀ v, EnrichedFunctor.obj (χ.app (op ⦋0⦌) v) ⟨⟨0⟩⟩ ⟶ F.obj (Z v))
    (h : ∀ v S, HigherCat.IsWeakEquivalence (F.map (Z v) S ≫ sPrecomp (ξ v) (F.obj S))) :
    ∃ (B : L ⟶ SimplicialNerve C) (T : L ⊗ Δ[1] ⟶ SimplicialNerve D) (h₀ : ι₀ ≫ T = χ)
      (h₁ : ι₁ ≫ T = B ≫ mapOfEnriched F), (∀ v, B.app _ v = CoherentNerve.vertexOf (Z v)) ∧
        ∀ v, (MapEdge.component T h₀ h₁ v).edge = precomposedEdge (ξ v) := by
  have hC : Quasicategory (SimplicialNerve C) := quasicategory_simplicialNerve
  have hD : Quasicategory (SimplicialNerve D) := quasicategory_simplicialNerve
  choose η hη hu using fun v =>
    exists_isUniversalArrow_of_universal F (eq_vertexOf_obj (χ.app (op ⦋0⦌) v)) (ξ v) (h v)
  obtain ⟨B, T, h₀, h₁, hB, hT⟩ := exists_homotopy_of_isUniversalArrow (mapOfEnriched F) χ η hu
  exact ⟨B, T, h₀, h₁, hB, fun v => (hT v).trans (hη v)⟩

end InfinityCat
