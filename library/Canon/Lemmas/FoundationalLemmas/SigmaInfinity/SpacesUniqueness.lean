import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.HomotopyExtension
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.LeftAdjoint
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesPoints
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.UniverseTransformation
import Canon.Lemmas.InfinityCat.ColimitHigher
import Canon.Lemmas.InfinityCat.CompactObjects.Spans
import Canon.Lemmas.InfinityCat.LeftClasses.Basic

/-!
# Left adjoints out of spaces are determined by their value at the point

Every class from the point to its image under an endofunctor of spaces is the component of a
transformation from the identity.  So a functor out of spaces which preserves small colimits and
agrees at the point with a left adjoint is naturally equivalent to it (compare Lurie, *Higher
topos theory*, Theorem 5.1.5.6).

## Main results

* `FoundationalLemmas.SigmaInfinity.extendsTransformations_point`.
* `FoundationalLemmas.SigmaInfinity.areNaturallyEquivalent_of_vertexIso_point`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat InfinityCat.LeftStraighten Family

noncomputable section

attribute [local instance] InfinityCat.TwoCells.homCategoryQCat

namespace FoundationalLemmas.SigmaInfinity

/-- Edges with the simplices of edges with equal classes have equal classes. -/
theorem homMk_congr {X : SSet.{u}} {x y x' y' : X _⦋0⦌} {a b : Edge x y} {a' b' : Edge x' y'}
    (h : Truncated.HomotopyCategory.homMk a.toTruncated =
      Truncated.HomotopyCategory.homMk b.toTruncated)
    (ha : a.edge = a'.edge) (hb : b.edge = b'.edge) :
    Truncated.HomotopyCategory.homMk a'.toTruncated =
      Truncated.HomotopyCategory.homMk b'.toTruncated := by
  obtain rfl : x = x' := a.src_eq.symm.trans ((congrArg _ ha).trans a'.src_eq)
  obtain rfl : y = y' := a.tgt_eq.symm.trans ((congrArg _ ha).trans a'.tgt_eq)
  obtain rfl := Edge.ext ha
  obtain rfl := Edge.ext hb
  exact h

variable {E : Family (Δ[0] : SSet.{u})} {hE : E.IsLeft}

/-- In the universe the family with a single member extends to transformations. -/
theorem extendsTransformations_universe [hW : Quasicategory leftUniverse.{u}]
    (hP : IsPointFamily E) :
    ExtendsTransformations ⟨leftUniverse.{u}, hW⟩ (universeVertex E hE) := fun G m => by
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq m
  obtain ⟨t, ht, htE⟩ := exists_isStronglyInitial_of_isPointFamily (hE := hE) hP
  have hq : leftFibrations spaceFamily.{u}.proj := leftFibrations_universalFamily
  obtain ⟨t', ht', e', he'⟩ := LeftClass.exists_edge_from hq htE e
  obtain ⟨f, hf, hft⟩ := leftFibrations.exists_map_of_isStronglyInitial hq
    (spaceFamily.proj ≫ G.hom) ht t' (ht'.trans (congrArg (G.hom.app _) htE).symm)
  obtain ⟨T, T₀, T₁, hT⟩ := exists_transformation (g := G.hom) hf
  obtain ⟨l, hl, l₀, l₁⟩ := hT t
  refine ⟨T, T₀, T₁, ?_⟩
  have hend : ∀ j : Fin 2, spaceFamily.{u}.total.δ j.rev (SSet.yonedaEquiv l) =
      l.app _ (stdSimplex.obj₀Equiv.symm j) := fun j => by
    refine (δ_naturality_apply l j.rev _).symm.trans (congrArg (l.app _) ?_)
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ ?_))
    funext i
    fin_cases j <;> fin_cases i <;> rfl
  let el : Edge t t' := Edge.mk (SSet.yonedaEquiv l) ((hend 0).trans l₀)
    ((hend 1).trans (l₁.trans hft))
  have := hq.innerFibration
  have : Quasicategory spaceFamily.{u}.total := quasicategory_of_innerFibration spaceFamily.proj
  have key := congrArg
    (Truncated.mapHomotopyCategory ((truncation 2).map spaceFamily.{u}.proj)).map
      (homMk_eq_of_isHomInitial ht.isHomInitial el e')
  refine homMk_congr (a := el.map spaceFamily.proj) (b := e'.map spaceFamily.proj) key ?_ he'
  change spaceFamily.proj.app _ (SSet.yonedaEquiv l) = _
  rw [← SSet.yonedaEquiv_comp, hl, htE]
  rfl

/-- **Every class from the point to its image under an endofunctor of spaces is the component of
a transformation from the identity.** -/
theorem extendsTransformations_point :
    ExtendsTransformations
      ⟨infinityCategoryOfSpaces.{u}, SSet.quasicategory_infinityCategoryOfSpaces⟩
      kanComplexNerve.point.{u} := by
  let S : SSet.QCat.{u + 1} :=
    ⟨infinityCategoryOfSpaces.{u}, SSet.quasicategory_infinityCategoryOfSpaces⟩
  have : Quasicategory infinityCategoryOfSpaces.{u} := S.property
  obtain ⟨hW, Φ, E, hE, hΦ, hP, ⟨i⟩⟩ := exists_universe_equivalence.{u}
  obtain ⟨-, -, Ψ, hΦΨ, hΨΦ⟩ := id hΦ
  let W : SSet.QCat.{u + 1} := ⟨leftUniverse.{u}, hW⟩
  obtain ⟨j⟩ := vertexIso_app_of_areNaturallyEquivalent hΦΨ.symm (universeVertex E hE)
  refine (ExtendsTransformations.of_isEquivalence (X := W) (Y := S)
    (Φ := ObjectProperty.homMk Φ) (Ψ := ObjectProperty.homMk Ψ) hΦ hΨΦ.symm
    (q := Φ.app _ (universeVertex E hE)) ?_).of_iso i
  exact (extendsTransformations_universe (hE := hE) hP).of_iso j.symm

/-- **A functor out of spaces that preserves small colimits and agrees at the point with a left
adjoint is naturally equivalent to it.** -/
theorem areNaturallyEquivalent_of_vertexIso_point {D : SSet.{u + 1}} [Quasicategory D]
    {R : D ⟶ infinityCategoryOfSpaces.{u}} {L F : infinityCategoryOfSpaces.{u} ⟶ D}
    (hL : InfinityCat.IsLeftAdjoint L R) (hF : PreservesSmallColimits.{u} F)
    (h : VertexIso D (F.app _ kanComplexNerve.point.{u}) (L.app _ kanComplexNerve.point.{u})) :
    AreNaturallyEquivalent L F := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{u}
  let S : SSet.QCat.{u + 1} :=
    ⟨infinityCategoryOfSpaces.{u}, SSet.quasicategory_infinityCategoryOfSpaces⟩
  let D' : SSet.QCat.{u + 1} := ⟨D, inferInstance⟩
  have hL' : PreservesSmallColimits.{u} L := preservesSmallColimits_of_isLeftAdjoint hL
  let l : S ⟶ D' := ObjectProperty.homMk L
  let f : S ⟶ D' := ObjectProperty.homMk F
  obtain ⟨adj⟩ := InfinityCat.IsLeftAdjoint.nonempty_adjunction (C := S) (D := D')
    (F := l) (G := ObjectProperty.homMk R) hL
  obtain ⟨i⟩ := h
  obtain ⟨τ, τ₀, τ₁, hτ⟩ := extendsTransformations_point.exists_transformation_leftAdjoint adj f
    i.inv
  refine ⟨τ, τ₀, τ₁, (TwoCells.isInvertibleTransformation_iff_isIso (f := l) (g := f) τ τ₀ τ₁).2
    fun x => ?_⟩
  obtain ⟨hW, Φ, E, hE, hΦ, hP, ⟨j⟩⟩ := exists_universe_equivalence.{u}
  obtain ⟨-, -, Ψ, -, hΨΦ⟩ := id hΦ
  obtain ⟨K, c, hK, hc₀, hc⟩ := exists_isColimitCocone_universe (hE := hE) hP (Ψ.app _ x)
  have hΦc := (preservesSmallColimits_iff Φ).1 hΦ.preservesSmallColimits K hK c _ hc
  obtain ⟨k⟩ := vertexIso_app_of_areNaturallyEquivalent hΨΦ x
  refine isIso_component_of_iso (h₀ := τ₀) (h₁ := τ₁) k
    ((MapEdge.isInvertibleTransformation_iff_at τ τ₀ τ₁ _).1
      (IsColimitCocone.isInvertibleEdge_component τ hΦc.1 ?_ ?_ fun v =>
        (MapEdge.isInvertibleTransformation_iff_at τ τ₀ τ₁ _).2 ?_))
  · rw [τ₀]
    exact (preservesSmallColimits_iff L).1 hL' K hK _ _ hΦc
  · rw [τ₁]
    exact (preservesSmallColimits_iff F).1 hF K hK _ _ hΦc
  · have hv : (ι₀ ≫ c ≫ Φ).app _ v = Φ.app _ (universeVertex E hE) := by
      rw [← Category.assoc, hc₀, const_comp]
      exact InfinityCat.const_app_vertex _ _
    rw [hv]
    exact isIso_component_of_iso (h₀ := τ₀) (h₁ := τ₁) j.symm (hτ ▸ i.isIso_inv)

end FoundationalLemmas.SigmaInfinity
