import Canon.Lemmas.InfinityCat.LeftFibrationHomotopies
import Canon.Lemmas.InfinityCat.UliftEquivalenceOver
import Canon.Lemmas.FurtherNotions.InfinityCat.TransformationClasses
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingFunctor
import Canon.Lemmas.FurtherNotions.PointCompact.SystemSquare

/-!
# Functors to spaces are the left fibrations that they classify

The functors from a small infinity-category `S` to spaces form an infinity-category equivalent to
the one of left fibrations over `S`, by an equivalence that takes a functor to the left fibrations
that it classifies.

See more: Lurie, *Higher topos theory*, Section 2.2 and Corollary 3.3.2.8.

## Main results

* `InfinityCat.vertexIso_objVertex`: left fibrations that are equivalent over the base are
  equivalent objects.
* `InfinityCat.exists_isEquivalence_leftFibrations`: functors are the left fibrations that they
  classify.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory
open SSet.Truncated (HomotopyCategory)
open CoherentNerve InfinityFoundations InfinityCat.LeftStraighten InfinityCat.LeftStraighten.Family
open FurtherNotions FurtherNotions.MappingSpectrum FoundationalLemmas.SigmaInfinity

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}}

/-- Left fibrations that are equivalent over the base are equivalent objects of the
infinity-category of left fibrations. -/
theorem vertexIso_objVertex {X Y : SSet.LFib S} {e : X.obj.left ⟶ Y.obj.left}
    (h : IsEquivalenceOver X.obj.hom Y.obj.hom e) :
    VertexIso (leftFibrationCategory S) (objVertex X) (objVertex Y) := by
  have : Quasicategory (SimplicialNerve (SSet.LFib S)) := SSet.LFib.quasicategory_nerve S
  have key : ∀ {Z : SSet.LFib S} {a b : Z ⟶ Z},
      AreNaturallyEquivalentOver Z.obj.hom a.hom.left b.hom.left →
        HomotopyCategory.homMk (nerveEdge b).toTruncated =
          HomotopyCategory.homMk (nerveEdge a).toTruncated := fun {Z a b} ⟨_, H, h₀, h₁, hH, _⟩ =>
    (homMk_nerveEdge_eq_iff a b).2
      (exists_sHomEdge_of_mapOverHomotopy H (hH.trans (congrArg _ (Over.w a.hom))) h₀ h₁)
  have hid : ∀ Z : SSet.LFib S, HomotopyCategory.homMk (nerveEdge (𝟙 Z)).toTruncated = 𝟙 _ :=
    fun Z => by
      rw [SSet.Edge.ext (nerveEdge_id Z)]
      exact HomotopyCategory.homMk_id _
  obtain ⟨he, g, hg, h, h'⟩ := h
  let f : X ⟶ Y := ⟨Over.homMk e he⟩
  let g : Y ⟶ X := ⟨Over.homMk g hg⟩
  exact ⟨⟨HomotopyCategory.homMk (nerveEdge f).toTruncated,
    HomotopyCategory.homMk (nerveEdge g).toTruncated,
    ((homMk_nerveEdge_comp f g).symm.trans (key (a := 𝟙 X) (b := f ≫ g) h)).trans (hid X),
    ((homMk_nerveEdge_comp g f).symm.trans (key (a := g ≫ f) (b := 𝟙 Y) h').symm).trans (hid Y)⟩⟩

/-- **Functors to spaces are left fibrations**: an equivalence of infinity-categories takes every
functor to the left fibrations that it classifies. -/
theorem exists_isEquivalence_leftFibrations (S : SSet.{u}) [Quasicategory S] :
    ∃ Θ : (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj kanComplexNerve.{u} ⟶
        leftFibrationCategory S,
      IsEquivalence Θ ∧ ∀ (F : SSet.uliftFunctor.{u + 1, u}.obj S ⟶ kanComplexNerve.{u})
        (X : SSet.LFib S), IsClassifiedBySpaces (SSet.uliftFunctor.{u + 1, u}.map X.obj.hom) F →
          VertexIso (leftFibrationCategory S) (Θ.app _ (MapEdge.mapVertex F)) (objVertex X) := by
  have : Quasicategory (SSet.uliftFunctor.{u + 1, u}.obj S) :=
    (SSet.Ulift.quasicategory_iff _).2 inferInstance
  obtain ⟨hU, Φ, E, hE, hΦ, hP, hv⟩ := exists_universe_equivalence.{u}
  obtain ⟨a, ha⟩ := exists_isEquivalenceOver_spaceFamily (hE := hE) hΦ hP hv
  obtain ⟨-, hK, Ψ, hΨ', hΨ⟩ := id hΦ
  have hS := trivialFibrations_leftSystemsToFunctors S
  refine ⟨(ihom _).map Ψ ≫ spanMap hS (leftSystemsToNerve S),
    (IsEquivalence.ihom_map ⟨hK, hU, Φ, hΨ.symm, hΨ'.symm⟩ _).comp
      (isEquivalence_spanMap hS (trivialFibrations_leftSystemsToNerve S)), fun F X hX => ?_⟩
  -- the left fibration `Z` of the functor
  let r := (trivialFibrationSection hS).app _ (MapEdge.mapVertex (F ≫ Ψ))
  let Z : SSet.LFib S := ⟨r.1.obj 0, r.2.2 0⟩
  have hr : (leftSystemsToFunctors S).app _ r = MapEdge.mapVertex (F ≫ Ψ) :=
    congrArg (fun φ : (ihom (SSet.uliftFunctor.{u + 1, u}.obj S)).obj leftUniverse.{u} ⟶ _ =>
      φ.app _ (MapEdge.mapVertex (F ≫ Ψ))) (trivialFibrationSection_comp hS)
  obtain ⟨g, hg⟩ := exists_isPullback_systemObject r _ hr
  have hZ : IsClassifiedBySpaces (SSet.uliftFunctor.{u + 1, u}.map Z.obj.hom) F := by
    refine isClassifiedBySpaces_of_areNaturallyEquivalent (isClassifiedBySpaces_comp
      ⟨leftFibrations_universalFamily, a, ha⟩ hg) ?_
    have h := hΨ.comp_left F
    rwa [Category.comp_id, ← Category.assoc] at h
  have hv : ((ihom _).map Ψ ≫ spanMap hS (leftSystemsToNerve S)).app _ (MapEdge.mapVertex F) =
      objVertex Z := by
    refine Eq.trans (congrArg (fun v => (leftSystemsToNerve S).app _
      ((trivialFibrationSection hS).app _ v)) ?_) (eq_vertexOf_obj ((leftSystemsToNerve S).app _ r))
    rw [MapEdge.mapVertex, MapEdge.mapVertex, TwoCells.funSimplex_eq_yonedaEquiv_curry,
      TwoCells.funSimplex_eq_yonedaEquiv_curry, ← Category.assoc,
      MonoidalClosed.curry_natural_right]
    exact (SSet.yonedaEquiv_comp _ _).symm
  obtain ⟨hZ, χ, hχ⟩ := hZ
  obtain ⟨hX, χ', hχ'⟩ := hX
  obtain ⟨χ', hχ', -⟩ := hχ'.exists_inverse (leftFibrations.isCoCartesianFibration hX)
  obtain ⟨e, -, he⟩ := exists_isEquivalenceOver_of_ulift
    (hχ.comp hχ' (leftFibrations.isCoCartesianFibration hZ))
  rw [hv]
  exact vertexIso_objVertex he

end InfinityCat
