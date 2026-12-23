import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesPoints
import Canon.Lemmas.InfinityCat.Transport.UliftPresentable
import Canon.Lemmas.FurtherNotions.PointCompact.BaseChangeParts
import Canon.Lemmas.FurtherNotions.PointCompact.ClassBijections
import Canon.Lemmas.FurtherNotions.PointCompact.SystemSquare
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.UliftFibration

/-!
# Colimits of spaces and total objects

The colimit of a diagram of spaces is the weak homotopy type of the total object of its left
fibration (Lurie, *Higher topos theory*, Corollary 3.3.4.6).  Here this is shown in a relative
form: if a colimit cocone on `T` restricts along `S ⟶ T` to a colimit cocone, the part over `S` of
the total object over `T` is all of it, up to weak equivalence.

## Main results

* `FurtherNotions.exists_constantSystem`: constant left fibrations are constant diagrams.
* `FurtherNotions.isWeakEquivalence_fst_of_isColimitCocone`: the weak equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory Limits
open InfinityCat InfinityFoundations CoherentNerve InfinityCat.LeftStraighten
  InfinityCat.LeftStraighten.Family FoundationalLemmas.SigmaInfinity

noncomputable section

namespace FurtherNotions

variable {S T : SSet.{u}}

/-- A functor on a point, as a vertex of its universe, restricts to a constant functor. -/
theorem exists_pre_eq_constFunctor (v : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj
      (Δ[0] : SSet.{u}))).obj leftUniverse.{u}) _⦋0⦌) :
    ∃ b : leftUniverse.{u} _⦋0⦌, ((MonoidalClosed.pre (SSet.uliftFunctor.{u + 1, u}.map
      (stdSimplex.isTerminalObj₀.from T))).app leftUniverse.{u}).app _ v =
        (constFunctor (SSet.uliftFunctor.{u + 1, u}.obj T) leftUniverse.{u}).app _ b := by
  obtain ⟨h, rfl⟩ := TwoCells.exists_funSimplex_eq v
  let P : SSet.{u + 1} := SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u}) ⊗ Δ[0]
  have hP : ∀ n, Subsingleton (P.obj n) := fun n =>
    have : Subsingleton ((SSet.uliftFunctor.{u + 1, u}.obj (Δ[0] : SSet.{u})).obj n) :=
      (stdSimplex.objEquiv.injective.comp ULift.down_injective).subsingleton
    have : Subsingleton ((Δ[0] : SSet.{u + 1}).obj n) := stdSimplex.objEquiv.injective.subsingleton
    inferInstanceAs (Subsingleton (_ × _))
  let p : P _⦋0⦌ := (⟨stdSimplex.obj₀Equiv.symm 0⟩, stdSimplex.obj₀Equiv.symm 0)
  refine ⟨h.app _ p, (TwoCells.pre_app_funSimplex _ h).trans
    (Eq.trans (b := MapEdge.mapVertex (SSet.const (h.app _ p))) (congrArg TwoCells.funSimplex ?_)
      (constFunctor_app _).symm)⟩
  rw [comp_const, ← const_comp p h]
  exact congrArg (· ≫ h) (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun _ =>
    @Subsingleton.elim _ (hP n) _ _)

/-- Every Kan complex is the fibre of a constant left fibration that is the object of a left
system with a constant functor. -/
theorem exists_constantSystem (T W : SSet.{u}) [SSet.KanComplex W] :
    ∃ (s : (leftSystems T) _⦋0⦌) (b : leftUniverse.{u} _⦋0⦌) (Y : SSet.LFib T)
      (w : Y.obj.left ⟶ W), IsConstantFibration Y w ∧
        (leftSystemsToNerve T).app _ s = objVertex Y ∧
        (leftSystemsToFunctors T).app _ s =
          (constFunctor (SSet.uliftFunctor.{u + 1, u}.obj T) leftUniverse.{u}).app _ b := by
  let π : T ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from T
  let W₀ : SSet.LFib (Δ[0] : SSet.{u}) := pointObject ⟨W, inferInstance⟩
  obtain ⟨s, hs⟩ := exists_leftSystems_vertex (objVertex W₀)
  obtain ⟨b, hb⟩ := exists_pre_eq_constFunctor (T := T) ((leftSystemsToFunctors _).app _ s)
  refine ⟨(leftSystemsBaseChange π).app _ s, b, (pullbackEnrichedFunctor π).obj W₀,
    pullbackOverMap π W₀.obj, isPullback_pullbackOver π W₀.obj, ?_, ?_⟩
  · refine Eq.trans ?_ (map_app_objVertex (pullbackEnrichedFunctor π) W₀)
    rw [← hs]
    exact congrArg (fun φ : leftSystems (Δ[0] : SSet.{u}) ⟶ leftFibrationCategory T => φ.app _ s)
      (leftSystemsBaseChange_toNerve π)
  · refine Eq.trans ?_ hb
    exact congrArg (fun φ : leftSystems (Δ[0] : SSet.{u}) ⟶ _ => φ.app _ s)
      (leftSystemsBaseChange_toFunctors π)

/-- **Restricting a colimit of spaces to a part of the shape with the same colimit** is a weak
equivalence of total objects. -/
theorem isWeakEquivalence_fst_of_isColimitCocone (i : S ⟶ T)
    {c : SSet.uliftFunctor.{u + 1, u}.obj T ⊗ Δ[1] ⟶ leftUniverse.{u}} {x : leftUniverse.{u} _⦋0⦌}
    (hc : InfinityCat.IsColimitCocone c x)
    (hc' : InfinityCat.IsColimitCocone (SSet.uliftFunctor.{u + 1, u}.map i ▷ Δ[1] ≫ c) x) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd spaceFamily.{u}.proj (ι₀ ≫ c))
      (SSet.uliftFunctor.{u + 1, u}.map i)) := by
  have : Quasicategory leftUniverse.{u} := exists_universe_equivalence.1
  obtain ⟨r, hr⟩ : ∃ r, (leftSystemsToFunctors T).app _ r = MapEdge.mapVertex (ι₀ ≫ c) :=
    ⟨(trivialFibrationSection (trivialFibrations_leftSystemsToFunctors T)).app _ _,
      congrArg (fun φ : (ihom (SSet.uliftFunctor.{u + 1, u}.obj T)).obj leftUniverse.{u} ⟶ _ =>
        φ.app _ (MapEdge.mapVertex (ι₀ ≫ c)))
        (trivialFibrationSection_comp (trivialFibrations_leftSystemsToFunctors T))⟩
  obtain ⟨g, hg⟩ := exists_isPullback_systemObject r _ hr
  let X : SSet.LFib T := ⟨r.1.obj 0, r.2.2 0⟩
  have hX : (leftSystemsToNerve T).app _ r = objVertex X := eq_vertexOf_obj _
  have key := isWeakEquivalence_pullbackOverMap_of_bijective i X fun W _ => by
    obtain ⟨s, b, Y, w, hw, hs, hb⟩ := exists_constantSystem T W
    refine ⟨Y, w, hw, ?_⟩
    rw [← hX, ← hs, ← isClassBijection_pre_iff, hr, hb]
    exact isClassBijection_pre_of_isColimitCocone _ hc hc' b
  refine (isWeakEquivalence_fst_iff_of_isPullback hg ((isPullback_pullbackOver i X.obj).map
    SSet.uliftFunctor.{u + 1, u})).2 ?_
  exact SatakeTheory.AnimatedEquivalence.isWeakEquivalence_uliftFunctor_map key

end FurtherNotions

end
