import Canon.Lemmas.InfinityCat.LeftStraighten.SystemVertex
import Canon.Lemmas.InfinityCat.Straightening.PathValues

/-!
# CoCartesian systems over a point

The family of fibres of a coCartesian fibration over `S`, with trivial transports, is a
coCartesian system over `S ⊗ Δ[0]`.  So coCartesian systems reach every vertex of the ∞-category
of coCartesian fibrations, the lowest boundary problem of the second trivial fibration of
straightening.

## Main results

* `InfinityCat.Straightening.exists_coCartesianSystems_vertex`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityFoundations
open CoherentNerve (Chains)

namespace InfinityCat.Straightening

open LeftStraighten

variable {S : SSet.{u}}

/-- The system of a coCartesian fibration over `Δ[0]` is coCartesian. -/
theorem isCoCartesianSimplex_ofObjectZero {X : Over S} (hX : IsCoCartesianFibration X.hom) :
    IsCoCartesianSimplex ⦋0⦌
      ⟨Family.ofMap (overZero X), fun _ => X, System.ofObjectZero X⟩ := by
  have : IsIso (fst S (Δ[0] : SSet.{u})) :=
    ⟨lift (𝟙 S) (SSet.stdSimplex.isTerminalObj₀.from S), by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, by simp⟩
  have sq : IsPullback (Family.ofMapIso (overZero X)).hom (Family.ofMap (overZero X)).proj X.hom
      (fst S (Δ[0] : SSet.{u})) :=
    IsPullback.of_horiz_isIso ⟨by
      rw [← Family.ofMapIso_hom_comp, Category.assoc, overZero, lift_fst]⟩
  exact ⟨IsCoCartesianFibration.of_isPullback sq hX, fun _ => hX, fun _ z hz =>
    (isCoCartesianEdge_app_iff_of_isPullback hX sq
      ((Family.ofMapIso (overZero X)).inv.app (op ⦋1⦌) z.1)).1 hz⟩

/-- Every coCartesian fibration is the vertex of a coCartesian system. -/
theorem exists_coCartesianSystems_vertex (z : (coCartesianFibrationCategory S).obj (op ⦋0⦌)) :
    ∃ q, (coCartesianSystemsToNerve S).app (op ⦋0⦌) q = z := by
  let z' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
      (coCartesianSubcategory S).Obj := z
  let X : (coCartesianSubcategory S).Obj := z'.obj ⟨⟨0⟩⟩
  let Y : Over S := (overDiagram z).obj ⟨⟨0⟩⟩
  refine ⟨⟨⟨Family.ofMap (overZero Y), fun _ => Y, System.ofObjectZero Y⟩,
    isCoCartesianSimplex_ofObjectZero (isCoCartesianFibration_overDiagram z ⟨0⟩)⟩, ?_⟩
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j d s => ?_
  obtain ⟨⟨i⟩⟩ := i
  obtain ⟨⟨j⟩⟩ := j
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine congrArg (fun v => (⟨X, X, v⟩ : Σ A B : (coCartesianSubcategory S).Obj,
    (coCartesianMappingSpace A.1 B.1 : SSet.{u}).obj d)) (Subtype.ext ?_)
  refine System.value_ext (X := fun _ : Fin 1 => Y) (a := ⟨0⟩) (b := ⟨0⟩) fun m f x => ?_
  refine Eq.trans ?_ (app_eq_pathValue (overDiagram z) s f x).symm
  change (System.ofObjectZero Y).along ((Chains _ _).map f s) x = _
  rw [chains_eq_id _ ((Chains _ _).map f s), System.along_id, pathValue_id]

end InfinityCat.Straightening
