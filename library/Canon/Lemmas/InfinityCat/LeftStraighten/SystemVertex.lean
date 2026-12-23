/-
Left systems reach all vertices of the coherent nerve of left fibrations.
-/
import Canon.Lemmas.InfinityCat.LeftStraighten.PathValues
import Canon.Lemmas.InfinityCat.LeftStraighten.SystemSpanNerve

/-!
# Systems over a point

A left fibration over `S` is the only object of a system over `S ⊗ Δ[0]`: the family of its
fibres, with trivial transports.  So left systems reach every vertex of the ∞-category of left
fibrations, the lowest boundary problem of the second trivial fibration of straightening.

## Main definitions and results

* `InfinityCat.LeftStraighten.System.ofObjectZero`.
* `InfinityCat.LeftStraighten.exists_leftSystems_vertex`.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityFoundations
open CoherentNerve (Chains)

namespace InfinityCat.LeftStraighten

variable {S : SSet.{u}}

/-- The map of an object over `S` to `S ⊗ Δ[0]`. -/
def overZero (X : Over S) : X.left ⟶ S ⊗ Δ[0] :=
  lift X.hom (SSet.stdSimplex.isTerminalObj₀.from _)

/-- Over `Δ[0]` an object is the only object of a system on the family of its fibres. -/
def System.ofObjectZero (X : Over S) : System (Family.ofMap (overZero X)) fun _ : Fin 1 => X where
  map _ := fst _ _ ≫ (Family.ofMapIso (overZero X)).inv
  map_proj i := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_)
    exact Prod.ext rfl (out.stdSimplex_ext fun _ => Subsingleton.elim (α := Fin 1) _ _)
  existsUnique _ {d} t _ :=
    ⟨(Family.ofMapIso (overZero X)).hom.app d t,
      congrArg (fun φ : (Family.ofMap (overZero X)).total ⟶ (Family.ofMap (overZero X)).total =>
        φ.app d t) (Family.ofMapIso (overZero X)).hom_inv_id,
      fun _ h => congrArg ((Family.ofMapIso (overZero X)).hom.app d) h⟩
  split _ _ _ _ _ _ h := h

/-- The family of fibres of a left fibration over `Δ[0]` is left. -/
theorem isLeft_ofMap_overZero {X : Over S} (hX : SSet.leftFibrations X.hom) :
    (Family.ofMap (overZero X)).IsLeft := by
  have : IsIso (fst S (Δ[0] : SSet.{u})) :=
    ⟨lift (𝟙 S) (SSet.stdSimplex.isTerminalObj₀.from S), by
      refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
      exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, by simp⟩
  refine Family.isLeft_ofMap ((MorphismProperty.cancel_right_of_respectsIso
    SSet.leftHornInclusions.{u}.rlp _ (fst S (Δ[0] : SSet.{u}))).1 ?_)
  rwa [overZero, lift_fst]

/-- A chain of paths from the vertex of `[0]` to itself is constant. -/
theorem chains_eq_id (a : ULift.{u} (Fin 1)) {d : SimplexCategoryᵒᵖ} (s : (Chains a a).obj d) :
    s = Chains.id a d :=
  Chains.ext fun j => by
    rw [Chains.id_obj]
    refine Set.eq_singleton_iff_unique_mem.2 ⟨(s.obj j).left, fun k _ => ?_⟩
    exact congrArg ULift.up (Subsingleton.elim (α := Fin 1) k.down a.down)

/-- Every left fibration is the vertex of a left system. -/
theorem exists_leftSystems_vertex (z : (leftFibrationCategory S).obj (op ⦋0⦌)) :
    ∃ q, (leftSystemsToNerve S).app (op ⦋0⦌) q = z := by
  let z' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) (SSet.LFib S) := z
  let X : SSet.LFib S := z'.obj ⟨⟨0⟩⟩
  refine ⟨⟨⟨Family.ofMap (overZero X.obj), fun _ => X.obj, System.ofObjectZero X.obj⟩,
    isLeft_ofMap_overZero X.property, fun _ => X.property⟩, ?_⟩
  refine CoherentNerve.enrichedFunctor_ext_of_sigma fun i j d s => ?_
  obtain ⟨⟨i⟩⟩ := i
  obtain ⟨⟨j⟩⟩ := j
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  refine congrArg (fun v => (⟨X, X, v⟩ :
    Σ A B : SSet.LFib S, (SSet.overSHom A.obj B.obj).obj d)) ?_
  refine System.value_ext (X := fun _ : Fin 1 => X.obj) (a := ⟨0⟩) (b := ⟨0⟩)
    fun m f x => ?_
  refine Eq.trans ?_ (app_eq_pathValue z' s f x).symm
  change (System.ofObjectZero X.obj).along ((Chains _ _).map f s) x = _
  rw [chains_eq_id _ ((Chains _ _).map f s), System.along_id, pathValue_id]

end InfinityCat.LeftStraighten
