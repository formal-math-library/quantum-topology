import Canon.Lemmas.Checks.InfinityCat.StronglyInitialSlice
import Canon.Lemmas.InfinityCat.Proofs.JoinSliceLimit
import Canon.Published3.InfinityCategory.SliceOver

/-!
# Strongly final vertices and the slice over a vertex

A vertex `x` of a simplicial set `C` is strongly final exactly when the projection `C_{/x} ⟶ C`
from the slice over `x` is a trivial fibration (Lurie, *Higher topos theory*, Definition 1.2.12.3).
The statement on strongly initial vertices and slices under a vertex is known, and the two are
opposite to each other.

## Main results

* `InfinityCat.trivialFibrations_opFunctor_map_iff`: opposites of trivial fibrations.
* `InfinityCat.sliceOverOpIso_comp_apexMap`: the projections of a slice and of its opposite.
* `InfinityCat.trivialFibrations_forget_iff`: the equivalence.
-/

universe u

open CategoryTheory MonoidalCategory SSet Simplicial Opposite
open AugmentedSimplexCategory (equivAugmentedSimplicialObject)

namespace InfinityCat

variable {K L C X Y : SSet.{u}}

/-- The opposite of a map is a trivial fibration exactly when the map is one. -/
theorem trivialFibrations_opFunctor_map_iff (f : X ⟶ Y) :
    trivialFibrations (opFunctor.map f) ↔ trivialFibrations f := by
  refine ⟨fun h A B i hi ↦ ?_, fun h A B i hi ↦ ?_⟩ <;>
    have : Mono i := hi <;>
    have : Mono (opFunctor.map i) := opEquivalence.{u}.functor.map_mono i
  · have : HasLiftingProperty (opFunctor.map (opFunctor.map i)) f :=
      (opEquivalence.toAdjunction.hasLiftingProperty_iff (opFunctor.map i) f).2
        (h _ (MorphismProperty.monomorphisms.infer_property _))
    exact HasLiftingProperty.of_arrow_iso_left
      (Arrow.isoMk (opFunctorCompOpFunctorIso.app A) (opFunctorCompOpFunctorIso.app B)
        (opFunctorCompOpFunctorIso.hom.naturality i).symm) f
  · exact (opEquivalence.toAdjunction.hasLiftingProperty_iff i f).1
      (h _ (MorphismProperty.monomorphisms.infer_property _))

/-- The map of the slices under a diagram given by restricting the diagram along `i`. -/
noncomputable def sliceUnderRestrict (i : K ⟶ L) (p : L ⟶ C) :
    sliceUnder p ⟶ sliceUnder (i ≫ p) where
  app n := ↾fun η ↦ ⟨equivAugmentedSimplicialObject.inverse.map
    ((SimplicialObject.trivAugmentation _).map i) ≫ η.1, fun b σ ↦ by
      rw [Functor.map_comp, Functor.map_comp]
      exact η.2 b _⟩

/-- Restricting the diagram does not change the apex. -/
theorem sliceUnderRestrict_comp_apexMap (i : K ⟶ L) (p : L ⟶ C) :
    sliceUnderRestrict i p ≫ sliceUnder.apexMap (i ≫ p) = sliceUnder.apexMap p := by
  ext n η
  refine congrArg (η.1.app (op WithInitial.star)) ?_
  exact Limits.Types.terminalIso.toEquiv.injective (Subsingleton.elim _ _)

/-- Isomorphic diagrams have isomorphic slices. -/
theorem isIso_sliceUnderRestrict (i : K ⟶ L) [IsIso i] (p : L ⟶ C) :
    IsIso (sliceUnderRestrict i p) := by
  have : ∀ n, IsIso ((sliceUnderRestrict i p).app n) := fun n ↦ by
    rw [isIso_iff_bijective]
    refine ⟨fun η θ h ↦ Subtype.ext ((cancel_epi _).1 (congrArg Subtype.val h)), fun η ↦
      ⟨⟨equivAugmentedSimplicialObject.inverse.map
        ((SimplicialObject.trivAugmentation _).map (inv i)) ≫ η.1, fun b σ ↦ ?_⟩, Subtype.ext ?_⟩⟩
    · refine (η.2 b _).trans ?_
      have h : (SimplicialObject.trivAugmentation (Type u)).map (inv i) ≫
          (SimplicialObject.trivAugmentation _).map (i ≫ p) =
            (SimplicialObject.trivAugmentation _).map p := by
        rw [← Functor.map_comp, IsIso.inv_hom_id_assoc]
      refine Eq.trans ?_ (congrArg (fun φ : (SimplicialObject.trivAugmentation (Type u)).obj L ⟶
        (SimplicialObject.trivAugmentation _).obj C ↦
          (equivAugmentedSimplicialObject.inverse.map φ).app b σ) h)
      rw [Functor.map_comp equivAugmentedSimplicialObject.inverse]
      rfl
    · change _ ≫ _ ≫ η.1 = _
      rw [← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
      simp
  exact NatIso.isIso_of_isIso_app _

/-- The projection of the slice over a diagram is opposite to that of the slice under its
opposite. -/
theorem sliceOverOpIso_comp_apexMap (p : K ⟶ C) :
    (sliceOverOpIso p).hom ≫ sliceUnder.apexMap (opFunctor.map p) =
      opFunctor.map (Published3.SliceOver.forget p) :=
  rfl

/-- **A vertex is strongly final exactly when the projection from the slice over it is a trivial
fibration.** -/
theorem trivialFibrations_forget_iff (x : C _⦋0⦌) :
    trivialFibrations (Published3.SliceOver.forget (SSet.const x : Δ[0] ⟶ C)) ↔
      IsStronglyFinal x := by
  let e : Δ[0] ≅ (Δ[0] : SSet.{u}).op := stdSimplex.isTerminalObj₀.uniqueUpToIso
    (stdSimplex.isTerminalObj₀.isTerminalObj opEquivalence.{u}.functor _)
  have he : e.hom ≫ opFunctor.map (SSet.const x) = SSet.const (opObjEquiv.symm x : C.op _⦋0⦌) := by
    ext n s
    exact congrArg (fun f : n.unop ⟶ ⦋0⦌ ↦ opObjEquiv.symm (C.map f.op x)) (Subsingleton.elim _ _)
  have := isIso_sliceUnderRestrict e.hom (opFunctor.map (SSet.const x : Δ[0] ⟶ C))
  have : trivialFibrations.{u}.RespectsIso :=
    inferInstanceAs (MorphismProperty.monomorphisms SSet.{u}).rlp.RespectsIso
  rw [← trivialFibrations_opFunctor_map_iff, ← sliceOverOpIso_comp_apexMap,
    trivialFibrations.cancel_left_of_respectsIso, ← sliceUnderRestrict_comp_apexMap e.hom,
    trivialFibrations.cancel_left_of_respectsIso, he,
    Checks.StronglyInitialSlice.trivialFibrations_apexMap_iff,
    isStronglyFinal_iff_isStronglyInitial_op]

end InfinityCat
