import Canon.Lemmas.Links3.Proofs.Jacobi.BasedSpace
import Canon.Lemmas.SharedLemmasB.JacobiReading.Legs
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Class

/-!
# Jacobi diagrams without closed components

The proofs about finite type invariants use the space `Canon.FiniteType.StarredSpace` of the Jacobi
diagrams in which every component meets the skeleton or has a leg. It is the official space
`Jacobi.TangleSpace` for the components of the skeleton and for colours without link relations,
diagram by diagram.

## Main definitions

* `Published3.Links.Jacobi.tangleEquiv`: the isomorphism.
-/

noncomputable section

open Canon.FiniteType (Skeleton JacobiModule StarredSpace)
open Canon.FiniteType.JacobiSpace (cls cls_of classMap classMap_single_of_not)
open SharedLemmasB.JacobiReading (dropLegless dropLegless_ofTangle)
open Jacobi (TangleDiagram TangleSpace BasedSpace)
open Jacobi.Diagram (vertexOf)

namespace Published3.Links.Jacobi

section Diagram

variable {X : Skeleton} {C : Type} {D : Canon.FiniteType.JacobiDiagram X C}

/-- A path of ends of a diagram is a chain of edges of its graph. -/
theorem reach_iff_linked {a b : D.Ends} :
    D.Reach a b ↔ (graph D).Linked (vertexOf a) (vertexOf b) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h ih =>
      rcases h with rfl | ⟨w, i, j, rfl, rfl⟩
      exacts [ih.trans ((graph D).linked_pair _), ih]
  · have hv {a b : D.Ends} (h : vertexOf a = vertexOf b) : D.Reach a b := by
      rcases a with ⟨v, i⟩ | a <;> rcases b with ⟨w, j⟩ | b
      · cases h
        exact .single (.inr ⟨v, i, j, rfl, rfl⟩)
      · cases h
      · cases h
      · cases h
        exact .refl
    generalize hb : vertexOf b = v at h
    induction h generalizing b with
    | refl => exact hv hb.symm
    | tail _ h ih =>
      obtain ⟨c, hc, hc'⟩ := h
      exact ((ih hc).tail (.inl rfl)).trans (hv (hc'.trans hb.symm))

/-- Every component of a diagram meets the skeleton or has a leg exactly when its graph has a
univalent vertex in each component. -/
theorem isBoundaryConnected_listed : (listed D).IsBoundaryConnected ↔ D.HasNoClosedComponent :=
  forall_congr' fun v => exists_congr fun a =>
    (reach_iff_linked (a := .inl (v, 0)) (b := .inr a)).symm

/-- A diagram without closed components as an official one. -/
def tangle (D : Canon.FiniteType.JacobiDiagram X C) (h : D.HasNoClosedComponent) :
    TangleDiagram (Place X C) :=
  Checks.BoundaryConnectedPart.toTangle (listed D) (isBoundaryConnected_listed.2 h)

end Diagram

variable (R : Type*) [CommRing R] (X : Skeleton) (C : Type)

/-- The components of the skeleton and colours without link relations. -/
abbrev starredKinds : Place X C → _root_.Jacobi.SiteKind :=
  BasedSpace.basedKinds Sum.isLeft C

/-- A diagram without closed components goes to its class in the official space. -/
def toTangleSpace : StarredSpace R X C →ₗ[R] TangleSpace R (starredKinds X C) :=
  dropLegless R Sum.isLeft ∘ₗ toBased R _

/-- The diagrams with closed components go to zero and the others to themselves. -/
def dropClosed : FullModule R X C →ₗ[R] StarredSpace R X C :=
  JacobiModule.lift (fun D => cls R D.1) fun s hs => by
    have := Canon.FiniteType.JacobiSpace.classMap_eq_zero (Submodule.subset_span hs)
    rw [classMap, Finsupp.linearCombination_mapDomain] at this
    refine Eq.trans (congrArg (Finsupp.linearCombination R · s) (funext fun D => ?_)) this
    exact (Finsupp.linearCombination_single ..).trans (one_smul ..)

variable {R X C} {D : Canon.FiniteType.JacobiDiagram X C}

theorem toTangleSpace_mk (h : D.HasNoClosedComponent) :
    toTangleSpace R X C (JacobiModule.mk D h) = TangleSpace.of R _ (tangle D h) := by
  rw [toTangleSpace, LinearMap.comp_apply, toBased_mk, dropLegless]
  exact (BasedSpace.lift_of ..).trans (dif_pos (isBoundaryConnected_listed.2 h))

theorem dropClosed_mk (D : Canon.FiniteType.JacobiDiagram X C) :
    dropClosed R X C (JacobiModule.mk D trivial) = cls R D :=
  JacobiModule.lift_mk _ _ D trivial

/-- Diagrams with closed components may be dropped before or after the translation. -/
theorem toTangleSpace_dropClosed (a : FullModule R X C) :
    toTangleSpace R X C (dropClosed R X C a) = dropLegless R Sum.isLeft (basedEquiv R X C a) := by
  suffices h : toTangleSpace R X C ∘ₗ dropClosed R X C =
      dropLegless R Sum.isLeft ∘ₗ (basedEquiv R X C).toLinearMap from LinearMap.congr_fun h a
  refine JacobiModule.linearMap_ext fun D _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, dropClosed_mk]
  refine Eq.trans ?_ (congrArg _ (basedEquiv_mk D).symm)
  by_cases h : D.HasNoClosedComponent
  · rw [cls_of h, toTangleSpace_mk, dropLegless]
    exact ((BasedSpace.lift_of ..).trans (dif_pos (isBoundaryConnected_listed.2 h))).symm
  · rw [cls, classMap_single_of_not h, map_zero, dropLegless]
    exact ((BasedSpace.lift_of ..).trans (dif_neg (mt isBoundaryConnected_listed.1 h))).symm

variable (R X C)

/-- The space of the Jacobi diagrams without closed components on the skeleton `X` with legs
coloured by `C`, modulo AS, IHX and STU, is the official one. -/
def tangleEquiv : StarredSpace R X C ≃ₗ[R] TangleSpace R (starredKinds X C) :=
  LinearEquiv.ofLinearMap (toTangleSpace R X C)
    (dropClosed R X C ∘ₗ (basedEquiv R X C).symm.toLinearMap ∘ₗ BasedSpace.ofTangle R _ C)
    (LinearMap.ext fun a => by
      refine (toTangleSpace_dropClosed _).trans ?_
      rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]
      exact dropLegless_ofTangle R _ a)
    (JacobiModule.linearMap_ext fun D h => by
      have e : BasedSpace.ofTangle R Sum.isLeft C (TangleSpace.of R (starredKinds X C)
          (tangle D h)) = basedEquiv R X C (JacobiModule.mk D trivial) :=
        (BasedSpace.ofTangle_of ..).trans (basedEquiv_mk D).symm
      rw [LinearMap.comp_apply, toTangleSpace_mk, LinearMap.comp_apply, LinearMap.comp_apply, e,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, dropClosed_mk, cls_of h]
      rfl)

variable {R X C}

/-- The isomorphism carries a diagram to the same diagram. -/
@[simp]
theorem tangleEquiv_mk (h : D.HasNoClosedComponent) :
    tangleEquiv R X C (JacobiModule.mk D h) = TangleSpace.of R _ (tangle D h) :=
  toTangleSpace_mk h

end Published3.Links.Jacobi
