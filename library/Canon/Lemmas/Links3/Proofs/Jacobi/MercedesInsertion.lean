import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.Jacobi.TangleInsertion
import Canon.Lemmas.Jacobi.InsertAtConnected
import Canon.Lemmas.Jacobi.VogelOpen
import Canon.Lemmas.Links3.Proofs.Jacobi.ClosedDiagram
import Canon.Lemmas.Links3.Proofs.Jacobi.VertexInsertion
import Canon.Other.Proofs.FiniteType.LieWeightSystem.Jacobi
import Canon.Other.Proofs.Lemmas.FiniteType.Vogel.Insertion

/-!
# Vogel's algebra and the Mercedes-Benz diagram

The proofs put a combination of connected diagrams on three points in the place of the vertex of
the Mercedes-Benz diagram, by `Canon.FiniteType.insertMercedesBenz`. For rational coefficients and
the antisymmetric combinations, which form Vogel's algebra, this is the official map
`Jacobi.mercedesAct`.

## Main definitions and results

* `Published3.Links.MercedesInsertion.lambdaEquiv`: the module of the antisymmetric combinations is
  the official one.
* `Published3.Links.MercedesInsertion.closedEquiv_insertion`: the insertion at a vertex of a diagram
  on a circle is the official one.
* `Published3.Links.MercedesInsertion.closedEquiv_insertMercedesBenz`: the two maps agree.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.JacobiDiagram
open Jacobi (TangleSpace connSubmodule mercedesAct mercedesDiagram)
open Jacobi.Diagram (cls_fin insertAt_relabelLegs vertexOf)
open Published3.Links.Jacobi (closedDiagram closedEquiv closedEquiv_mk reach_iff_linked)
open Published3.Links.VertexInsertion

namespace Published3.Links.MercedesInsertion

section ThreePoints

variable (R : Type) [CommRing R]

/-- The class of a connected diagram on three points goes to the class of its graph. -/
def threePoints : Canon.FiniteType.ThreePointSpace R →ₗ[R] Jacobi.Space R (Fin 3) :=
  (Jacobi.Space.legged R (Fin 3)).symm.toLinearMap ∘ₗ threePointLegged R

variable {R} {P : JacobiDiagram (Skeleton.circles 0) (Fin 3)}

theorem threePoints_mk (hP : P.IsThreePointDiagram) :
    threePoints R (JacobiModule.mk P hP) = (threeGraph hP).cls R := by
  rw [threePoints, LinearMap.comp_apply, threePointLegged, weaken_mk,
    ← LeggedGraph.cls_ofDiagram P hP.2, LinearEquiv.coe_coe, Jacobi.Space.legged_symm_cls]
  rfl

theorem threePoints_injective : Function.Injective (threePoints R) :=
  (Jacobi.Space.legged R (Fin 3)).symm.injective.comp
    (weaken_injective isStablePredicate_isThreePointDiagram isStablePredicate_bijective
      fun _ h => h.2)

/-- A permutation of the three points renames the legs. -/
theorem threePoints_permutePoints (σ : Equiv.Perm (Fin 3))
    (u : Canon.FiniteType.ThreePointSpace R) :
    threePoints R (permutePoints R σ u) = Jacobi.Space.relabelLegs R σ (threePoints R u) := by
  refine LinearMap.congr_fun (f := threePoints R ∘ₗ permutePoints R σ)
    (g := Jacobi.Space.relabelLegs R σ ∘ₗ threePoints R)
    (JacobiModule.linearMap_ext fun P hP => ?_) u
  have h : threeGraph (hP.mapColour σ) = (threeGraph hP).relabelLegs σ :=
    congrArg Jacobi.Diagram.ofLegged (ofDiagram_mapColour P hP.2 σ)
  rw [LinearMap.comp_apply, LinearMap.comp_apply, threePoints_mk, Jacobi.Space.relabelLegs_cls, ← h]
  exact (congrArg (threePoints R) (JacobiModule.lift_mk ..)).trans (threePoints_mk (hP.mapColour σ))

/-- A diagram is connected exactly when its graph is. -/
theorem isConnected_iff {X : Skeleton} {C : Type} (D : JacobiDiagram X C) :
    D.IsConnected ↔ (graph D).Connected := by
  have hv : Function.Surjective (vertexOf : D.Ends → Fin D.numVertices ⊕ Univalent D) := by
    rintro (v | l)
    exacts [⟨.inl (v, 0), rfl⟩, ⟨.inr l, rfl⟩]
  refine and_congr ⟨fun ⟨a⟩ => ⟨vertexOf a⟩, fun ⟨a⟩ => ⟨(hv a).choose⟩⟩ ?_
  rw [hv.forall₂]
  exact forall₂_congr fun a b => reach_iff_linked

/-- The classes of the connected diagrams on three points span the official connected part. -/
theorem range_threePoints : LinearMap.range (threePoints R) = connSubmodule R (Fin 3) := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨u, rfl⟩
    have h : (connSubmodule R (Fin 3)).mkQ ∘ₗ threePoints R = 0 :=
      JacobiModule.linearMap_ext fun P hP => by
        rw [LinearMap.comp_apply, threePoints_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2
          (((isConnected_iff P).1 hP.1).relabelLegs (pointEquiv hP)).cls_mem
    exact (Submodule.Quotient.mk_eq_zero _).1 (LinearMap.congr_fun h u)
  · rintro _ ⟨n, E, hE, rfl⟩
    have h : E.toLegged.toDiagram.IsThreePointDiagram :=
      ⟨(isConnected_iff _).2 (hE.map_equiv _ _), E.toLegged.toDiagram_colour⟩
    refine ⟨JacobiModule.mk _ h, ?_⟩
    rw [threePoints, LinearMap.comp_apply, threePointLegged, weaken_mk, ← cls_fin]
    exact Jacobi.Space.legged_symm_cls E.toLegged

end ThreePoints

/-- The same combinations are antisymmetric. -/
theorem mem_vogelSubmodule_iff (u : Canon.FiniteType.ThreePointSpace ℚ) :
    u ∈ vogelSubmodule ℚ ↔ threePoints ℚ u ∈ Jacobi.Lambda := by
  have h : threePoints ℚ u ∈ connSubmodule ℚ (Fin 3) := range_threePoints.le ⟨u, rfl⟩
  refine Iff.trans (forall_congr' fun σ => ?_) (and_iff_right h).symm
  rw [← threePoints_injective.eq_iff, threePoints_permutePoints, map_smul, Units.smul_def,
    Int.cast_smul_eq_zsmul]

/-- The module of the antisymmetric combinations of connected diagrams on three points is the
official one, diagram by diagram. -/
def lambdaEquiv : vogelSubmodule ℚ ≃ₗ[ℚ] Jacobi.Lambda :=
  (Submodule.equivMapOfInjective _ threePoints_injective (vogelSubmodule ℚ)).trans
    (LinearEquiv.ofEq _ _ (le_antisymm
      (Submodule.map_le_iff_le_comap.2 fun u hu => (mem_vogelSubmodule_iff u).1 hu) fun x hx => by
        obtain ⟨u, rfl⟩ := range_threePoints.ge hx.1
        exact ⟨u, (mem_vogelSubmodule_iff u).2 hx, rfl⟩))

section Insertion

variable {R : Type} [CommRing R]

/-- The insertion at a vertex of a diagram on a circle is the official one. -/
theorem closedEquiv_insertion {D : JacobiDiagram Skeleton.circle Empty}
    (hD : D.HasNoClosedComponent) (v : Fin D.numVertices)
    (hv : ∀ P hP, (D.insert v P hP).HasNoClosedComponent)
    (u : Canon.FiniteType.ThreePointSpace R) :
    closedEquiv R (insertion D v hv u) = (closedDiagram D hD).insertAt R v (threePoints R u) := by
  refine LinearMap.congr_fun (f := (closedEquiv R).toLinearMap ∘ₗ insertion D v hv)
    (g := (closedDiagram D hD).insertAt R v ∘ₗ threePoints R)
    (JacobiModule.linearMap_ext fun P hP => ?_) u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, insertion_mk, threePoints_mk,
    LinearEquiv.coe_coe, closedEquiv_mk]
  refine (TangleSpace.ofGraph_cls _ (closedDiagram D hD) _
    (closedDiagram _ (hv P hP)).linked_leg).symm.trans ?_
  exact congrArg (TangleSpace.ofGraph _ (closedDiagram D hD)) (insertAt_cls hP R).symm

/-- The Mercedes-Benz diagrams are the same. -/
theorem insertAt_mercedesBenz (x : Jacobi.Space R (Fin 3)) :
    (closedDiagram mercedesBenz hasNoClosedComponent_mercedesBenz).insertAt R (0 : Fin 1) x =
      mercedesDiagram.insertAt R (κ := fun _ => .circle) (0 : Fin 1) x := by
  let D := closedDiagram mercedesBenz hasNoClosedComponent_mercedesBenz
  let e : D.L ≃ Fin 3 := mercedesBenz.pointsEquiv.symm
  have h : D.graph.relabelLegs e = Jacobi.Diagram.tripod := by
    refine Jacobi.Diagram.ext fun x => ?_
    rcases x with ⟨w, i⟩ | i
    · obtain rfl : w = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      rfl
    · rfl
  have h₁ := LinearMap.congr_fun (insertAt_relabelLegs (R := R) D.graph e (0 : Fin 1)) x
  rw [h] at h₁
  refine Eq.trans ?_ (congrArg (TangleSpace.ofGraph (fun _ => .circle) mercedesDiagram) h₁).symm
  exact (TangleSpace.ofGraph_relabelLegs (D := D) (E := mercedesDiagram) _ e
    (fun _ => .of_eq _ rfl) _).symm

/-- **The Mercedes-Benz diagram.** To put an antisymmetric combination in the place of its vertex is
the official action of Vogel's algebra on it. -/
theorem closedEquiv_insertMercedesBenz (u : vogelSubmodule ℚ) :
    closedEquiv ℚ (insertMercedesBenz ℚ u) = mercedesAct (lambdaEquiv u) :=
  (closedEquiv_insertion hasNoClosedComponent_mercedesBenz _ _ _).trans (insertAt_mercedesBenz _)

end Insertion

end Published3.Links.MercedesInsertion
