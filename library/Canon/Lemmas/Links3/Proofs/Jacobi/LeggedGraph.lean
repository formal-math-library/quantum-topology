/-
Jacobi diagrams without skeleton whose legs are named by a type.
-/
import Canon.Bridge.Proofs.Jacobi.Legged
import Canon.FiniteTypeFoundations.JacobiCategory.DiagramAlgebra
import Canon.Jacobi.Insertion
import Canon.Lemmas.Jacobi.InsertAt
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Slide
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Sum

/-!
# Diagrams with named legs, insertion at a vertex, and the strut

`Canon.FiniteType.LeggedSpace R L` is the space of the Jacobi diagrams without skeleton whose legs
are in bijection with `L`, modulo AS and IHX.  It is the official space `Jacobi.Space R L`, by the
isomorphism that carries the class of a graph to the class of the same graph.  Under it the
insertions at a vertex agree, and the strut is the official one.

## Main results

* `Published3.Links.exists_equiv_leggedSpace`: the two spaces are isomorphic, for every `L`.
* `Published3.Links.legged_insertAt`: the insertions at a vertex agree.
* `Published3.Links.of_ofLegged_strut`: the struts agree.
-/

open Canon.FiniteType
open Canon.FiniteType.LeggedGraph (LegsInternal cutPorts cutVertex glue gluedOuter)
open Jacobi Jacobi.Diagram

namespace Published3.Links

/-- The space of diagrams with legs in bijection with `L` is the official one, by an isomorphism
that carries the class of a graph to the class of the same graph.  For an infinite `L` there are no
graphs, and both spaces are zero. -/
theorem exists_equiv_leggedSpace (R : Type*) [CommRing R] (L : Type) [DecidableEq L] :
    ∃ e : Jacobi.Space R L ≃ₗ[R] LeggedSpace R L,
      ∀ [Fintype L] (V : Type) [Fintype V] (D : Diagram V L),
        e (D.cls R) = LeggedGraph.cls R D.toLegged := by
  cases finite_or_infinite L with
  | inl h =>
    have := Fintype.ofFinite L
    refine ⟨Jacobi.Space.legged R L, fun {i} V _ D => ?_⟩
    obtain rfl := Subsingleton.elim i this
    exact Jacobi.Space.legged_cls D
  | inr h =>
    have h₁ : Subsingleton (Jacobi.Space R L) := by
      refine ⟨fun x y => ?_⟩
      have e : (LinearMap.id : Jacobi.Space R L →ₗ[R] Jacobi.Space R L) = 0 :=
        Jacobi.Space.hom_ext fun n D => (h.not_finite D.finite_legs).elim
      rw [← LinearMap.id_apply (R := R) x, ← LinearMap.id_apply (R := R) y, e]
      rfl
    have h₂ : Subsingleton (LeggedSpace R L) := by
      refine ⟨fun x y => ?_⟩
      have e : (LinearMap.id : LeggedSpace R L →ₗ[R] LeggedSpace R L) = 0 :=
        JacobiModule.linearMap_ext fun D hD =>
          (h.not_finite (Finite.of_surjective D.colour hD.surjective)).elim
      rw [← LinearMap.id_apply (R := R) x, ← LinearMap.id_apply (R := R) y, e]
      rfl
    exact ⟨0, fun {i} => (h.not_finite i.finite).elim⟩

section Insertion

variable {V W L : Type} [DecidableEq V]

/-- All legs of a graph end at vertices in one sense exactly when they do in the other. -/
theorem legsInternal_toLegged_iff {J : Type} (E : Diagram W J) :
    LegsInternal E.toLegged ↔ E.LegsOnVertices :=
  forall_congr' fun _ => Sum.isLeft_iff

/-- A vertex `v` replaced by a graph with three legs: the two results are the same graph, up to the
order in which the old and the new vertices are listed. -/
theorem glue_cutVertex (D : Diagram V L) (v : V) (E : Diagram W (Fin 3)) (hE : E.LegsOnVertices) :
    (glue (cutVertex D.toLegged v) E.toLegged ((legsInternal_toLegged_iff E).2 hE)).mapVertices
        (Equiv.sumComm _ _) = (D.replaceVertex v E hE).toLegged := by
  let place (y : HalfEdge V L) : HalfEdge (W ⊕ {x : V // x ≠ v}) L :=
    vertexEquiv L (Equiv.sumComm {x : V // x ≠ v} W)
      (gluedOuter E.toLegged ((legsInternal_toLegged_iff E).2 hE) (cutPorts v y))
  have hend : ∀ y, place y = replaceVertexEnd v E (place y) y := by
    rintro (⟨x, i⟩ | l)
    · by_cases hx : x = v
      · subst hx
        obtain ⟨⟨w, k⟩, hp⟩ := hE i
        have e : cutPorts (L := L) x (.inl (x, i)) = .inr (.inl i) := by simp [cutPorts]
        simp only [place]
        rw [e, LeggedGraph.gluedOuter_leg _ _ (q := (w, k)) hp, replaceVertexEnd_self _ _ _ hp]
        rfl
      · have e : cutPorts (L := L) v (.inl (x, i)) = .inl (⟨x, hx⟩, i) := by simp [cutPorts, hx]
        simp only [place]
        rw [e, replaceVertexEnd_of_ne _ _ _ hx]
        rfl
    · rfl
  refine LeggedGraph.eq_of_glue _ _ _ _ (vertexEquiv L (Equiv.sumComm _ _)) (fun x => ?_)
    fun q q' h => replaceVertex_pair_of_vertex D v hE h
  obtain ⟨y, rfl⟩ := (cutPorts v).surjective x
  rw [cutVertex, LeggedGraph.map_mate]
  refine (congrArg _ (hend y)).trans (Eq.trans ?_ (hend (D.pair y)).symm)
  exact replaceVertex_pair_replaceVertexEnd D v hE _ _ y

/-- The insertion of a combination of diagrams with three legs at a vertex of a graph is the
official one. -/
theorem legged_insertAt {R : Type} [CommRing R] [DecidableEq L] [Fintype V] [Fintype L]
    (D : Diagram V L) (v : V) (x : Jacobi.Space R (Fin 3)) :
    Jacobi.Space.legged R L (D.insertAt R v x) =
      LeggedGraph.insertCls R D.toLegged v (Jacobi.Space.legged R (Fin 3) x) := by
  refine LinearMap.congr_fun (f := (Jacobi.Space.legged R L).toLinearMap ∘ₗ D.insertAt R v)
    (g := LeggedGraph.insertCls R D.toLegged v ∘ₗ (Jacobi.Space.legged R (Fin 3)).toLinearMap)
    (Jacobi.Space.hom_ext fun n E => ?_) x
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [← Diagram.cls_fin, insertAt_cls, Jacobi.Space.legged_cls, LeggedGraph.insertCls,
    LeggedGraph.glueCls_cls]
  by_cases hE : E.LegsOnVertices
  · rw [insertCls_of_legsOnVertices D v hE, Jacobi.Space.legged_cls,
      LeggedGraph.glueValue_of_internal _ _ ((legsInternal_toLegged_iff E).2 hE),
      ← glue_cutVertex D v E hE, LeggedGraph.cls_mapVertices]
  · rw [insertCls_of_not_legsOnVertices D v hE, map_zero,
      LeggedGraph.glueValue_of_not_internal _ _ (mt (legsInternal_toLegged_iff E).1 hE)]

end Insertion

/-- The strut with its two legs coloured is the official strut. -/
theorem of_ofLegged_strut {k : Type*} [CommRing k] {C : Type} (x y : C) :
    FiniteTypeFoundations.DiagramSpace.of k (ofLegged LeggedGraph.strut) ![x, y] =
      FiniteTypeFoundations.DiagramSpace.strut k x y := by
  have e : ofLegged LeggedGraph.strut = SmallDiagram.strut.graph := by
    refine Diagram.ext fun a => ?_
    rcases a with ⟨v, -⟩ | l
    · exact v.elim
    · fin_cases l <;> rfl
  rw [e]
  rfl

end Published3.Links
