import Canon.Jacobi.Insertion
import Canon.Other.Proofs.FiniteType.Vogel.Insertion

/-!
# Putting a diagram with three legs in the place of a vertex

A Jacobi diagram on a skeleton has an underlying uni-trivalent graph, whose univalent vertices are
the points on the skeleton and the legs.  Replacing a trivalent vertex by a connected diagram on
three points is the official insertion on the underlying graphs.

## Main results

* `Published3.Links.VertexInsertion.graph_insert`: the graph of the new diagram is the graph of the
  old one with the vertex replaced.
* `Published3.Links.VertexInsertion.insertAt_cls`: so the classes agree with the official insertion.
-/

open Canon.FiniteType Canon.FiniteType.JacobiDiagram Jacobi.Diagram

namespace Published3.Links.VertexInsertion

variable {X : Skeleton} {C : Type*}

/-- The points on the skeleton and the legs of a diagram: the univalent vertices of its graph. -/
abbrev Univalent (D : JacobiDiagram X C) : Type :=
  (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs

/-- The uni-trivalent graph of a diagram on a skeleton. -/
def graph (D : JacobiDiagram X C) : Jacobi.Diagram (Fin D.numVertices) (Univalent D) where
  pair := D.mate_involutive.toPerm
  pair_pair := D.mate_involutive
  pair_ne := D.mate_ne

/-- The legs of a diagram on three points, each one named by its point. -/
noncomputable def pointEquiv {P : JacobiDiagram (Skeleton.circles 0) (Fin 3)}
    (hP : P.IsThreePointDiagram) : Univalent P ≃ Fin 3 :=
  haveI : IsEmpty (Σ x, Fin (P.numPoints x)) := ⟨fun x => x.1.elim Fin.elim0 Fin.elim0⟩
  (Equiv.emptySum _ _).trans (Equiv.ofBijective _ hP.2)

/-- The graph of a diagram on three points, with the points as its legs. -/
noncomputable def threeGraph {P : JacobiDiagram (Skeleton.circles 0) (Fin 3)}
    (hP : P.IsThreePointDiagram) : Jacobi.Diagram (Fin P.numVertices) (Fin 3) :=
  (graph P).relabelLegs (pointEquiv hP)

variable {D : JacobiDiagram X C} {v : Fin D.numVertices}
  {P : JacobiDiagram (Skeleton.circles 0) (Fin 3)} (hP : P.IsThreePointDiagram)

theorem threeGraph_pair (a : P.Ends) :
    (threeGraph hP).pair (legEquiv _ (pointEquiv hP) a) =
      legEquiv _ (pointEquiv hP) (P.mate a) :=
  map_pair_apply _ _ _

theorem threeGraph_pair_threePointEnd (k : Fin 3) :
    (threeGraph hP).pair (.inl (P.threePointEnd hP k)) = .inr k := by
  refine (threeGraph_pair hP (.inl (P.threePointEnd hP k))).trans ?_
  rw [mate_threePointEnd]
  exact congrArg Sum.inr (Fintype.rightInverse_bijInv hP.2 k)

theorem legsOnVertices : (threeGraph hP).LegsOnVertices := fun k =>
  ⟨_, ((threeGraph hP).pair_eq_iff.1 (threeGraph_pair_threePointEnd hP k)).symm⟩

/-- The half-edges of the graph with the vertex replaced, as ends of the new diagram. -/
def toInsert : Jacobi.HalfEdge (Fin P.numVertices ⊕ {u : Fin D.numVertices // u ≠ v})
    (Univalent D) → D.InsertEnd v P
  | .inl (.inl w, i) => .inr (w, i)
  | .inl (.inr u, i) => .inl ⟨.inl (u, i), fun _ h => u.2 (congrArg Prod.fst (Sum.inl.inj h))⟩
  | .inr l => .inl ⟨.inr l, fun _ h => by cases h⟩

theorem toInsert_replaceVertexEnd (x) (y : D.Ends) :
    toInsert (replaceVertexEnd v (threeGraph hP) x y) = D.replaceEnd v hP y := by
  rcases y with ⟨u, k⟩ | l
  · by_cases h : u = v
    · subst h
      have hk := (threeGraph hP).pair_eq_iff.1 (threeGraph_pair_threePointEnd hP k)
      rw [replaceVertexEnd_self _ _ _ hk.symm, replaceEnd, dif_pos rfl]
      rfl
    · rw [replaceVertexEnd_of_ne _ _ _ h]
      simp [toInsert, replaceEnd, h]
  · rfl

theorem toInsert_replaceVertexFun (x) :
    toInsert ((graph D).replaceVertexFun v (threeGraph hP) x) =
      D.insertMate v hP (toInsert x) := by
  rcases x with ⟨w | u, i⟩ | l
  · have h := threeGraph_pair hP (.inl (w, i))
    rcases hm : P.mate (.inl (w, i)) with q | x | j
    · rw [hm] at h
      refine (congrArg toInsert (replaceVertexFun_of_vertex _ _ _ h)).trans ?_
      simp [toInsert, insertMate, hm]
    · exact x.1.elim Fin.elim0 Fin.elim0
    · rw [hm] at h
      refine (congrArg toInsert (replaceVertexFun_of_leg _ _ _ h)).trans ?_
      refine (toInsert_replaceVertexEnd hP _ _).trans ?_
      simp only [toInsert, insertMate, hm]
      rfl
  · exact toInsert_replaceVertexEnd hP _ _
  · exact toInsert_replaceVertexEnd hP _ _

variable (D v P) in
/-- The vertices of the inserted diagram and the other old ones, as vertices of the new diagram. -/
def vertexMap : Fin P.numVertices ⊕ {u : Fin D.numVertices // u ≠ v} →
    Fin (D.numVertices - 1 + P.numVertices)
  | .inl w => Fin.natAdd _ w
  | .inr u => Fin.castAdd _ (D.keptVertex v u u.2)

theorem insertEnd_toInsert (a : Fin P.numVertices ⊕ {u : Fin D.numVertices // u ≠ v}) (i : Fin 3) :
    D.insertEnd v P (toInsert (.inl (a, i))) = .inl (vertexMap D v P a, i) := by
  rcases a with w | u <;> rfl

theorem toInsert_bijective : Function.Bijective (toInsert (D := D) (v := v) (P := P)) := by
  constructor
  · rintro (⟨w | u, i⟩ | l) (⟨w' | u', i'⟩ | l') h <;>
      simp_all [toInsert, Subtype.ext_iff]
  · rintro (⟨⟨w, i⟩ | x, h⟩ | ⟨q, i⟩)
    · exact ⟨.inl (.inr ⟨w, fun e => h i (by rw [e])⟩, i), rfl⟩
    · exact ⟨.inr x, rfl⟩
    · exact ⟨.inl (.inl q, i), rfl⟩

theorem vertexMap_bijective : Function.Bijective (vertexMap D v P) := by
  have hb := (D.insertEnd_bijective v P).comp toInsert_bijective
  constructor
  · intro a b h
    have := hb.1 (a₁ := .inl (a, 0)) (a₂ := .inl (b, 0)) <| by
      simp only [Function.comp_apply, insertEnd_toInsert, h]
    exact congrArg Prod.fst (Sum.inl.inj this)
  · intro u
    obtain ⟨x, hx⟩ := hb.2 (.inl (u, 0))
    rcases x with ⟨a, i⟩ | l
    · rw [Function.comp_apply, insertEnd_toInsert] at hx
      exact ⟨a, congrArg Prod.fst (Sum.inl.inj hx)⟩
    · cases hx

variable (D v P) in
/-- The numbering of the vertices of the new diagram. -/
noncomputable def vertexEquiv : Fin P.numVertices ⊕ {u : Fin D.numVertices // u ≠ v} ≃
    Fin (D.numVertices - 1 + P.numVertices) :=
  Equiv.ofBijective _ vertexMap_bijective

/-- **The two insertions agree on graphs.**  The graph of the diagram in which `P` has taken the
place of the vertex `v` is the graph of `D` with `v` replaced by the graph of `P`, up to the
numbering of the vertices. -/
theorem graph_insert : graph (D.insert v P hP) =
    ((graph D).replaceVertex v (threeGraph hP) (legsOnVertices hP)).relabel (vertexEquiv D v P) := by
  ext x
  obtain ⟨x, rfl⟩ := (Jacobi.Diagram.vertexEquiv (Univalent D) (vertexEquiv D v P)).surjective x
  have key : ∀ x, Jacobi.Diagram.vertexEquiv (Univalent D) (vertexEquiv D v P) x =
      D.insertEnd v P (toInsert x) := by
    rintro (⟨a, i⟩ | l)
    · exact (insertEnd_toInsert a i).symm
    · rfl
  refine Eq.trans ?_ (map_pair_apply _ _ _).symm
  refine (congrArg (D.insert v P hP).mate (key x)).trans ?_
  refine Eq.trans ?_ (key _).symm
  rw [replaceVertex_pair, toInsert_replaceVertexFun]
  exact D.mate_insert v hP _

/-- **The two insertions agree on classes.**  The official insertion at the vertex `v` takes the
class of a connected diagram `P` on three points to the class of the diagram in which `P` has taken
the place of `v`. -/
theorem insertAt_cls (R : Type*) [CommRing R] :
    (graph D).insertAt R v ((threeGraph hP).cls R) = (graph (D.insert v P hP)).cls R := by
  rw [Jacobi.Diagram.insertAt_cls, insertCls_of_legsOnVertices _ _ (legsOnVertices hP),
    graph_insert]
  exact (cls_relabel _ _).symm

end Published3.Links.VertexInsertion
