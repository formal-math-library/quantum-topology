import Canon.Lemmas.Links2.Graph.ExampleMap
import Canon.Lemmas.Links2.GraphHomology.Faces
import Mathlib.LinearAlgebra.Trace

/-!
# Chains of a rose, and some small fat graphs

The chains of a rose have its petals as a basis. The fat graphs are a loop and an edge on the
sphere, and two loops on the torus that cross at their vertex.
-/

namespace Published2.GraphHomology

/-- A loop on the sphere: the links `true` and `false` run along it in the two directions. -/
def sphereLoop : FatGraph Unit Bool where
  reverse := not
  reverse_reverse := by decide
  reverse_ne := by decide
  target _ := ()
  next := Equiv.swap false true
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := by simp
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- An edge between two vertices on the sphere: the link `b` points to the vertex `b`. -/
def sphereEdge : FatGraph Bool Bool where
  reverse := not
  reverse_reverse := by decide
  reverse_ne := by decide
  target b := b
  next := 1
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := by simp
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- Two loops on the torus with one common point, where they cross: the links `0` and `2` run along
the first loop in the two directions, and the links `1` and `3` along the second one. -/
def torusLoops : FatGraph Unit (Fin 4) where
  reverse i := i + 2
  reverse_reverse := by decide
  reverse_ne := by decide
  target _ := ()
  next := Equiv.addRight 1
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := by simp
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- The rose with two petals on the sphere: the links `0` and `2` run along the first petal in the
two directions, and the links `1` and `3` along the second one. -/
def sphereLoops : FatGraph Unit (Fin 4) where
  reverse i := i + 2
  reverse_reverse := by decide
  reverse_ne := by decide
  target _ := ()
  next := ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := by simp
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- Three edges between two vertices on the torus: the links `0`, `1`, `2` point to the first vertex
and their reversals `3`, `4`, `5` to the second one, in this order. -/
def torusTheta : FatGraph (Fin 2) (Fin 6) where
  reverse i := i + 3
  reverse_reverse := by decide
  reverse_ne := by decide
  target := ![0, 0, 0, 1, 1, 1]
  next := ⟨![1, 2, 0, 4, 5, 3], ![2, 0, 1, 5, 3, 4], by decide, by decide⟩
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := by simp
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- The map from the three edges to the two loops on the torus that contracts the third edge. -/
def thetaCollapse : GraphMap torusTheta.toLinkGraph torusLoops.toLinkGraph where
  onVertex _ := ()
  onEdge := ![[0], [1], [], [2], [3], []]
  isEdgePath_onEdge i := by fin_cases i <;> simp [Graph.IsEdgePath]
  onEdge_reverse := by decide

/-- A circle with two vertices on the sphere: the links `0` and `1` run along it in one direction,
the links `2` and `3` in the other one. -/
def sphereCircle : FatGraph (Fin 2) (Fin 4) where
  reverse i := i + 2
  reverse_reverse := by decide
  reverse_ne := by decide
  target := ![1, 0, 0, 1]
  next := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := by simp
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- The subdivision of a loop on the sphere into two edges. -/
def loopSubdivision : GraphMap sphereLoop.toLinkGraph sphereCircle.toLinkGraph where
  onVertex _ := 0
  onEdge b := bif b then [0, 1] else [3, 2]
  isEdgePath_onEdge b := by cases b <;> exact ⟨rfl, rfl, rfl⟩
  onEdge_reverse := by decide

/-- A triangle on the sphere: the links `0`, `1`, `2` run around it in one direction, and their
reversals `3`, `4`, `5` in the other one. -/
def sphereTriangle : FatGraph (Fin 3) (Fin 6) where
  reverse i := i + 3
  reverse_reverse := by decide
  reverse_ne := by decide
  target := ![1, 2, 0, 0, 1, 2]
  next := ⟨![4, 5, 3, 2, 0, 1], ![4, 5, 3, 2, 0, 1], by decide, by decide⟩
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := by simp
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- The map from the triangle to a loop on the sphere that contracts two of the three edges. -/
def triangleCollapse : GraphMap sphereTriangle.toLinkGraph sphereLoop.toLinkGraph where
  onVertex _ := ()
  onEdge := ![[true], [], [], [false], [], []]
  isEdgePath_onEdge i := by fin_cases i <;> simp [Graph.IsEdgePath]
  onEdge_reverse := by decide

/-- A loop and a vertex apart from it, on two spheres: the loop has the vertex `true`. -/
def sphereLoopAndPoint : FatGraph Bool Bool where
  reverse := not
  reverse_reverse := by decide
  reverse_ne := by decide
  target _ := true
  next := Equiv.swap false true
  target_next := by decide
  sameCycle := by decide
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := by simp
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- The map that subdivides the loop and takes the vertex apart from it to the new vertex of the
loop. -/
def loopAndPointMap : GraphMap sphereLoopAndPoint.toLinkGraph sphereCircle.toLinkGraph where
  onVertex b := bif b then 0 else 1
  onEdge b := bif b then [0, 1] else [3, 2]
  isEdgePath_onEdge b := by cases b <;> exact ⟨rfl, rfl, rfl⟩
  onEdge_reverse := by decide

/-- The fat graph with the vertices `V` and without links. -/
def points (V : Type*) [Finite V] : FatGraph V Empty where
  reverse := id
  reverse_reverse i := i.elim
  reverse_ne i := i.elim
  target i := i.elim
  next := 1
  target_next i := i.elim
  sameCycle i := i.elim
  finite_links := inferInstance
  finite_vertices := inferInstance
  marked := ∅
  marked_face _ := by simp
  markedVertices := ∅
  target_ne_markedVertices _ _ := False.elim

/-- The map of a graph to a graph without links that sends everything to the vertex `w`. -/
def toPoint {V L W : Type*} [Finite W] (Γ : LinkGraph V L) (w : W) :
    GraphMap Γ (points W).toLinkGraph where
  onVertex _ := w
  onEdge _ := []
  isEdgePath_onEdge _ := rfl
  onEdge_reverse _ := rfl

/-- The self-map of the two loops `a` and `b` on the torus that takes `a` to `a` and `b` to `a b`, a
twist along `a`. -/
def torusTwist : GraphMap torusLoops.toLinkGraph torusLoops.toLinkGraph where
  onVertex x := x
  onEdge := ![[0], [0, 1], [2], [3, 2]]
  isEdgePath_onEdge i := by fin_cases i <;> simp [Graph.IsEdgePath]
  onEdge_reverse := by decide

/-- The loop on the sphere has different faces on its two sides. -/
theorem faceOf_sphereLoop_ne :
    FatGraph.faceOf sphereLoop true ≠ FatGraph.faceOf sphereLoop false := by
  intro h
  have h1 : sphereLoop.facePerm.SameCycle true false :=
    Quotient.exact (s := Equiv.Perm.SameCycle.setoid sphereLoop.facePerm) (Sum.inl_injective h)
  have h2 : sphereLoop.facePerm = 1 := by decide
  rw [h2] at h1
  exact absurd (Equiv.Perm.sameCycle_one.1 h1) (by decide)

/-- All links of the two loops on the torus bound one face. -/
theorem faceOf_torusLoops (i j : Fin 4) :
    FatGraph.faceOf torusLoops i = FatGraph.faceOf torusLoops j :=
  congrArg Sum.inl (Quotient.sound (s := Equiv.Perm.SameCycle.setoid torusLoops.facePerm)
    ((by decide : ∀ i j : Fin 4, torusLoops.facePerm.SameCycle i j) i j))

/-- In a finite graph with one vertex every chain is a cycle. -/
theorem mem_cycles_of_unit {L R : Type*} [Finite L] [CommRing R] {Γ : LinkGraph Unit L}
    {c : L → R} : c ∈ cycles R Γ ↔ ∀ e, c (Γ.reverse e) = -c e := by
  refine ⟨fun h => (mem_cycles.1 h).1.2, fun h => mem_cycles.2 ⟨⟨Set.toFinite _, h⟩, fun x => ?_⟩⟩
  have := Fintype.ofFinite L
  rw [finsum_congr fun e => finsum_eq_if, finsum_eq_sum_of_fintype]
  refine Finset.sum_involution (fun e _ => Γ.reverse e) (fun e _ => ?_)
    (fun e _ _ => Γ.reverse_ne e) (fun _ _ => Finset.mem_univ _) fun e _ => Γ.reverse_reverse e
  rw [if_pos (Subsingleton.elim _ _), if_pos (Subsingleton.elim _ _), h, add_neg_cancel]

/-- A cycle of the two loops on the torus is given by its values on the loops. -/
def torusCycles (R : Type*) [CommRing R] :
    cycles R torusLoops.toLinkGraph ≃ₗ[R] Fin 2 → R where
  toFun c := ![c.1 0, c.1 1]
  invFun a := ⟨![a 0, a 1, -a 0, -a 1], mem_cycles_of_unit.2 fun e => by
    fin_cases e <;> simp [torusLoops]⟩
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> rfl
  left_inv c := Subtype.ext (funext fun e => by
    have h := mem_cycles_of_unit.1 c.2
    fin_cases e
    exacts [rfl, rfl, (h 0).symm, (h 1).symm])
  right_inv _ := by ext i; fin_cases i <;> rfl

/-- A chain of a rose is given by its values on the petals. -/
def roseChains (R : Type*) [CommRing R] (ι : Type*) [Finite ι] :
    chains R (Graph.rose ι) ≃ₗ[R] ι → R where
  toFun c i := c.1 (i, true)
  invFun a := ⟨fun e => if e.2 then a e.1 else -a e.1, Set.toFinite _, fun ⟨i, b⟩ => by
    cases b <;> simp [Graph.rose]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv c := Subtype.ext (funext fun ⟨i, b⟩ => by
    cases b
    · exact (c.2.2 (i, true)).symm
    · rfl)
  right_inv _ := rfl

/-- The trace of an endomorphism of the chains of a rose is the sum of the coefficients of the
petals in their images. -/
theorem trace_chains_rose {R : Type*} [CommRing R] {ι : Type*} [Fintype ι]
    (g : chains R (Graph.rose ι) →ₗ[R] chains R (Graph.rose ι)) :
    LinearMap.trace R (chains R (Graph.rose ι)) g =
      ∑ i, (g (pathChain R (Graph.rose ι) [(i, true)])).1 (i, true) := by
  classical
  rw [← LinearMap.trace_conj' g (roseChains R ι),
    LinearMap.trace_eq_matrix_trace R (Pi.basisFun R ι), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (roseChains R ι).symm (Pi.single i 1) = pathChain R (Graph.rose ι) [(i, true)] := by
    refine (LinearEquiv.symm_apply_eq _).2 (funext fun j => ?_)
    change _ = (pathChain R (Graph.rose ι) [(i, true)]).1 (j, true)
    rw [pathChain_apply]
    by_cases hij : i = j <;> simp [Graph.rose, hij, Ne.symm]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Pi.basisFun_apply, ← h]
  rfl

end Published2.GraphHomology
