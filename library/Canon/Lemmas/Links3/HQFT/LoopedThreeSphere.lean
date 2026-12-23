/-
The constant map of the 3-sphere with loops at the vertices.
-/
import Canon.DefectTQFT.HQFT.TuraevViro
import Canon.Lemmas.DefectTQFT.HQFT.SphereCobordism
import Canon.Lemmas.Links3.HQFT.LoopedSphere
import Canon.Published3.HQFT.Trivialization

/-!
# The constant map of the 3-sphere with loops at the vertices

The 3-sphere, triangulated as the boundary of the 4-simplex, is a cobordism between empty surfaces.
Its constant map to a point of the circle, with the loop at the vertex `v` that runs `v` times round
the circle, gives the edges the differences of the numbers of their vertices as holonomies.

* `Published3.LoopedSphere.threeSphere x`: the triangulated sphere, as a cobordism.
* `Published3.LoopedSphere.incoming x`, `Published3.LoopedSphere.outgoing x`: its ends.
* `Published3.LoopedSphere.constSystem c`: the holonomies of the constant map for loops `c` at the
  vertices.
* `Published3.LoopedSphere.isCharacteristicSystem_constSystem`: they are a characteristic system.
* `Published3.LoopedSphere.circleEquiv_constSystem`: their values for the loops above.
-/

namespace Published3.LoopedSphere

open DefectTQFT Winding

/-- The 3-sphere with the boundary of the 4-simplex, between the empty triangulations. -/
noncomputable def threeSphere {X : Type*} [TopologicalSpace X] (x : X) :
    CobordismTriangulation (SphereCobordism.xCobordism x) SphereCobordism.emptyTriangulation
      SphereCobordism.emptyTriangulation where
  T := SphereCobordism.triangulation
  sign := SphereCobordism.sign
  isFundamentalCycle := SphereCobordism.isFundamentalCycle x
  ι₀ := Fin.elim0
  ι₁ := Fin.elim0
  isSubtriangulation₀ := ⟨fun a => a.elim0, fun a => a.elim0,
    fun s hs => absurd hs (Set.notMem_empty s),
    fun y => isEmptyElim (SphereCobordism.emptyTriangulation.toHomeomorph y)⟩
  isSubtriangulation₁ := ⟨fun a => a.elim0, fun a => a.elim0,
    fun s hs => absurd hs (Set.notMem_empty s),
    fun y => isEmptyElim (SphereCobordism.emptyTriangulation.toHomeomorph y)⟩

/-- The empty incoming surface with its trivialization. -/
noncomputable def incoming {X : Type*} [TopologicalSpace X] (x : X) :
    XTrivialization (SphereCobordism.xCobordism x).xBase₀ where
  T := SphereCobordism.emptyTriangulation
  isOfClass := SphereCobordism.isOfClass_emptyTriangulation
  basepoints_subset p := isEmptyElim (α := SphereCobordism.emptySurface.M) p
  system e := e.1.1.elim0
  isCharacteristicSystem := ⟨_, .refl _, fun v => v.elim0, fun e => e.1.1.elim0⟩

/-- The empty outgoing surface with its trivialization. -/
noncomputable def outgoing {X : Type*} [TopologicalSpace X] (x : X) :
    XTrivialization (SphereCobordism.xCobordism x).xBase₁ where
  T := SphereCobordism.emptyTriangulation
  isOfClass := SphereCobordism.isOfClass_emptyTriangulation
  basepoints_subset p := isEmptyElim (α := SphereCobordism.emptySurface.M) p
  system e := e.1.1.elim0
  isCharacteristicSystem := ⟨_, .refl _, fun v => v.elim0, fun e => e.1.1.elim0⟩

/-- The holonomies of the edges for loops `c` at the vertices. -/
noncomputable def constSystem {X : Type*} [TopologicalSpace X] {x : X} (c : Fin 5 → Path x x) :
    SphereCobordism.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge →
      FundamentalGroup.Concat X x :=
  edgeHolonomy (MulEquiv.refl _) SphereCobordism.triangulation (ContinuousMap.const _ x) c

/-- These holonomies are a characteristic system of the constant map. -/
theorem isCharacteristicSystem_constSystem {X : Type*} [TopologicalSpace X] {x : X}
    (c : Fin 5 → Path x x) : IsCharacteristicSystem SphereCobordism.triangulation
      (SphereCobordism.xCobordism x).charMap (SphereCobordism.xCobordism x).basepoints
        (constSystem c) := by
  have h : (SphereCobordism.xCobordism x).basepoints = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hp => by
      rcases hp with ⟨p, -⟩ | ⟨p, -⟩
      · exact isEmptyElim (α := SphereCobordism.emptySurface.M) p
      · exact isEmptyElim (α := SphereCobordism.emptySurface.M) p
  rw [h]
  exact (VertexPaths.exists_hasEdgeHolonomy_iff _ _ _ (Set.empty_subset _) _).2
    ⟨c, fun v hv => hv.elim, rfl⟩

/-- The loop at the vertex `v` of the 3-sphere runs `v` times round the circle. -/
noncomputable def threeLoops (v : Fin SphereCobordism.triangulation.numVertices) :
    Path (Circle.exp 0) (Circle.exp 0) :=
  Circle.loop 0 (v : ℕ)

/-- The holonomy of the edge `i < j` is `j - i`. -/
theorem circleEquiv_constSystem
    (e : SphereCobordism.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge) :
    circleEquiv _ (constSystem threeLoops e) =
      Multiplicative.ofAdd ((e.1.2 : ℕ) - (e.1.1 : ℕ) : ℤ) := by
  have h : ∀ v, circleEquiv _ (FundamentalGroup.Concat.mk (threeLoops v)) =
      Multiplicative.ofAdd ((v : ℕ) : ℤ) := fun v => Circle.fundamentalGroupEquiv_loop 0 _
  refine (edgeHolonomy_const (circleEquiv _) SphereCobordism.triangulation threeLoops e).trans ?_
  rw [h, h, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]

end Published3.LoopedSphere
