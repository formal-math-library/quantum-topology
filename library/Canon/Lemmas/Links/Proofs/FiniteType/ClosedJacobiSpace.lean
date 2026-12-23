/-
The two spaces of closed Jacobi diagrams agree.
-/
import Canon.Lemmas.SharedLemmasB.JacobiReading.TangleSpaces
import Canon.Lemmas.Jacobi.PBW.FuseNatural
import Canon.Lemmas.Links.Proofs.FiniteType.JacobiTangle
import Canon.Other.Proofs.FiniteType.Jacobi.Product

/-!
# The two spaces of closed Jacobi diagrams

`Canon.FiniteType.ClosedJacobiSpace` is spanned by the diagrams on a skeleton with numbered
vertices, modulo isomorphism, AS, IHX and STU.  `ClosedJacobiSpace` is spanned by the diagrams on a
circle with named half-edges, modulo isomorphism and STU alone, from which AS and IHX follow.  For
the circle they are the same space, and so are the two spaces of diagrams on any skeleton.

## Main definitions

* `Published.Links.JacobiSpace.HasSameEdges`: a diagram with numbered vertices and one with named
  half-edges are the same.
* `Published.Links.JacobiSpace.skeletonSpaceEquiv`: the equivalence of the spaces of diagrams on a
  skeleton.

## Main results

* `Published.Links.JacobiSpace.existsUnique_hasSameEdges`: each diagram with numbered vertices is
  the same as exactly one diagram with named half-edges.
* `Published.Links.JacobiSpace.exists_closedJacobiSpace_equiv`: the two spaces of diagrams on a
  circle agree.
-/

noncomputable section

namespace Published.Links.JacobiSpace

open Canon.FiniteType Canon.FiniteType.JacobiDiagram
open Jacobi (SiteKind skeletonKinds TangleSpace)
open FurtherNotions.Stu (IsStuInvariant val)

variable {X : Skeleton} (R : Type*) [CommRing R]

/-- The class of a diagram depends on its equivalence class and satisfies the STU relations. -/
theorem isStuInvariant_of : IsStuInvariant (skeletonKinds (Sum.isLeft : X.Component → Bool))
    (TangleSpace.of R (skeletonKinds Sum.isLeft)) where
  equivalent := fun ⟨f, g, r, h, hl⟩ => TangleSpace.of_eq_of_turnMap f g r h hl
  stu D {s} _ _ _ _ hpq hl := TangleSpace.of_stu D hpq (by cases s <;> simp [skeletonKinds]) hl

open Classical in
/-- The class of a diagram with numbered vertices among the diagrams with lists of legs, zero if the
diagram has a closed component. -/
def tangleClass (D : Canon.FiniteType.JacobiDiagram X Empty) :
    TangleSpace R (skeletonKinds (Sum.isLeft : X.Component → Bool)) :=
  if h : D.HasNoClosedComponent then .of R _ (tangle D h) else 0

variable {R}

theorem tangleClass_of {D : Canon.FiniteType.JacobiDiagram X Empty} (h : D.HasNoClosedComponent) :
    tangleClass R D = .of R _ (tangle D h) :=
  dif_pos h

theorem tangleClass_of_not {D : Canon.FiniteType.JacobiDiagram X Empty}
    (h : ¬D.HasNoClosedComponent) : tangleClass R D = 0 :=
  dif_neg h

/-- The value with a graph that has a component without legs is zero. -/
theorem val_of_not_legLinked {S : Type} {M : Type*} [AddCommGroup M]
    (f : Jacobi.TangleDiagram S → M) (T : Jacobi.TangleDiagram S) {G : Jacobi.Diagram T.V T.L}
    (h : ¬G.LegLinked) : val f T G = 0 :=
  dif_neg h

/-- The class of a diagram with moved ends is the value on the moved graph. -/
theorem tangleClass_rewire {D : Canon.FiniteType.JacobiDiagram X Empty}
    (h : D.HasNoClosedComponent) (g : Equiv.Perm D.Ends) :
    tangleClass R (D.rewire g) =
      val (TangleSpace.of R (skeletonKinds Sum.isLeft)) (tangle D h) ((graph D).conj g) := by
  by_cases hg : (D.rewire g).HasNoClosedComponent
  · exact (tangleClass_of hg).trans (FurtherNotions.Stu.val_of_legLinked _ (tangle D h)
      (G := graph (D.rewire g)) ((legLinked_graph_iff (D.rewire g)).2 hg)).symm
  · exact (tangleClass_of_not hg).trans (val_of_not_legLinked _ (tangle D h)
      (G := graph (D.rewire g)) ((legLinked_graph_iff (D.rewire g)).not.2 hg)).symm

/-- The value on the graph of a diagram is the class of the diagram. -/
theorem val_graph {D : Canon.FiniteType.JacobiDiagram X Empty} (h : D.HasNoClosedComponent) :
    val (TangleSpace.of R (skeletonKinds Sum.isLeft)) (tangle D h) (graph D) = tangleClass R D :=
  (FurtherNotions.Stu.val_graph _ (tangle D h)).trans (tangleClass_of h).symm

section Ihx

open SharedLemmasB.JacobiReading.IsAlternating

variable {S : Type} {M : Type*} {κ : S → SiteKind} [AddCommGroup M]
  {f : Jacobi.TangleDiagram S → M}

/-- The relation IHX for an edge between any slots of two vertices. -/
theorem val_add_val_add_val (hf : IsStuInvariant κ f) (T : Jacobi.TangleDiagram S) {u w : T.V}
    (huw : u ≠ w) {i j : Fin 3} (h : T.graph.pair (.inl (u, i)) = .inl (w, j))
    {c : Equiv.Perm (Jacobi.HalfEdge T.V T.L)}
    (hc : c = Equiv.swap (.inl (u, i + 1)) (.inl (u, i + 2)) *
      Equiv.swap (.inl (u, i + 2)) (.inl (w, j + 1))) :
    val f T T.graph + val f T (T.graph.conj c) + val f T (T.graph.conj (c * c)) = 0 := by
  let r : T.V → Fin 3 := fun v => if v = u then -i else if v = w then -j else 0
  let t : Equiv.Perm (Jacobi.HalfEdge T.V T.L) :=
    FurtherNotions.Stu.turnEquiv (Equiv.refl _) (Equiv.refl _) r
  have hu (k : Fin 3) : t (.inl (u, i + k)) = .inl (u, k) :=
    congrArg (fun l => Sum.inl (u, l)) (by simp [r])
  have hw (k : Fin 3) : t (.inl (w, j + k)) = .inl (w, k) :=
    congrArg (fun l => Sum.inl (w, l)) (by simp [r, huw.symm])
  have hP : t * c = ihxPerm u w * t := by
    have h₁ := Equiv.mul_swap_eq_swap_mul t (.inl (u, i + 1)) (.inl (u, i + 2))
    have h₂ := Equiv.mul_swap_eq_swap_mul t (.inl (u, i + 2)) (.inl (w, j + 1))
    rw [hu, hu] at h₁
    rw [hu, hw] at h₂
    rw [hc, ← mul_assoc, h₁, mul_assoc, h₂, ← mul_assoc]
    rfl
  have hG : (T.graph.conj t).LegLinked := FurtherNotions.Stu.legLinked_map T.linked_leg _ _ _
  have hG' : (T.graph.conj t).pair (.inl (u, 0)) = .inl (w, 0) := by
    rw [← hu 0, ← hw 0, Jacobi.Diagram.map_pair_apply, add_zero, add_zero, h]
  have ht (G : Jacobi.Diagram T.V T.L) : val f T (G.conj t) = val f T G := hf.val_turn T G _ r
  have halt : SharedLemmasB.JacobiReading.IsAlternating (val f T) :=
    fun G v _ _ hij => hf.val_swap_slots T G v hij
  have hV (G : Jacobi.Diagram T.V T.L) (e : Equiv.Perm T.V) :
      val f T (G.conj (Jacobi.Diagram.vertexEquiv T.L e)) = val f T G := by
    refine Eq.trans (congrArg (fun σ => val f T (G.conj σ)) (Equiv.ext fun x => ?_))
      (hf.val_turn T G e fun _ => 0)
    exact (Jacobi.TangleDiagram.turnMap_zero _ _ x).symm
  have key : val f T (T.graph.conj t) =
      val f T ((T.graph.conj t).conj (Equiv.swap (.inl (u, 2)) (.inl (w, 1)))) +
        val f T ((T.graph.conj t).conj (Equiv.swap (.inl (u, 2)) (.inl (w, 2)))) :=
    hf.ihx (FurtherNotions.Stu.withGraph T _ hG) huw hG'
  have h₁ := halt.conj_ihxPerm (T.graph.conj t) u w
  have h₂ := halt.conj_ihxPerm_sq hV (T.graph.conj t) huw hG'
  rw [← ht T.graph, ← ht (T.graph.conj c), ← ht (T.graph.conj (c * c)), ← Jacobi.Diagram.conj_mul,
    ← Jacobi.Diagram.conj_mul, ← mul_assoc, hP, mul_assoc, hP, Jacobi.Diagram.conj_mul,
    Jacobi.Diagram.conj_mul, Jacobi.Diagram.conj_mul, h₁, h₂, key]
  abel

end Ihx

/-- The relations between diagrams with numbered vertices hold between the classes of the diagrams
with lists of legs. -/
theorem tangleClass_relation {r : Canon.FiniteType.JacobiDiagram X Empty →₀ R}
    (hr : r ∈ jacobiRelations R) : Finsupp.linearCombination R (tangleClass R) r = 0 := by
  rcases hr with ((⟨D, D', ⟨e⟩, rfl⟩ | ⟨D, w, rfl⟩) | ⟨D, u, i, w, j, huw, h, rfl⟩) |
      ⟨T, x, p, hp, rfl⟩ <;>
    simp only [map_add, map_sub, Finsupp.linearCombination_single, one_smul]
  · by_cases hD : D.HasNoClosedComponent
    · have hD' := e.hasNoClosedComponent_iff.2 hD
      rw [tangleClass_of hD, tangleClass_of hD', sub_eq_zero]
      exact ((isStuInvariant_of R).equivalent ((equivalentAt_tangle_iff hD hD').2 ⟨e⟩)).symm
    · rw [tangleClass_of_not hD, tangleClass_of_not (mt e.hasNoClosedComponent_iff.1 hD), sub_zero]
  · by_cases hD : D.HasNoClosedComponent
    · rw [← val_graph hD, flipVertex, tangleClass_rewire hD]
      exact (congrArg (_ + ·) ((isStuInvariant_of R).val_swap_slots (tangle D hD) (graph D) w
        (i := 1) (j := 2) (by decide))).trans (add_neg_cancel _)
    · rw [tangleClass_of_not hD, tangleClass_of_not (mt (D.hasNoClosedComponent_flipVertex w).1 hD),
        add_zero]
  · have h₁ := D.hasNoClosedComponent_ihxCycle_pow huw h 1
    have h₂ := D.hasNoClosedComponent_ihxCycle_pow huw h 2
    rw [pow_one] at h₁
    rw [pow_two] at h₂
    by_cases hD : D.HasNoClosedComponent
    · rw [← val_graph hD, tangleClass_rewire hD, tangleClass_rewire hD]
      exact val_add_val_add_val (isStuInvariant_of R) (tangle D hD) huw h rfl
    · rw [tangleClass_of_not hD, tangleClass_of_not (mt h₁.1 hD), tangleClass_of_not (mt h₂.1 hD),
        add_zero, add_zero]
  · have hs := T.hasNoClosedComponent_swapPoints x p hp
    have hm := T.hasNoClosedComponent_mergePoints x p hp
    by_cases hT : T.HasNoClosedComponent
    · obtain ⟨l₁, l₂, hl⟩ := exists_legs_eq hT hp
      rw [tangleClass_of hT, tangleClass_of (hs.2 hT), tangleClass_of (hm.2 hT),
        TangleSpace.of_iso (iso_mergePoints _ hT hp _),
        TangleSpace.of_iso (iso_swapPoints _ hT hp _),
        (isStuInvariant_of R).stu (tangle T hT) (legAt_ne T hT hp) hl]
      abel
    · rw [tangleClass_of_not hT, tangleClass_of_not (mt hs.1 hT), tangleClass_of_not (mt hm.1 hT),
        sub_zero, add_zero]

variable (R X) in
/-- The class of a diagram with numbered vertices goes to the class of the same diagram with lists
of legs. -/
def toTangle : Canon.FiniteType.ClosedJacobiSpace R X →ₗ[R]
    TangleSpace R (skeletonKinds (Sum.isLeft : X.Component → Bool)) :=
  JacobiModule.lift (fun D => tangleClass R D.1)
    (Canon.FiniteType.JacobiSpace.linearCombination_val_eq_zero fun _ => tangleClass_relation)

theorem toTangle_mk {D : Canon.FiniteType.JacobiDiagram X Empty} (h : D.HasNoClosedComponent) :
    toTangle X R (JacobiModule.mk D h) = TangleSpace.of R _ (tangle D h) :=
  (JacobiModule.lift_mk _ _ D h).trans (tangleClass_of h)

variable (R) in
/-- The class of a diagram with lists of legs among the diagrams with numbered vertices. -/
def numberedClass (T : Jacobi.TangleDiagram X.Component) : Canon.FiniteType.ClosedJacobiSpace R X :=
  JacobiModule.mk (exists_tangle T).choose (exists_tangle T).choose_spec.choose

theorem numberedClass_eq {D : Canon.FiniteType.JacobiDiagram X Empty} (h : D.HasNoClosedComponent)
    {T : Jacobi.TangleDiagram X.Component}
    (hT : Jacobi.TangleDiagram.EquivalentAt (skeletonKinds Sum.isLeft) (tangle D h) T) :
    numberedClass R T = JacobiModule.mk D h := by
  obtain ⟨f, g, hf, hg⟩ := (exists_tangle T).choose_spec.choose_spec
  obtain ⟨e⟩ := (equivalentAt_tangle_iff _ _).1 (.trans
    (FurtherNotions.Stu.equivalentAt_of_iso ⟨f, g, hf, fun x => .of_eq _ (hg x)⟩) hT.symm)
  exact JacobiModule.mk_eq_of_iso _ _ e

/-- An identification of two diagrams gives one of the diagrams in which corresponding legs are
exchanged. -/
theorem iso_permLegs_of_iso {S : Type} {κ : S → SiteKind} {T T' : Jacobi.TangleDiagram S}
    (f : T.V ≃ T'.V) (g : T.L ≃ T'.L)
    (h : T'.graph = T.graph.map (Jacobi.TangleDiagram.halfEdgeEquiv f g))
    (hl : ∀ s, (κ s).SameLegs (T'.legs s) ((T.legs s).map g)) (p q : T.L) :
    Jacobi.TangleDiagram.Iso κ (T.permLegs (Equiv.swap p q))
      (T'.permLegs (Equiv.swap (g p) (g q))) := by
  refine ⟨f, g, h, fun s => ((hl s).map (Equiv.swap (g p) (g q))).trans (.of_eq _ ?_)⟩
  change _ = ((T.legs s).map (Equiv.swap p q)).map g
  rw [List.map_map, List.map_map]
  exact List.map_congr_left fun a _ => g.injective.swap_apply p q a

variable (X R) in
/-- The class among the diagrams with numbered vertices depends on the equivalence class and
satisfies the STU relations. -/
theorem isStuInvariant_numberedClass :
    IsStuInvariant (skeletonKinds (Sum.isLeft : X.Component → Bool)) (numberedClass R) where
  equivalent {T T'} e := by
    obtain ⟨D, h, f, g, hf, hg⟩ := exists_tangle T
    have hT := FurtherNotions.Stu.equivalentAt_of_iso (κ := skeletonKinds Sum.isLeft)
      ⟨f, g, hf, fun x => .of_eq _ (hg x)⟩
    rw [numberedClass_eq h hT, numberedClass_eq h (hT.trans e)]
  stu T s l₁ l₂ p q hpq hl := by
    obtain ⟨D, h, f, g, hf, hg⟩ := exists_tangle T
    have hg' (x) : (skeletonKinds Sum.isLeft x).SameLegs (T.legs x) (((tangle D h).legs x).map g) :=
      .of_eq _ (hg x)
    have e := (hg s).symm.trans hl
    have hn : l₁.length + 1 < D.numPoints s := by
      have := congrArg List.length e
      simp [tangle] at this
      omega
    have hp : g (legAt D h s ⟨l₁.length, by omega⟩) = p := by
      have := List.getElem_of_eq e (i := l₁.length) (by simp [tangle]; omega)
      simpa [tangle, legAt] using this
    have hq : g (legAt D h s ⟨l₁.length + 1, hn⟩) = q := by
      have := List.getElem_of_eq e (i := l₁.length + 1) (by simp [tangle]; omega)
      simpa [tangle, legAt] using this
    subst hp hq
    have hm := (D.hasNoClosedComponent_mergePoints s l₁.length hn).2 h
    have hs := (D.hasNoClosedComponent_swapPoints s l₁.length hn).2 h
    rw [numberedClass_eq h (FurtherNotions.Stu.equivalentAt_of_iso ⟨f, g, hf, hg'⟩),
      numberedClass_eq hm (FurtherNotions.Stu.equivalentAt_of_iso (.trans
        (iso_mergePoints _ h hn hm).symm
        (Jacobi.TangleDiagram.iso_fuse_of_iso f g hf hg' (legAt_ne D h hn)))),
      numberedClass_eq hs (FurtherNotions.Stu.equivalentAt_of_iso (.trans
        (iso_swapPoints _ h hn hs).symm (iso_permLegs_of_iso f g hf hg' _ _)))]
    have := Canon.FiniteType.JacobiSpace.cls_stu (R := R) D s l₁.length hn
    rwa [Canon.FiniteType.JacobiSpace.cls_of h, Canon.FiniteType.JacobiSpace.cls_of hm,
      Canon.FiniteType.JacobiSpace.cls_of hs] at this

variable (X R) in
/-- The class of a diagram with lists of legs goes to its class among the diagrams with numbered
vertices. -/
def ofTangle : TangleSpace R (skeletonKinds (Sum.isLeft : X.Component → Bool)) →ₗ[R]
    Canon.FiniteType.ClosedJacobiSpace R X :=
  Submodule.liftQ _ (Finsupp.linearCombination R (numberedClass R)) (by
    rw [← FurtherNotions.Stu.span_stuRelators, Submodule.span_le]
    have h := isStuInvariant_numberedClass X R
    rintro _ (⟨T, T', e, rfl⟩ | ⟨T, s, l₁, l₂, p, q, hpq, hl, rfl⟩) <;>
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_add, map_sub,
        Finsupp.linearCombination_single, one_smul]
    · rw [Jacobi.TangleDiagram.Equivalent, ← FurtherNotions.Stu.skeletonKinds_eq] at e
      rw [h.equivalent e, sub_self]
    · rw [h.stu T hpq hl]
      abel)

theorem ofTangle_of (T : Jacobi.TangleDiagram X.Component) :
    ofTangle X R (TangleSpace.of R _ T) = numberedClass R T :=
  (Submodule.liftQ_apply _ _ _).trans
    ((Finsupp.linearCombination_single ..).trans (one_smul _ _))

variable (X R) in
/-- The diagrams with numbered vertices and those with lists of legs span the same space. -/
def tangleEquiv : Canon.FiniteType.ClosedJacobiSpace R X ≃ₗ[R]
    TangleSpace R (skeletonKinds (Sum.isLeft : X.Component → Bool)) :=
  .ofLinearMap (toTangle X R) (ofTangle X R)
    (TangleSpace.hom_ext fun T => by
      obtain ⟨D, h, f, g, hf, hg⟩ := exists_tangle T
      have e : Jacobi.TangleDiagram.Iso (skeletonKinds Sum.isLeft) (tangle D h) T :=
        ⟨f, g, hf, fun x => .of_eq _ (hg x)⟩
      rw [LinearMap.comp_apply, ofTangle_of, numberedClass_eq h
        (FurtherNotions.Stu.equivalentAt_of_iso e), toTangle_mk, ← TangleSpace.of_iso e]
      rfl)
    (JacobiModule.linearMap_ext fun D h => by
      rw [LinearMap.comp_apply, toTangle_mk, ofTangle_of, numberedClass_eq h (.refl _ _)]
      rfl)

section Skeleton

open SharedLemmasB.JacobiReading

variable {Y : TangleSkeleton}

/-- The half-edge at an end of an edge: the vertices, and the points on each component of the
skeleton, keep their numbers. -/
def halfEdge (D : Canon.FiniteType.JacobiDiagram ⟨Y.circles, Y.arcs⟩ Empty) :
    D.Ends → JacobiDiagram.HalfEdge Y Empty
  | .inl (w, i) => .inner w i
  | .inr (.inl ⟨x, p⟩) => .foot x p
  | .inr (.inr j) => (D.colour j).elim

/-- A diagram with numbered vertices and one with named half-edges are the same: they have the same
edges when the vertices, and the points on each component of the skeleton, correspond by their
numbers. -/
structure HasSameEdges (D : Canon.FiniteType.JacobiDiagram ⟨Y.circles, Y.arcs⟩ Empty)
    (D' : JacobiDiagram Y Empty) : Prop where
  mem_ends : ∀ e, e ∈ D'.ends ↔ ∃ a, halfEdge D a = e
  pair : ∀ a, D'.pair (halfEdge D a) = halfEdge D (D.mate a)

variable {D : Canon.FiniteType.JacobiDiagram ⟨Y.circles, Y.arcs⟩ Empty}

theorem isStraight_halfEdge (h : D.HasNoClosedComponent) :
    IsStraight ((tangle D h).toSupport.based Empty) (halfEdge D) where
  injective := by
    rintro (⟨w, i⟩ | ⟨x, p⟩ | j) (⟨w', i'⟩ | ⟨x', p'⟩ | j') hab
    · obtain ⟨hw, rfl⟩ := JacobiDiagram.HalfEdge.inner.inj hab
      rw [Fin.ext hw]
    · exact nomatch hab
    · exact (D.colour j').elim
    · exact nomatch hab
    · obtain ⟨rfl, hp⟩ := JacobiDiagram.HalfEdge.foot.inj hab
      rw [Fin.ext hp]
    · exact (D.colour j').elim
    all_goals exact (D.colour j).elim
  vertex v := ⟨Fin.val (n := D.numVertices) v, fun _ => rfl⟩
  leg s := by
    obtain x | ⟨⟨⟩⟩ := s
    refine ⟨position (l := D.numLegs), fun a ha => ?_, ?_⟩
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
      rfl
    · exact List.pairwise_map.2 (List.pairwise_map.2 (List.pairwise_lt_finRange _))

/-- Every diagram with numbered vertices is the same as exactly one with named half-edges. -/
theorem existsUnique_hasSameEdges (h : D.HasNoClosedComponent) :
    ∃! D' : JacobiDiagram Y Empty, HasSameEdges D D' := by
  obtain ⟨D', h₁, h₂⟩ := (isStraight_halfEdge h).isPlacement.existsUnique_isReading
  exact ⟨D', ⟨h₁.mem_ends, h₁.pair⟩, fun E hE => h₂ E ⟨hE.mem_ends, hE.pair⟩⟩

theorem HasSameEdges.reads {D' : JacobiDiagram Y Empty} (h : D.HasNoClosedComponent)
    (hD : HasSameEdges D D') : Reads D' ((tangle D h).toSupport.based Empty) :=
  ⟨_, (isStraight_halfEdge h).isPlacement, hD.mem_ends, hD.pair⟩

theorem HasSameEdges.isBoundaryConnected {D' : JacobiDiagram Y Empty} (h : D.HasNoClosedComponent)
    (hD : HasSameEdges D D') : D'.IsBoundaryConnected :=
  (hD.reads h).isBoundaryConnected

variable (R Y) in
/-- **The two spaces of Jacobi diagrams on a skeleton.**  The diagrams with numbered vertices and
those with named half-edges span the same space. -/
def skeletonSpaceEquiv :
    Canon.FiniteType.ClosedJacobiSpace R ⟨Y.circles, Y.arcs⟩ ≃ₗ[R] TangleJacobiSpace R Y :=
  (tangleEquiv ⟨Y.circles, Y.arcs⟩ R).trans (skeletonEquiv Y R)

/-- The class of a diagram goes to the class of the same diagram. -/
theorem skeletonSpaceEquiv_mk (h : D.HasNoClosedComponent) {D' : TangleJacobiDiagram Y}
    (hD : HasSameEdges D D'.1) :
    skeletonSpaceEquiv R Y (JacobiModule.mk D h) = Submodule.Quotient.mk (Finsupp.single D' 1) :=
  (congrArg (skeletonEquiv Y R) (toTangle_mk h)).trans (skeletonEquiv_of (hD.reads h))

end Skeleton

variable (R) in
/-- **The space of closed Jacobi diagrams.**  For the circle, `Canon.FiniteType.ClosedJacobiSpace`
is `ClosedJacobiSpace`: a linear equivalence carries the class of each diagram to the class of the
same diagram. -/
theorem exists_closedJacobiSpace_equiv :
    ∃ e : Canon.FiniteType.ClosedJacobiSpace R .circle ≃ₗ[R] ClosedJacobiSpace R,
      ∀ (D : Canon.FiniteType.JacobiDiagram .circle Empty) (h : D.HasNoClosedComponent),
        ∃ D' : NamedChineseCharacterDiagram, HasSameEdges D D'.1 ∧
          e (JacobiModule.mk D h) = ClosedJacobiSpace.mk R D' := by
  refine ⟨skeletonSpaceEquiv R ((TangleSkeleton.twist 0).withCircles 1), fun D h => ?_⟩
  obtain ⟨D', hD, -⟩ := existsUnique_hasSameEdges (Y := (TangleSkeleton.twist 0).withCircles 1) h
  exact ⟨⟨D', hD.isBoundaryConnected h⟩, hD, skeletonSpaceEquiv_mk h hD⟩

end Published.Links.JacobiSpace
