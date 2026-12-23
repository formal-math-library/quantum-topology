/-
Insertion of a diagram with three fixed legs at a trivalent vertex in the two forms.
-/
import Canon.Lemmas.Jacobi.InsertAt
import Canon.Lemmas.Links2.Proofs.Vogel.Lambda

/-!
# Insertion at a trivalent vertex

`Canon.FiniteType.ThreePointSpace R` is the space of connected diagrams on three fixed points modulo
AS and IHX, and `Canon.FiniteType.insertion` puts its elements in the place of a trivalent vertex of
a diagram, which may have a skeleton and coloured legs.  In `Jacobi.Diagram.insertAt` the elements
are those of the space of all graphs with three named legs, and the diagram is a graph with named
legs.  The first space is the connected part of the second (`Jacobi.connSubmodule`), a diagram going
to the graph with the same vertices, edges and cyclic orders.  On graphs with named legs the two
insertions agree; in general the first one is the second one in the graph that is left when the
skeleton is forgotten, the skeleton being put back afterwards.

## Main definitions

* `Published2.Links.Vogel.threePointEquiv`: the isomorphism of the first space with the connected
  part of the second.
* `Published2.Links.Vogel.graph`: the graph of a diagram on a skeleton.
* `Published2.Links.Vogel.onSkeleton`: the map that puts the skeleton back.

## Main statements

* `Published2.Links.Vogel.isThreePointDiagram_iff`: the diagrams on three fixed points.
* `Published2.Links.Vogel.insertion_eq_legged_insertAt`: the insertions in a graph with named legs.
* `Published2.Links.Vogel.insertion_eq_onSkeleton_insertAt`: the insertions in any diagram.
-/

noncomputable section

namespace Published2.Links.Vogel

open Canon.FiniteType (JacobiDiagram JacobiModule LeggedGraph LeggedSpace Skeleton ThreePointSpace
  insertion)
open Canon.FiniteType.LeggedGraph (ofDiagram portEquiv rotateVertices)
open Jacobi (Diagram Space HalfEdge)

section ThreePoint

variable (P : JacobiDiagram (Skeleton.circles 0) (Fin 3))

/-- A diagram without skeleton is a connected diagram on three fixed points exactly when its
colours name its legs and the graph with these legs is connected. -/
theorem isThreePointDiagram_iff : P.IsThreePointDiagram ↔
    ∃ h : Function.Bijective P.colour, (Diagram.ofLegged (ofDiagram P h)).Connected :=
  ⟨fun h => ⟨h.2, (connected_ofLegged_ofDiagram_iff P h.2).2 h.1⟩,
    fun ⟨h, h'⟩ => ⟨(connected_ofLegged_ofDiagram_iff P h).1 h', h⟩⟩

/-- The space of connected diagrams on three fixed points modulo AS and IHX is the connected part
of the space of graphs with three named legs, by the map that keeps every diagram. -/
def threePointEquiv (R : Type) [CommRing R] :
    ThreePointSpace R ≃ₗ[R] Jacobi.connSubmodule R (Fin 3) :=
  (LinearEquiv.ofInjective (toSpace R) (toSpace_injective R)).trans
    (LinearEquiv.ofEq _ _ (range_toSpace R))

/-- The isomorphism is the inclusion of the connected diagrams in the space of all graphs. -/
theorem coe_threePointEquiv (R : Type) [CommRing R] (u : ThreePointSpace R) :
    (threePointEquiv R u : Space R (Fin 3)) = toSpace R u :=
  rfl

/-- The isomorphism carries the class of a diagram to the class of the same graph. -/
theorem coe_threePointEquiv_mk (R : Type) [CommRing R] (hP : P.IsThreePointDiagram) :
    (threePointEquiv R (JacobiModule.mk P hP) : Space R (Fin 3)) =
      Space.of R P.numVertices (Diagram.ofLegged (ofDiagram P hP.2)) :=
  toSpace_mk R P hP

variable {P}

/-- The leg at the point `i` of a connected diagram on three points is joined to the same end at a
vertex as in the graph with named legs. -/
theorem pair_inr (hP : P.IsThreePointDiagram) (i : Fin 3) :
    (Diagram.ofLegged (ofDiagram P hP.2)).pair (.inr i) = .inl (P.threePointEnd hP i) := by
  rw [Diagram.pair_eq_iff]
  refine Eq.trans ?_ (pair_ofDiagram P hP.2 (.inl (P.threePointEnd hP i))).symm
  rw [JacobiDiagram.mate_threePointEnd, LeggedGraph.portEquiv_legEnd,
    Fintype.rightInverse_bijInv hP.2 i]

/-- In a connected diagram on three points every leg is joined to a vertex. -/
theorem legsOnVertices (hP : P.IsThreePointDiagram) :
    (Diagram.ofLegged (ofDiagram P hP.2)).LegsOnVertices :=
  fun i => ⟨_, pair_inr hP i⟩

end ThreePoint

section Graph

variable {X : Skeleton} {C : Type*} (D : JacobiDiagram X C)

/-- The vertices of a diagram on the skeleton and its legs. -/
abbrev Outer : Type := (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs

/-- The graph of a diagram, the skeleton being forgotten: its vertices on the skeleton become
legs. -/
def graph : Diagram (Fin D.numVertices) (Outer D) where
  pair := D.mate_involutive.toPerm
  pair_pair := D.mate_mate
  pair_ne := D.mate_ne

/-- The diagram on the same skeleton, with the same vertices on it and the same legs as `D`, whose
graph is `G`. -/
def withGraph {n : ℕ} (G : Diagram (Fin n) (Outer D)) : JacobiDiagram X C where
  numVertices := n
  numPoints := D.numPoints
  numLegs := D.numLegs
  colour := D.colour
  mate := G.pair
  mate_involutive := G.pair_pair
  mate_ne := G.pair_ne

variable (v : Fin D.numVertices) {P : JacobiDiagram (Skeleton.circles 0) (Fin 3)}

/-- The vertices of the diagram with `v` replaced: those of the inserted diagram and those of `D`
other than `v`. -/
def insertVertexEquiv (hP : P.IsThreePointDiagram) :
    Fin P.numVertices ⊕ {u : Fin D.numVertices // u ≠ v} ≃ Fin (D.insert v P hP).numVertices :=
  Equiv.ofBijective (β := Fin (D.numVertices - 1 + P.numVertices))
    (Sum.elim (Fin.natAdd _) fun u => Fin.castAdd _ (D.keptVertex v u.1 u.2)) <| by
    let f : Fin P.numVertices ⊕ {u : Fin D.numVertices // u ≠ v} → D.InsertEnd v P :=
      Sum.elim (fun q => .inr (q, 0)) fun u =>
        .inl ⟨.inl (u.1, 0), fun i h => u.2 (congrArg Prod.fst (Sum.inl.inj h))⟩
    have hf : ∀ x y, f x = f y → x = y := by
      rintro (q | ⟨u, hu⟩) (q' | ⟨u', hu'⟩) h <;> simp_all [f]
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y h => hf x y ?_, ?_⟩
    · refine (D.insertEnd_bijective v P).1 ?_
      have key : ∀ x, D.insertEnd v P (f x) = .inl (Sum.elim (Fin.natAdd _)
          (fun u => Fin.castAdd _ (D.keptVertex v u.1 u.2)) x, 0) := by
        rintro (q | u) <;> rfl
      rw [key, key, h]
    · simp [Fintype.card_subtype_compl, add_comm]

/-- The half-edges of the graph with `v` replaced, as ends of edges of the diagram with `v`
replaced. -/
def toInsertEnd (P : JacobiDiagram (Skeleton.circles 0) (Fin 3)) :
    HalfEdge (Fin P.numVertices ⊕ {u : Fin D.numVertices // u ≠ v}) (Outer D) → D.InsertEnd v P
  | .inl (.inl q, i) => .inr (q, i)
  | .inl (.inr u, k) => .inl ⟨.inl (u.1, k), fun _ h => u.2 (congrArg Prod.fst (Sum.inl.inj h))⟩
  | .inr m => .inl ⟨.inr m, fun _ h => by cases h⟩

/-- The numbering of the ends after the replacement is that of the vertices. -/
theorem insertEnd_toInsertEnd (hP : P.IsThreePointDiagram)
    (x : HalfEdge (Fin P.numVertices ⊕ {u : Fin D.numVertices // u ≠ v}) (Outer D)) :
    D.insertEnd v P (toInsertEnd D v P x) =
      Diagram.vertexEquiv (Outer D) (insertVertexEquiv D v hP) x := by
  rcases x with ⟨q | u, i⟩ | m <;> rfl

/-- An edge of `D` that ends at `v` goes on to the same end of the inserted diagram. -/
theorem toInsertEnd_replaceVertexEnd (hP : P.IsThreePointDiagram)
    (x : HalfEdge (Fin P.numVertices ⊕ {u : Fin D.numVertices // u ≠ v}) (Outer D)) (a : D.Ends) :
    toInsertEnd D v P
        (Diagram.replaceVertexEnd v (Diagram.ofLegged (ofDiagram P hP.2)) x a) =
      D.replaceEnd v hP a := by
  rcases a with ⟨u, k⟩ | m
  · by_cases h : u = v
    · subst h
      rw [Diagram.replaceVertexEnd_self _ _ _ (pair_inr hP k), JacobiDiagram.replaceEnd,
        dif_pos rfl]
      rfl
    · rw [Diagram.replaceVertexEnd_of_ne _ _ _ h]
      simp [toInsertEnd, JacobiDiagram.replaceEnd, h]
  · rfl

/-- The edges after the replacement are the same. -/
theorem toInsertEnd_replaceVertexFun (hP : P.IsThreePointDiagram)
    (x : HalfEdge (Fin P.numVertices ⊕ {u : Fin D.numVertices // u ≠ v}) (Outer D)) :
    toInsertEnd D v P
        ((graph D).replaceVertexFun v (Diagram.ofLegged (ofDiagram P hP.2)) x) =
      D.insertMate v hP (toInsertEnd D v P x) := by
  rcases Diagram.exists_replaceVertexEnd_or v (Diagram.ofLegged (ofDiagram P hP.2)) x with
    ⟨a, ha⟩ | ⟨w, i, w', i', rfl, h⟩
  · rw [← ha, Diagram.replaceVertexFun_replaceVertexEnd _ v (legsOnVertices hP) x x,
      toInsertEnd_replaceVertexEnd D v hP, toInsertEnd_replaceVertexEnd D v hP,
      D.insertMate_replaceEnd]
    rfl
  · have h' : P.mate (.inl (w, i)) = .inl (w', i') :=
      (portEquiv P hP.2).injective ((pair_ofDiagram P hP.2 _).symm.trans h)
    rw [Diagram.replaceVertexFun_of_vertex _ _ _ h]
    simp [toInsertEnd, JacobiDiagram.insertMate, h']

/-- Replacing a vertex of a diagram by a connected diagram on three points replaces it in the
graph. -/
theorem graph_insert (hP : P.IsThreePointDiagram) : graph (D.insert v P hP) =
    ((graph D).replaceVertex v _ (legsOnVertices hP)).relabel (insertVertexEquiv D v hP) := by
  refine Diagram.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (Diagram.vertexEquiv (Outer D) (insertVertexEquiv D v hP)).surjective x
  refine Eq.trans ?_ (Diagram.map_pair_apply _ _ x).symm
  refine (congrArg (D.insert v P hP).mate (insertEnd_toInsertEnd D v hP x).symm).trans ?_
  refine (D.mate_insert v hP _).trans ?_
  rw [← toInsertEnd_replaceVertexFun]
  exact insertEnd_toInsertEnd D v hP _

end Graph

section NamedLegs

variable {V W L M : Type} [DecidableEq V]

/-- The replacement of a vertex commutes with a renaming of the legs. -/
theorem replaceVertex_relabelLegs (G : Diagram V L) (v : V) {E : Diagram W (Fin 3)}
    (hE : E.LegsOnVertices) (e : L ≃ M) :
    (G.relabelLegs e).replaceVertex v E hE = (G.replaceVertex v E hE).relabelLegs e := by
  have key : ∀ x y, Diagram.replaceVertexEnd v E (Diagram.legEquiv _ e x) (Diagram.legEquiv V e y) =
      Diagram.legEquiv _ e (Diagram.replaceVertexEnd v E x y) := by
    rintro x (⟨u, k⟩ | m)
    · by_cases h : u = v
      · subst h
        obtain ⟨⟨w, i⟩, hk⟩ := hE k
        rw [Diagram.replaceVertexEnd_self _ _ _ hk]
        exact Diagram.replaceVertexEnd_self _ _ _ hk
      · rw [Diagram.replaceVertexEnd_of_ne _ _ _ h]
        exact Diagram.replaceVertexEnd_of_ne _ _ _ h _
    · rfl
  refine (Diagram.eq_replaceVertex _ v hE _ (fun x y => ?_) fun w i w' i' h => ?_).symm
  · obtain ⟨x, rfl⟩ := (Diagram.legEquiv _ e).surjective x
    obtain ⟨y, rfl⟩ := (Diagram.legEquiv V e).surjective y
    rw [key, Diagram.relabelLegs, Diagram.map_pair_apply,
      Diagram.replaceVertex_pair_replaceVertexEnd G v hE x x, ← key, Diagram.relabelLegs,
      Diagram.map_pair_apply]
  · exact (Diagram.map_pair_apply (Diagram.legEquiv _ e) (G.replaceVertex v E hE)
      (.inl (.inl w, i))).trans (congrArg _ (Diagram.replaceVertex_pair_of_vertex G v hE h))

variable (D : JacobiDiagram (Skeleton.circles 0) L) (h : Function.Bijective D.colour)

/-- The graph with legs named by their colours is the graph of the diagram with its legs renamed. -/
theorem ofLegged_ofDiagram [Finite L] : Diagram.ofLegged (ofDiagram D h) =
    (graph D).relabelLegs ((Equiv.emptySum _ _).trans (Equiv.ofBijective _ h)) :=
  Diagram.ext fun _ => rfl

variable [Fintype L] [DecidableEq L] (v : Fin D.numVertices)

/-- In a diagram without skeleton whose legs are named by their colours the two insertions agree,
under the isomorphism of the two spaces of graphs with named legs. -/
theorem insertion_eq_legged_insertAt (R : Type) [CommRing R] (u : ThreePointSpace R) :
    insertion (Q := fun E : JacobiDiagram (Skeleton.circles 0) L => Function.Bijective E.colour)
        D v (fun _ _ => h) u =
      Space.legged R L ((Diagram.ofLegged (ofDiagram D h)).insertAt R v (threePointEquiv R u)) := by
  rw [coe_threePointEquiv]
  refine LinearMap.congr_fun (g := (Space.legged R L).toLinearMap ∘ₗ
    (Diagram.ofLegged (ofDiagram D h)).insertAt R v ∘ₗ toSpace R)
    (JacobiModule.linearMap_ext fun P hP => ?_) u
  refine (Canon.FiniteType.insertion_mk D v _ P hP).trans ?_
  refine (LeggedGraph.cls_ofDiagram (D.insert v P hP) h).symm.trans ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, toSpace_mk, Diagram.insertAt_of,
    Diagram.insertCls_of_legsOnVertices _ v (legsOnVertices hP), LinearEquiv.coe_coe,
    Space.legged_cls, ← LeggedGraph.cls_mapVertices _ (insertVertexEquiv D v hP),
    ← Diagram.toLegged_relabel]
  have key : Diagram.ofLegged (ofDiagram (D.insert v P hP) h) =
      ((Diagram.ofLegged (ofDiagram D h)).replaceVertex v _ (legsOnVertices hP)).relabel
        (insertVertexEquiv D v hP) := by
    rw [ofLegged_ofDiagram D h, replaceVertex_relabelLegs, ← Diagram.relabelLegs_relabel,
      ← graph_insert]
    exact ofLegged_ofDiagram (D.insert v P hP) h
  exact (congrArg (LeggedGraph.cls R) (Diagram.toLegged_ofLegged _).symm).trans
    (congrArg (fun G => LeggedGraph.cls R (Diagram.toLegged G)) key)

end NamedLegs

section Skeleton

variable {X : Skeleton} {C : Type*} (D : JacobiDiagram X C)

/-- Graphs that differ by a renaming and rotations of the vertices give isomorphic diagrams. -/
def withGraphIso {n m : ℕ} (G : Diagram (Fin n) (Outer D)) (σ : Fin n ≃ Fin m) (r : Fin n → Fin 3) :
    (withGraph D G).Iso
      (withGraph D (G.map ((rotateVertices σ r).sumCongr (Equiv.refl (Outer D))))) where
  vertexEquiv := σ
  rotation := r
  numPoints_eq := rfl
  pointPerm _ := 1
  isRenumbering := ⟨fun _ => ⟨0, (pow_zero _).symm⟩, fun _ => rfl⟩
  legEquiv := Equiv.refl _
  colour_comp _ := rfl
  mate_comm a := by
    have key : ∀ a, JacobiDiagram.relabelEnd σ r (rfl : D.numPoints = D.numPoints)
        (fun x => (1 : Equiv.Perm (Fin (D.numPoints x)))) (Equiv.refl (Fin D.numLegs)) a =
          (rotateVertices σ r).sumCongr (Equiv.refl (Outer D)) a := by
      rintro (⟨w, i⟩ | ⟨x, p⟩ | j) <;> rfl
    refine (key _).trans (Eq.trans ?_ (congrArg _ (key a).symm))
    exact (Diagram.map_pair_apply _ G a).symm

/-- A permutation of the half-edges at the vertices of a diagram without skeleton permutes those of
the diagram with the same graph on a skeleton. -/
theorem withGraph_ofDiagram_rewire {P P' : JacobiDiagram (Skeleton.circles 0) (Outer D)}
    (h : Function.Bijective P.colour) (h' : Function.Bijective P'.colour)
    (g : Equiv.Perm (Fin P.numVertices × Fin 3))
    (e : P' = P.rewire (g.sumCongr (Equiv.refl _))) :
    withGraph D (Diagram.ofLegged (ofDiagram P' h')) =
      (withGraph D (Diagram.ofLegged (ofDiagram P h))).rewire (g.sumCongr (Equiv.refl _)) := by
  subst e
  rw [LeggedGraph.ofDiagram_rewire P h _ g (fun _ => rfl) fun _ => rfl]
  rfl

/-- The change of the cyclic order at a vertex moves only half-edges at vertices. -/
theorem flipVertex_eq (w : Fin D.numVertices) : D.flipVertex w =
    D.rewire ((Equiv.swap (w, (1 : Fin 3)) (w, 2)).sumCongr (Equiv.refl _)) := by
  rw [Equiv.Perm.sumCongr_swap_refl]
  rfl

/-- The cyclic permutation of an IHX relation moves only half-edges at vertices. -/
theorem ihxCycle_eq (u : Fin D.numVertices) (i : Fin 3) (w : Fin D.numVertices) (j : Fin 3) :
    D.ihxCycle u i w j =
      (Equiv.swap (u, i + 1) (u, i + 2) * Equiv.swap (u, i + 2) (w, j + 1)).sumCongr
        (Equiv.refl _) := by
  rw [JacobiDiagram.ihxCycle, ← Equiv.Perm.sumCongr_swap_refl, ← Equiv.Perm.sumCongr_swap_refl]
  refine Equiv.ext fun x => ?_
  rcases x with x | x <;> rfl

variable (R : Type) [CommRing R]

/-- The map that puts a graph on the skeleton of `D`: its legs, named by the vertices of `D` on the
skeleton and the legs of `D`, become these vertices and legs. -/
def onSkeleton : Space R (Outer D) →ₗ[R] JacobiModule R (fun _ : JacobiDiagram X C => True) :=
  (JacobiModule.lift (fun P : {P : JacobiDiagram (Skeleton.circles 0) (Outer D) //
      Function.Bijective P.colour} =>
        JacobiModule.mk (withGraph D (Diagram.ofLegged (ofDiagram P.1 P.2))) trivial) <|
    Canon.FiniteType.linearCombination_relation_eq_zero
      Canon.FiniteType.isStablePredicate_bijective _
      (fun P P' e => by
        rw [← LeggedGraph.ofDiagram_eq_of_iso P.2 P'.2 e, LeggedGraph.rewire, Diagram.ofLegged_map]
        exact JacobiModule.mk_eq_of_iso _ _ (withGraphIso D _ _ _))
      (by
        rintro ⟨P, h⟩ ⟨P', h'⟩ w e
        have e' := (withGraph_ofDiagram_rewire D h h' _ (e.trans (flipVertex_eq P w))).trans
          (flipVertex_eq (withGraph D (Diagram.ofLegged (ofDiagram P h))) w).symm
        rw [JacobiModule.mk, JacobiModule.mk, ← map_add]
        refine JacobiModule.ofCombination_eq_zero ?_
        simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        exact Or.inl (Or.inl (Or.inr
          ⟨withGraph D (Diagram.ofLegged (ofDiagram P h)), w, by rw [e']⟩)))
      (by
        rintro ⟨P, h⟩ ⟨P₁, h₁⟩ ⟨P₂, h₂⟩ u i w j huw he e₁ e₂
        have hc := ihxCycle_eq (withGraph D (Diagram.ofLegged (ofDiagram P h))) u i w j
        have e₁' := (withGraph_ofDiagram_rewire D h h₁ _
          (e₁.trans (congrArg P.rewire (ihxCycle_eq P u i w j)))).trans
            (congrArg (JacobiDiagram.rewire _) hc.symm)
        have e₂' := (withGraph_ofDiagram_rewire D h h₂ _ (e₂.trans (congrArg P.rewire
          ((congrArg₂ (· * ·) (ihxCycle_eq P u i w j) (ihxCycle_eq P u i w j)).trans
            (Equiv.Perm.sumCongr_mul _ _ _ _))))).trans (congrArg (JacobiDiagram.rewire _)
          ((congrArg₂ (· * ·) hc hc).trans (Equiv.Perm.sumCongr_mul _ _ _ _)).symm)
        rw [JacobiModule.mk, JacobiModule.mk, JacobiModule.mk, ← map_add, ← map_add]
        refine JacobiModule.ofCombination_eq_zero ?_
        simp only [Finsupp.mapDomain_add, Finsupp.mapDomain_single]
        exact Or.inl (Or.inr ⟨withGraph D (Diagram.ofLegged (ofDiagram P h)), u, i, w, j, huw,
          (pair_ofDiagram P h _).trans (congrArg _ he), by rw [e₁', e₂']⟩))) ∘ₗ
    (Space.legged R (Outer D)).toLinearMap

/-- A graph put on the skeleton of `D` gives the diagram with this graph. -/
theorem onSkeleton_of {n : ℕ} (G : Diagram (Fin n) (Outer D)) :
    onSkeleton D R (Space.of R n G) = JacobiModule.mk (withGraph D G) trivial := by
  rw [onSkeleton, LinearMap.comp_apply, LinearEquiv.coe_coe, ← Diagram.cls_fin, Space.legged_cls,
    LeggedGraph.cls, JacobiModule.lift_mk]
  have e : Diagram.ofLegged (ofDiagram G.toLegged.toDiagram G.toLegged.toDiagram_colour) =
      G.map ((rotateVertices (Fintype.equivFin (Fin n)) fun _ => 0).sumCongr
        (Equiv.refl (Outer D))) := by
    rw [LeggedGraph.ofDiagram_toDiagram, Diagram.ofLegged_mapVertices, Diagram.relabel]
    congr 1
    refine Equiv.ext ?_
    rintro (⟨w, i⟩ | m) <;> simp [Diagram.vertexEquiv]
  rw [e]
  exact (JacobiModule.mk_eq_of_iso _ _ (withGraphIso D G _ _)).symm

/-- The map from a module of diagrams with some property to the module of all diagrams that keeps
every diagram. -/
def toAll (Q : JacobiDiagram X C → Prop) :
    JacobiModule R Q →ₗ[R] JacobiModule R (fun _ : JacobiDiagram X C => True) :=
  JacobiModule.lift (fun E => JacobiModule.mk E.1 trivial) fun r hr => by
    let f : {E // Q E} → {_E : JacobiDiagram X C // True} := fun E => ⟨E.1, trivial⟩
    have e : r.mapDomain f = Finsupp.linearCombination R (fun E => Finsupp.single (f E) 1) r := by
      simp [Finsupp.mapDomain, Finsupp.linearCombination_apply]
    refine Eq.trans ?_ (JacobiModule.ofCombination_eq_zero (r := r.mapDomain f) ?_)
    · rw [e, Finsupp.apply_linearCombination]
      rfl
    · rwa [← Finsupp.mapDomain_comp]

/-- Insertion at a trivalent vertex of any diagram is insertion in its graph, the skeleton being put
back afterwards. -/
theorem insertion_eq_onSkeleton_insertAt (v : Fin D.numVertices) {Q : JacobiDiagram X C → Prop}
    (hQ : ∀ P hP, Q (D.insert v P hP)) (u : ThreePointSpace R) :
    toAll R Q (insertion D v hQ u) =
      onSkeleton D R ((graph D).insertAt R v (threePointEquiv R u)) := by
  rw [coe_threePointEquiv]
  refine LinearMap.congr_fun (f := toAll R Q ∘ₗ insertion D v hQ)
    (g := onSkeleton D R ∘ₗ (graph D).insertAt R v ∘ₗ toSpace R)
    (JacobiModule.linearMap_ext fun P hP => ?_) u
  rw [LinearMap.comp_apply, Canon.FiniteType.insertion_mk, toAll, JacobiModule.lift_mk,
    LinearMap.comp_apply, LinearMap.comp_apply, toSpace_mk, Diagram.insertAt_of,
    Diagram.insertCls_of_legsOnVertices _ v (legsOnVertices hP),
    ← Diagram.cls_relabel _ (insertVertexEquiv D v hP), Diagram.cls_fin, onSkeleton_of,
    ← graph_insert]
  rfl

end Skeleton

end Published2.Links.Vogel
