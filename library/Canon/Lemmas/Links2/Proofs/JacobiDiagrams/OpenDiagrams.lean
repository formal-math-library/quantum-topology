/-
Open Jacobi diagrams with coloured legs in the proofs and officially.
-/
import Canon.FiniteTypeFoundations.JacobiCategory.DiagramAlgebra
import Canon.Lemmas.Jacobi.TreeIso
import Canon.Lemmas.Links2.Proofs.Jacobi.Spaces

/-!
# Open Jacobi diagrams with coloured legs

The space `Canon.FiniteType.OpenJacobiSpace R C` of the proofs is spanned by the diagrams without
skeleton, with legs coloured by `C`, in which every component has a leg.  The official space
`FiniteTypeFoundations.DiagramSpace R C` has the diagrams with components without legs as well.  The
first space is a direct summand of the second one: every diagram goes to itself.

## Main definitions and statements

* `Published2.Links.OpenDiagrams.toDiagramSpace`: the map to the official space, for every skeleton
  without components.
* `Published2.Links.OpenDiagrams.toDiagramSpace_mk`: it takes a diagram to its graph with the
  colours of the legs.
* `Published2.Links.OpenDiagrams.toDiagramSpace_injective`: nothing is lost.
-/

noncomputable section

open Jacobi Jacobi.TangleDiagram FiniteTypeFoundations Canon.FiniteType
open Canon.FiniteType.JacobiDiagram

namespace Published2.Links.OpenDiagrams

universe u

variable {R : Type u} [CommRing R] {X : Skeleton} [IsEmpty X.Component] {C : Type}

section OfGraph

variable {n : ℕ} {L M : Type} [Fintype L] [Fintype M]

/-- The legs of a graph with the points on an empty skeleton, of which there are none. -/
def legsEquiv (X : Skeleton) [IsEmpty X.Component] (L : Type) [Fintype L] :
    L ≃ (Σ x : X.Component, Fin (isEmptyElim x : ℕ)) ⊕ Fin (Fintype.card L) :=
  (Fintype.equivFin L).trans (Equiv.emptySum _ _).symm

/-- A graph with coloured legs and numbered vertices as a diagram of the proofs. -/
def ofGraph (G : Diagram (Fin n) L) (col : L → C) : JacobiDiagram X C where
  numVertices := n
  numPoints := isEmptyElim
  numLegs := Fintype.card L
  colour j := col ((Fintype.equivFin L).symm j)
  mate := (G.map (halfEdgeEquiv (.refl _) (legsEquiv X L))).pair
  mate_involutive := (G.map _).pair_pair
  mate_ne := (G.map _).pair_ne

/-- The colours of the legs are kept. -/
theorem site_ofGraph (G : Diagram (Fin n) L) (col : L → C) (l : L) :
    Jacobi.site (ofGraph G col : JacobiDiagram X C) (legsEquiv X L l) = .inr (col l) := by
  simp [Jacobi.site, legsEquiv, ofGraph]

/-- Isomorphic graphs are isomorphic diagrams of the proofs. -/
theorem nonempty_iso_ofGraph {G : Diagram (Fin n) L} {H : Diagram (Fin n) M}
    (f : Equiv.Perm (Fin n)) (g : L ≃ M)
    (hG : ∀ a, H.pair (halfEdgeEquiv f g a) = halfEdgeEquiv f g (G.pair a)) {col : L → C}
    {col' : M → C} (hc : ∀ l, col' (g l) = col l) :
    Nonempty ((ofGraph G col : JacobiDiagram X C).Iso (ofGraph H col')) := by
  refine Jacobi.nonempty_iso_of_equiv f ((legsEquiv X L).symm.trans (g.trans (legsEquiv X M)))
    (fun a => ?_) isEmptyElim fun a => ?_
  · obtain ⟨l, rfl⟩ := (legsEquiv X L).surjective a
    refine Eq.trans ?_ ((site_ofGraph H col' (g l)).trans
      ((congrArg _ (hc l)).trans (site_ofGraph G col l).symm))
    exact congrArg (fun l => Jacobi.site (ofGraph H col' : JacobiDiagram X C) (legsEquiv X M (g l)))
      ((legsEquiv X L).symm_apply_apply l)
  · obtain ⟨a, rfl⟩ := (halfEdgeEquiv (.refl (Fin n)) (legsEquiv X L)).surjective a
    have key : ∀ b : HalfEdge (Fin n) L,
        halfEdgeEquiv f ((legsEquiv X L).symm.trans (g.trans (legsEquiv X M)))
          (halfEdgeEquiv (.refl (Fin n)) (legsEquiv X L) b) =
        halfEdgeEquiv (.refl (Fin n)) (legsEquiv X M) (halfEdgeEquiv f g b) := by
      rintro (⟨v, i⟩ | l) <;> simp
    refine (congrArg _ (key a)).trans ((Diagram.map_pair_apply ..).trans ?_)
    rw [hG, ← key]
    exact congrArg _ (Diagram.map_pair_apply ..).symm

variable [DecidableEq L]

/-- Exchanging the partners of two half-edges at trivalent vertices. -/
theorem ofGraph_conj (G : Diagram (Fin n) L) (col : L → C) (a b : Fin n × Fin 3) :
    (ofGraph (G.conj (Equiv.swap (.inl a) (.inl b))) col : JacobiDiagram X C) =
      (ofGraph G col).rewire (Equiv.swap (.inl a) (.inl b)) := by
  refine ext_of_mate (colour := fun j => col ((Fintype.equivFin L).symm j)) rfl (funext fun x => ?_)
  let e := halfEdgeEquiv (.refl (Fin n)) (legsEquiv X L)
  obtain ⟨y, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := (Equiv.swap (.inl a) (.inl b) : Equiv.Perm (HalfEdge (Fin n) L)).surjective y
  have key : ∀ y, e (Equiv.swap (.inl a) (.inl b) y) = Equiv.swap (.inl a) (.inl b) (e y) :=
    fun y => (e.injective.swap_apply (.inl a) (.inl b) y).symm
  refine (Diagram.map_pair_apply e _ _).trans ?_
  refine (congrArg e (Diagram.map_pair_apply ..)).trans ((key _).trans ?_)
  rw [key]
  exact (congrArg _ (Diagram.map_pair_apply e G y).symm).trans
    (rewire_mate (ofGraph G col) (Equiv.swap (.inl a) (.inl b)) (e y)).symm

end OfGraph

variable (R X) in
/-- The class in the space of the proofs of a graph with coloured legs, zero if a component of the
graph has no leg. -/
def graphClass {L : Type} [Fintype L] [DecidableEq L] (col : L → C) :
    Space R L →ₗ[R] StarredSpace R X C :=
  Space.lift (fun _ G => JacobiSpace.cls R (ofGraph G col))
    (fun n G f => (JacobiSpace.cls_eq_of_iso (nonempty_iso_ofGraph f (.refl L) (fun a => by
      rw [show halfEdgeEquiv f (.refl L) = Diagram.vertexEquiv L f by ext (⟨v, i⟩ | l) <;> rfl]
      exact Diagram.map_pair_apply ..) fun _ => rfl).some).symm)
    (fun _ G v i j hij => by
      rw [ofGraph_conj]
      exact JacobiSpace.cls_rewire_swap (ofGraph G col) v hij)
    (fun n G v w hvw h => by
      have hG : (ofGraph G col : JacobiDiagram X C).mate (vertexEnd v 0) = vertexEnd w 0 :=
        (Diagram.map_pair_apply (halfEdgeEquiv (.refl (Fin n)) (legsEquiv X L)) G
          (.inl (v, 0))).trans (congrArg _ h)
      have key := JacobiSpace.cls_ihx (R := R) (ofGraph G col : JacobiDiagram X C) hvw hG
      have h' := Jacobi.ihx_terms (F := JacobiSpace.cls R)
        (fun _ _ e => JacobiSpace.cls_eq_of_iso e) JacobiSpace.cls_flipVertex _ hvw hG
      rw [h'.1, h'.2] at key
      rw [ofGraph_conj, ofGraph_conj, ← sub_eq_zero, ← key]
      abel)

theorem graphClass_of {L : Type} [Fintype L] [DecidableEq L] (col : L → C) (n : ℕ)
    (G : Diagram (Fin n) L) :
    graphClass R X col (Space.of R n G) = JacobiSpace.cls R (ofGraph G col) :=
  Space.lift_of ..

variable (R X C) in
/-- The official coloured diagrams as diagrams of the proofs; those with a component without legs go
to zero. -/
def ofDiagramSpace : DiagramSpace R C →ₗ[R] StarredSpace R X C :=
  DiagramSpace.lift (fun _ _ _ col => graphClass R X col) fun L L' _ _ _ _ e col' x => by
    refine LinearMap.congr_fun (f := graphClass R X col' ∘ₗ Space.relabelLegs R e)
      (Space.hom_ext fun n G => ?_) x
    rw [LinearMap.comp_apply, Space.relabelLegs_of, graphClass_of, graphClass_of]
    refine (JacobiSpace.cls_eq_of_iso (nonempty_iso_ofGraph (.refl _) e (fun a => ?_)
      fun _ => rfl).some).symm
    rw [show halfEdgeEquiv (.refl (Fin n)) e = Diagram.legEquiv (Fin n) e by
      ext (⟨v, i⟩ | l) <;> rfl]
    exact Diagram.map_pair_apply ..

/-- The colour of a place: there is no skeleton. -/
def placeColour : X.Component ⊕ C → C := Sum.elim isEmptyElim id

theorem inr_placeColour (s : X.Component ⊕ C) : .inr (placeColour s) = s := by
  rcases s with x | c
  · exact isEmptyElim x
  · rfl

variable (R X C) in
/-- The official diagrams without skeleton in which every component has a leg, among all official
coloured diagrams. -/
def inclusion : TangleSpace R (BasedSpace.basedKinds (X := X.Component) Sum.isLeft C) →ₗ[R]
    DiagramSpace R C :=
  TangleSpace.lift (fun D => DiagramSpace.of R D.graph (placeColour ∘ D.site))
    (fun D E ⟨f, g, hG, hl⟩ => by
      rw [hG]
      exact DiagramSpace.of_map D.graph f g _ _ fun l => congrArg placeColour
        (TangleDiagram.site_of_iso g hl l))
    (fun D v i j hij => DiagramSpace.of_swap_slots D.graph _ v hij)
    (fun D v w hD hvw => DiagramSpace.of_ihx D.graph _ hvw hD)
    (fun _ s _ _ _ _ _ hs _ => by
      rcases s with x | c
      · exact isEmptyElim x
      · rcases hs with hs | hs <;> cases hs)
    (fun _ s _ hs _ => by
      rcases s with x | c
      · exact isEmptyElim x
      · cases hs)

theorem inclusion_of (D : TangleDiagram (X.Component ⊕ C)) :
    inclusion R X C (TangleSpace.of R _ D) = DiagramSpace.of R D.graph (placeColour ∘ D.site) :=
  TangleSpace.lift_of ..

variable (R X C) in
/-- The open diagrams of the proofs, in which every component has a leg, among the official coloured
diagrams. -/
def toDiagramSpace : StarredSpace R X C →ₗ[R] DiagramSpace R C :=
  inclusion R X C ∘ₗ (Jacobi.tangleSpaceEquiv R X C).toLinearMap

/-- Every diagram goes to itself: the graph and the colours of the legs are kept. -/
theorem toDiagramSpace_mk (D : JacobiDiagram X C) (h : D.HasNoClosedComponent) :
    toDiagramSpace R X C (JacobiModule.mk D h) =
      DiagramSpace.of R (Jacobi.graph D) (placeColour ∘ Jacobi.site D) := by
  have hs : (Jacobi.toTangle D h).site = Jacobi.site D := funext fun l =>
    TangleDiagram.site_eq_of_mem _ ((Jacobi.matchingToTangle D h).mem_legs.2 rfl)
  rw [toDiagramSpace, LinearMap.comp_apply, LinearEquiv.coe_coe,
    Jacobi.tangleSpaceEquiv_mk R (Jacobi.matchingToTangle D h) h, inclusion_of, hs]
  rfl

/-- The open diagrams of the proofs are a direct summand of the official coloured diagrams. -/
theorem ofDiagramSpace_toDiagramSpace (x : StarredSpace R X C) :
    ofDiagramSpace R X C (toDiagramSpace R X C x) = x := by
  refine LinearMap.congr_fun (f := ofDiagramSpace R X C ∘ₗ toDiagramSpace R X C)
    (g := LinearMap.id) (JacobiModule.linearMap_ext fun D h => ?_) x
  rw [LinearMap.comp_apply, toDiagramSpace_mk, ofDiagramSpace, DiagramSpace.lift_of,
    Diagram.cls_fin, graphClass_of, LinearMap.id_apply, ← JacobiSpace.cls_of]
  refine JacobiSpace.cls_eq_of_iso (Jacobi.nonempty_iso_of_equiv (D' := D)
    (D := ofGraph (Jacobi.graph D) (placeColour ∘ Jacobi.site D)) (.refl _)
    (legsEquiv X _).symm (fun a => ?_) isEmptyElim fun a => ?_).some
  · obtain ⟨l, rfl⟩ := (legsEquiv X (Jacobi.Tip D)).surjective a
    rw [site_ofGraph, Function.comp_apply, inr_placeColour]
    exact congrArg (Jacobi.site D) (Equiv.symm_apply_apply _ l)
  · let e := halfEdgeEquiv (.refl (Fin D.numVertices)) (legsEquiv X (Jacobi.Tip D))
    obtain ⟨b, rfl⟩ := e.surjective a
    have key : ∀ b, halfEdgeEquiv (.refl _) (legsEquiv X (Jacobi.Tip D)).symm (e b) = b := by
      rintro (⟨v, i⟩ | l) <;> simp [e]
    exact (congrArg D.mate (key b)).trans ((key _).symm.trans
      (congrArg _ (Diagram.map_pair_apply e (Jacobi.graph D) b).symm))

variable (R X C) in
/-- Different combinations of open diagrams stay different among the official coloured diagrams. -/
theorem toDiagramSpace_injective : Function.Injective (toDiagramSpace R X C) :=
  Function.LeftInverse.injective ofDiagramSpace_toDiagramSpace

end Published2.Links.OpenDiagrams
