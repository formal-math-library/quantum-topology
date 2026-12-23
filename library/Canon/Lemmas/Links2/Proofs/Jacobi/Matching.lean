/-
Jacobi diagrams of the proofs, with numbered vertices, and official ones, with lists of legs.
-/
import Canon.Lemmas.Jacobi.Turn
import Canon.Jacobi.SkeletonSpace
import Canon.Other.Proofs.Lemmas.FiniteType.Jacobi.Class

/-!
# Numbered Jacobi diagrams and Jacobi diagrams with lists of legs

In a Jacobi diagram `Canon.FiniteType.JacobiDiagram` of the proofs the trivalent vertices, the
points on each component of the skeleton and the legs are numbered, and each leg has a colour. An
official diagram `Jacobi.TangleDiagram` has a list of legs on each component of the skeleton and for
each colour. Every official diagram is such a numbered diagram, and the numbered diagrams that arise
are those without a closed component.

## Main definitions

* `Published2.Links.Jacobi.Matching T D`: the official diagram `T` is the numbered diagram `D`.
* `Published2.Links.Jacobi.toTangle D h`: a numbered diagram without a closed component as an
  official diagram.

## Main statements

* `Published2.Links.Jacobi.exists_matching`: every official diagram is a numbered diagram.
* `Published2.Links.Jacobi.Matching.nonempty_iso`: identified official diagrams are isomorphic as
  numbered diagrams.
* `Published2.Links.Jacobi.Matching.of_eq_of_iso`: isomorphic numbered diagrams have the same class
  in the official space.
-/

noncomputable section

open Jacobi Jacobi.TangleDiagram Canon.FiniteType Canon.FiniteType.JacobiDiagram

namespace Published2.Links.Jacobi

/-- Rotating a list of values is the same as rotating the arguments. -/
theorem ofFn_rotate {α : Type*} {n : ℕ} (u : Fin n → α) (r : ℕ) :
    (List.ofFn u).rotate r = List.ofFn fun p => u ((finRotate n ^ r) p) := by
  induction r generalizing u with
  | zero => simp
  | succ r ih =>
    have h : (List.ofFn u).rotate 1 = List.ofFn fun p => u (finRotate n p) := by
      rcases n with _ | n
      · rfl
      · rw [List.ofFn_succ, List.rotate_cons_succ, List.rotate_zero, List.ofFn_succ_last]
        simp
    rw [add_comm, ← List.rotate_rotate, h, ih, pow_add, pow_one]
    rfl

variable {X : Skeleton} {C : Type}

/-- A renumbering of the points on each component keeps their order. -/
theorem sameOrder_of_isRenumbering {X : Skeleton} {k : X.Component → ℕ}
    {e : ∀ x, Equiv.Perm (Fin (k x))} (he : X.IsRenumbering e) (x : X.Component) {n : ℕ}
    (h : k x = n) {α : Type*} (u : Fin n → α) :
    X.SameOrder x (List.ofFn u) (List.ofFn fun p => u (Fin.cast h (e x p))) := by
  subst h
  rcases x with x | x
  · obtain ⟨r, hr⟩ := he.1 x
    exact ⟨r, by simp only [hr, ofFn_rotate, Fin.cast_eq_self]⟩
  · simp only [he.2 x]
    rfl

/-- The univalent vertices of a numbered diagram: the points on the skeleton and the legs. -/
abbrev Tip (D : JacobiDiagram X C) : Type := (Σ x, Fin (D.numPoints x)) ⊕ Fin D.numLegs

/-- The place of a univalent vertex: its component of the skeleton, or the colour of the leg. -/
def site (D : JacobiDiagram X C) : Tip D → X.Component ⊕ C :=
  Sum.map Sigma.fst D.colour

/-- The kinds of the sites: the circles and the intervals of the skeleton, and the colours of free
legs, on which link relations are imposed if `b` is true. -/
abbrev kinds (X : Skeleton) (C : Type) (b : Bool) : X.Component ⊕ C → SiteKind :=
  Sum.elim (skeletonKinds Sum.isLeft) fun _ => bif b then .circledAsterisk else .asterisk

theorem sameLegs_inl {b : Bool} {x : X.Component} {α : Type*} {u v : List α} :
    (kinds X C b (.inl x)).SameLegs u v ↔ X.SameOrder x u v := by
  rcases x with x | x <;> rfl

theorem sameLegs_inr {b : Bool} {c : C} {α : Type*} {u v : List α} :
    (kinds X C b (.inr c)).SameLegs u v ↔ u.Perm v := by
  rcases b with _ | _ <;> rfl

/-- Two numbered diagrams are isomorphic if a bijection of their univalent vertices that keeps the
places, and the order of the points on the skeleton, and a bijection of their trivalent vertices
keep the edges. -/
theorem nonempty_iso_of_equiv {D D' : JacobiDiagram X C}
    (σ : Fin D.numVertices ≃ Fin D'.numVertices) (g : Tip D ≃ Tip D')
    (hg : ∀ a, site D' (g a) = site D a)
    (hp : ∀ x, X.SameOrder x (List.ofFn fun p => (.inl ⟨x, p⟩ : Tip D'))
      (List.ofFn fun p => g (.inl ⟨x, p⟩)))
    (hm : ∀ a, D'.mate (halfEdgeEquiv σ g a) = halfEdgeEquiv σ g (D.mate a)) :
    Nonempty (D.Iso D') := by
  have hk : D.numPoints = D'.numPoints := funext fun x => by
    simpa using (hp x).perm.length_eq.symm
  obtain ⟨v, k, l, colour, mate, hi, hn⟩ := D
  obtain ⟨v', k', l', colour', mate', hi', hn'⟩ := D'
  dsimp only at hk
  subst hk
  have key : ∀ x, ∃ e : Equiv.Perm (Fin (k x)), (∀ p, g (.inl ⟨x, p⟩) = .inl ⟨x, e p⟩) ∧
      ((∃ r : ℕ, e = finRotate (k x) ^ r) ∧ (x.isRight → e = 1)) := by
    rintro (x | x)
    · obtain ⟨r, hr⟩ := hp (.inl x)
      rw [ofFn_rotate] at hr
      exact ⟨finRotate _ ^ r, fun p => (congrFun (List.ofFn_injective hr) p).symm, ⟨r, rfl⟩, nofun⟩
    · exact ⟨1, fun p => (congrFun (List.ofFn_injective (hp (.inr x))) p).symm, ⟨0, rfl⟩,
        fun _ => rfl⟩
  choose e he he' using key
  have hl : ∀ j, ∃ j', g (.inr j) = .inr j' ∧ colour' j' = colour j := fun j => by
    have := hg (.inr j)
    rcases h : g (.inr j) with a | j'
    · rw [h] at this
      cases this
    · rw [h] at this
      exact ⟨j', rfl, Sum.inr_injective this⟩
  choose τ hτ hτ' using hl
  have hb : Function.Bijective τ := by
    refine ⟨fun i j h => ?_, fun j' => ?_⟩
    · exact Sum.inr_injective (g.injective (by rw [hτ, hτ, h]))
    · obtain ⟨⟨x, p⟩ | j, h⟩ := g.surjective (.inr j')
      · rw [he] at h
        cases h
      · exact ⟨j, Sum.inr_injective ((hτ j).symm.trans h)⟩
  have hr : ∀ a : End v k l,
      relabelEnd σ (fun _ => 0) rfl (fun x => e x) (Equiv.ofBijective τ hb) a =
        halfEdgeEquiv σ g a := by
    rintro (⟨w, i⟩ | ⟨x, p⟩ | j)
    · simp [relabelEnd]
    · exact congrArg Sum.inr (he x p).symm
    · exact congrArg Sum.inr (hτ j).symm
  exact ⟨⟨σ, fun _ => 0, rfl, e, ⟨fun c => (he' _).1, fun c => (he' _).2 rfl⟩,
    .ofBijective τ hb, hτ', fun a => by
      rw [hr]
      exact (hm a).symm.trans (congrArg mate' (hr a).symm)⟩⟩

/-- A numbered diagram has no closed component exactly if every trivalent vertex of its graph is
joined to a univalent one. -/
theorem hasNoClosedComponent_iff_linked {V L : Type*} {G : Diagram V L} {D : JacobiDiagram X C}
    (σ : V ≃ Fin D.numVertices) (g : L ≃ Tip D)
    (hm : ∀ a, D.mate (halfEdgeEquiv σ g a) = halfEdgeEquiv σ g (G.pair a)) :
    D.HasNoClosedComponent ↔ ∀ v, ∃ l, G.Linked (.inl v) (.inr l) := by
  refine ⟨fun h v => ?_, fun h w => show D.ReachesBoundary _ from ?_⟩
  · obtain ⟨b, hb⟩ := h (σ v)
    refine ⟨g.symm b, ?_⟩
    have key := Relation.ReflTransGen.lift' (p := G.Adj)
      (fun a => Diagram.vertexOf ((halfEdgeEquiv σ g).symm a)) (fun a a' h => ?_) _ _ hb
    · have hv : (halfEdgeEquiv σ g).symm (vertexEnd (σ v) 0) = .inl (v, 0) := by simp
      exact (congrArg (fun a => G.Linked (Diagram.vertexOf a) _) hv).mp key
    · rcases h with rfl | ⟨w, i, j, rfl, rfl⟩
      · refine .single ⟨(halfEdgeEquiv σ g).symm a, rfl, congrArg _ ?_⟩
        exact ((Equiv.symm_apply_eq _).2 (by rw [← hm, Equiv.apply_symm_apply])).symm
      · exact .refl
  · have key : ∀ {u l}, G.Linked u (.inr l) → ∀ a, Diagram.vertexOf a = u →
        D.ReachesBoundary (halfEdgeEquiv σ g a) := by
      intro u l h
      induction h using Relation.ReflTransGen.head_induction_on with
      | refl =>
        rintro (a | l) h
        · cases h
        · exact reachesBoundary_inr _
      | head h _ ih =>
        obtain ⟨b, rfl, rfl⟩ := h
        intro a hab
        refine .of_reach (b := halfEdgeEquiv σ g b) ?_ (.of_reach (hm b ▸ reach_mate _) (ih _ rfl))
        rcases a with ⟨v, i⟩ | l <;> rcases b with ⟨w, j⟩ | l' <;> cases hab
        · exact reach_vertexEnd _ _ _
        · exact .refl
    obtain ⟨l, hl⟩ := h (σ.symm w)
    simpa using key hl (.inl (_, 0)) rfl

/-- The diagram `T` with lists of legs is the numbered diagram `D`: bijections of the trivalent and
of the univalent vertices keep the edges, the slots at the trivalent vertices, the order of the
points on each component of the skeleton, and the colours. -/
structure Matching (T : TangleDiagram (X.Component ⊕ C)) (D : JacobiDiagram X C) where
  /-- The bijection of the trivalent vertices. -/
  vertex : T.V ≃ Fin D.numVertices
  /-- The bijection of the univalent vertices. -/
  leg : T.L ≃ Tip D
  mate_apply : ∀ a, D.mate (halfEdgeEquiv vertex leg a) = halfEdgeEquiv vertex leg (T.graph.pair a)
  point : ∀ x, (T.legs (.inl x)).map leg = List.ofFn fun p => .inl ⟨x, p⟩
  mem_colour : ∀ j, leg.symm (.inr j) ∈ T.legs (.inr (D.colour j))

namespace Matching

variable {T T' : TangleDiagram (X.Component ⊕ C)} {D D' : JacobiDiagram X C}

theorem mem_legs (m : Matching T D) {l : T.L} {s : X.Component ⊕ C} :
    l ∈ T.legs s ↔ site D (m.leg l) = s := by
  have h : l ∈ T.legs (site D (m.leg l)) := by
    obtain ⟨a, rfl⟩ := m.leg.symm.surjective l
    rw [Equiv.apply_symm_apply]
    rcases a with ⟨x, p⟩ | j
    · have : (.inl ⟨x, p⟩ : Tip D) ∈ (T.legs (.inl x)).map m.leg := by
        rw [m.point]
        exact List.mem_ofFn.2 ⟨p, rfl⟩
      obtain ⟨l, hl, e⟩ := List.mem_map.1 this
      rw [← e, Equiv.symm_apply_apply, e]
      exact hl
    · exact m.mem_colour j
  refine ⟨fun h' => ?_, fun h' => h' ▸ h⟩
  by_contra hne
  exact T.legs_disjoint _ _ hne h h'

theorem length_legs (m : Matching T D) (x : X.Component) :
    (T.legs (.inl x)).length = D.numPoints x := by
  simpa using congrArg List.length (m.point x)

/-- Identified diagrams are isomorphic as numbered diagrams. -/
theorem nonempty_iso (m : Matching T D) (m' : Matching T' D') {b : Bool}
    (h : Iso (kinds X C b) T T') : Nonempty (D.Iso D') := by
  obtain ⟨f, g, hG, hl⟩ := h
  refine nonempty_iso_of_equiv (m.vertex.symm.trans (f.trans m'.vertex))
    (m.leg.symm.trans (g.trans m'.leg)) (fun a => ?_) (fun x => ?_) fun a => ?_
  · obtain ⟨l, rfl⟩ := m.leg.surjective a
    have h : g l ∈ T'.legs (site D (m.leg l)) :=
      (hl _).perm.mem_iff.2 (List.mem_map_of_mem (m.mem_legs.2 rfl))
    simpa using m'.mem_legs.1 h
  · have h := (sameLegs_inl.1 (hl (.inl x))).map m'.leg
    rw [m'.point] at h
    convert h using 1
    have h' := congrArg (List.map (m.leg.symm.trans (g.trans m'.leg))) (m.point x)
    rw [List.map_ofFn, List.map_map] at h'
    rw [List.map_map]
    refine h'.symm.trans (List.map_congr_left fun l _ => ?_)
    simp
  · obtain ⟨b, rfl⟩ := (halfEdgeEquiv m.vertex m.leg).surjective a
    have key : ∀ b, halfEdgeEquiv (m.vertex.symm.trans (f.trans m'.vertex))
        (m.leg.symm.trans (g.trans m'.leg)) (halfEdgeEquiv m.vertex m.leg b) =
        halfEdgeEquiv m'.vertex m'.leg (halfEdgeEquiv f g b) := by
      rintro (⟨v, i⟩ | l) <;> simp
    rw [m.mate_apply, key, key, m'.mate_apply, Iso.pair_eq hG]

/-- Isomorphic numbered diagrams have the same class in the official space. -/
theorem of_eq_of_iso (m : Matching T D) (m' : Matching T' D') (e : D.Iso D') (k : Type*)
    [CommRing k] (b : Bool) :
    TangleSpace.of k (kinds X C b) T' = TangleSpace.of k (kinds X C b) T := by
  let g : Tip D ≃ Tip D' := Equiv.sumCongr (Equiv.sigmaCongrRight fun x =>
    (e.pointPerm x).trans (finCongr (congrFun e.numPoints_eq x))) e.legEquiv
  have hg : ∀ a, site D' (g a) = site D a := by
    rintro (⟨x, p⟩ | j)
    · rfl
    · exact congrArg Sum.inr (e.colour_comp j)
  have key : ∀ a, halfEdgeEquiv m'.vertex m'.leg (turnMap (m.vertex.trans
      (e.vertexEquiv.trans m'.vertex.symm)) (m.leg.trans (g.trans m'.leg.symm))
      (fun v => e.rotation (m.vertex v)) a) = e.endMap (halfEdgeEquiv m.vertex m.leg a) := by
    rintro (⟨v, i⟩ | l)
    · simp [turnMap]
    · rcases h : m.leg l with ⟨x, p⟩ | j <;> simp [turnMap, h, g]
  refine TangleSpace.of_eq_of_turnMap (m.vertex.trans (e.vertexEquiv.trans m'.vertex.symm))
    (m.leg.trans (g.trans m'.leg.symm)) (fun v => e.rotation (m.vertex v)) (fun a => ?_) fun s => ?_
  · apply (halfEdgeEquiv m'.vertex m'.leg).injective
    rw [← m'.mate_apply, key, key, ← m.mate_apply]
    exact (e.mate_comm _).symm
  · rcases s with x | c
    · refine sameLegs_inl.2 ?_
      have h := (sameOrder_of_isRenumbering e.isRenumbering x (congrFun e.numPoints_eq x)
        fun p => (.inl ⟨x, p⟩ : Tip D')).map m'.leg.symm
      rw [← m'.point, List.map_map, Equiv.symm_comp_self, List.map_id] at h
      convert h using 1
      rw [Equiv.coe_trans, ← List.map_map, m.point, List.map_ofFn, List.map_ofFn]
      rfl
    · refine sameLegs_inr.2 ((List.perm_ext_iff_of_nodup (T'.legs_nodup _)
        ((T.legs_nodup _).map (Equiv.injective _))).2 fun l => ?_)
      obtain ⟨l, rfl⟩ := (m.leg.trans (g.trans m'.leg.symm)).surjective l
      rw [List.mem_map_of_injective (Equiv.injective _), m'.mem_legs, m.mem_legs]
      simp [hg]

/-- A numbered diagram with lists of legs has no closed component. -/
theorem hasNoClosedComponent (m : Matching T D) : D.HasNoClosedComponent :=
  (hasNoClosedComponent_iff_linked m.vertex m.leg m.mate_apply).2 T.linked_leg

end Matching

/-- The graph of a numbered diagram off the skeleton. -/
def graph (D : JacobiDiagram X C) : Diagram (Fin D.numVertices) (Tip D) where
  pair := D.mate_involutive.toPerm
  pair_pair := D.mate_mate
  pair_ne := D.mate_ne

open Classical in
/-- A numbered diagram without closed components, with the lists of its univalent vertices. -/
def toTangle (D : JacobiDiagram X C) (h : D.HasNoClosedComponent) :
    TangleDiagram (X.Component ⊕ C) where
  V := Fin D.numVertices
  L := Tip D
  graph := graph D
  legs := Sum.elim (fun x => List.ofFn fun p => .inl ⟨x, p⟩)
    fun c => ((Finset.univ.filter fun j => D.colour j = c).toList.map .inr)
  legs_nodup s := by
    rcases s with x | c
    · exact List.nodup_ofFn.2 fun p q h => by simpa using h
    · exact (Finset.nodup_toList _).map Sum.inr_injective
  legs_disjoint s s' hs a ha ha' := by
    have key : ∀ s, a ∈ Sum.elim (fun x => List.ofFn fun p => (.inl ⟨x, p⟩ : Tip D))
        (fun c => ((Finset.univ.filter fun j => D.colour j = c).toList.map .inr)) s →
        site D a = s := by
      rintro (x | c) h
      · obtain ⟨p, rfl⟩ := List.mem_ofFn.1 h
        rfl
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
        simpa [site] using hj
    exact hs ((key s ha).symm.trans (key s' ha'))
  legs_cover a := ⟨site D a, by
    rcases a with ⟨x, p⟩ | j
    · exact List.mem_ofFn.2 ⟨p, rfl⟩
    · simp [site]⟩
  linked_leg := (hasNoClosedComponent_iff_linked (G := graph D) (.refl _) (.refl _) fun a => by
    have : ∀ a : D.Ends, halfEdgeEquiv (Equiv.refl _) (Equiv.refl _) a = a := by
      rintro (⟨v, i⟩ | l) <;> rfl
    exact (congrArg D.mate (this a)).trans (this _).symm).1 h

/-- A numbered diagram is the same diagram with lists of legs. -/
def matchingToTangle (D : JacobiDiagram X C) (h : D.HasNoClosedComponent) :
    Matching (toTangle D h) D where
  vertex := Equiv.refl _
  leg := Equiv.refl _
  mate_apply a := by
    have : ∀ a : D.Ends, halfEdgeEquiv (Equiv.refl _) (Equiv.refl _) a = a := by
      rintro (⟨v, i⟩ | l) <;> rfl
    exact (congrArg D.mate (this a)).trans (this _).symm
  point x := List.map_id _
  mem_colour j := List.mem_map_of_mem (by simp)

/-- The vertices of a diagram with lists of legs can be numbered. -/
theorem exists_matching (T : TangleDiagram (X.Component ⊕ C)) : ∃ D, Nonempty (Matching T D) := by
  classical
  let F := {l : T.L // ∃ c, l ∈ T.legs (.inr c)}
  let f : (Σ x, Fin (T.legs (.inl x)).length) ⊕ Fin (Fintype.card F) → T.L :=
    Sum.elim (fun q => (T.legs (.inl q.1)).get q.2) fun j => ((Fintype.equivFin F).symm j).1
  have hf : Function.Bijective f := by
    constructor
    · have hs {s s'} {l l' : T.L} (h : l ∈ T.legs s) (h' : l' ∈ T.legs s') (e : l = l') :
          s = s' := by
        by_contra hne
        exact T.legs_disjoint _ _ hne h (e ▸ h')
      rintro (⟨x, p⟩ | j) (⟨y, q⟩ | i) h
      · obtain rfl := Sum.inl_injective (hs (List.get_mem _ p) (List.get_mem _ q) h)
        have e : p = q := List.nodup_iff_injective_get.1 (T.legs_nodup _) h
        rw [e]
      · cases hs (List.get_mem _ p) ((Fintype.equivFin F).symm i).2.choose_spec h
      · cases hs (List.get_mem _ q) ((Fintype.equivFin F).symm j).2.choose_spec h.symm
      · exact congrArg Sum.inr ((Fintype.equivFin F).symm.injective (Subtype.ext h))
    · intro l
      obtain ⟨x | c, h⟩ := T.legs_cover l
      · obtain ⟨p, hp⟩ := List.mem_iff_get.1 h
        exact ⟨.inl ⟨x, p⟩, hp⟩
      · exact ⟨.inr (Fintype.equivFin F ⟨l, c, h⟩), by simp [f]⟩
  let e := halfEdgeEquiv (Fintype.equivFin T.V) (Equiv.ofBijective f hf).symm
  refine ⟨⟨Fintype.card T.V, fun x => (T.legs (.inl x)).length, Fintype.card F,
    fun j => ((Fintype.equivFin F).symm j).2.choose, fun a => e (T.graph.pair (e.symm a)),
    fun a => by simp, fun a h => T.graph.pair_ne (e.symm a) (e.injective (by simpa using h))⟩,
    ⟨⟨Fintype.equivFin T.V, (Equiv.ofBijective f hf).symm, fun a => ?_, fun x => ?_, fun j => ?_⟩⟩⟩
  · exact congrArg (fun a => e (T.graph.pair a)) (e.symm_apply_apply a)
  · refine List.ext_getElem (by simp) fun i h h' => ?_
    simp only [List.getElem_map, List.getElem_ofFn]
    exact (Equiv.symm_apply_eq _).2 rfl
  · exact ((Fintype.equivFin F).symm j).2.choose_spec

end Published2.Links.Jacobi
