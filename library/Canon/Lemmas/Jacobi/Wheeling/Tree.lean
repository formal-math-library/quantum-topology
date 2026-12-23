import Canon.Lemmas.Jacobi.Wheeling.Graft
import Canon.Lemmas.Jacobi.Wheeling.Strut
import Canon.Lemmas.Jacobi.LegSlide
import Canon.Lemmas.Algebra.Lie.FreeGraded

/-!
# Trees of Lie monomials as rooted Jacobi diagrams

A bracketing pattern of letters, an element of a free magma, gives a rooted tree: the leaves
are legs coloured by the letters and the root is one further leg, of a colour of its own. When
the root is put on a strand `z` of the skeleton, the class of the tree is the Lie monomial of
the pattern, evaluated at the struts that join `z` to the colours. Grafting the tree at a colour
into such a strut gives the commutator of the monomial with the strut.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} {κ : S → SiteKind}

/-- Merging a leg `q` into either end of an edge that joins two legs gives diagrams that differ
by the orientation of the new vertex. -/
theorem iso_fuse_strut (D : TangleDiagram S) {p p' q : D.L} (hpq : p ≠ q) (hp'q : p' ≠ q)
    (hpp' : D.graph.pair (Sum.inr p) = Sum.inr p') :
    Iso κ (D.fuse p q hpq) ((D.fuse p' q hp'q).swapSlots none 0 2) := by
  have hne : p ≠ p' := fun h => D.graph.pair_ne (Sum.inr p) (by rw [hpp', h])
  have hp'p : D.graph.pair (Sum.inr p') = Sum.inr p := by
    rw [← hpp', D.graph.pair_pair]
  -- the pairing of the second diagram, as a permutation of the common set of half-edges
  have main : ∀ P' : Equiv.Perm (HalfEdge (Option D.V) {l : D.L // l ≠ q}),
      (∀ y, P' (fuseEquiv p' q hp'q (Sum.inl y)) = fuseEquiv p' q hp'q (Sum.inl (D.graph.pair y))) →
      P' (Sum.inl (none, 0)) = Sum.inr ⟨p', hp'q⟩ → P' (Sum.inr ⟨p', hp'q⟩) = Sum.inl (none, 0) →
      (∀ x, Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2))
          (P' (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2)) (fuseEquiv p q hpq (Sum.inl x))))
        = fuseEquiv p q hpq (Sum.inl (D.graph.pair x))) ∧
      Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2))
          (P' (Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2)) (Sum.inl (none, 0))))
        = Sum.inr ⟨p, hpq⟩ := by
    intro P' hemb h0 hleg
    -- the two embeddings of the old half-edges agree away from the two ends of the edge
    have key : ∀ y : HalfEdge D.V D.L, y ≠ Sum.inr p → y ≠ Sum.inr p' →
        fuseEquiv p q hpq (Sum.inl y) = fuseEquiv p' q hp'q (Sum.inl y) ∧
        Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2)) (fuseEquiv p' q hp'q (Sum.inl y))
          = fuseEquiv p' q hp'q (Sum.inl y) := by
      rintro (⟨v, i⟩ | l) h1 h2
      · exact ⟨rfl, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)⟩
      · have hl1 : l ≠ p := fun h => h1 (congrArg Sum.inr h)
        have hl2 : l ≠ p' := fun h => h2 (congrArg Sum.inr h)
        by_cases hq : l = q
        · subst hq
          rw [fuseEquiv_inl_inr_right, fuseEquiv_inl_inr_right]
          exact ⟨rfl, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)⟩
        · rw [fuseEquiv_inl_inr_of_ne p q hpq hq hl1, fuseEquiv_inl_inr_of_ne p' q hp'q hq hl2]
          exact ⟨rfl, Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)⟩
    have e3 : ∀ l : {l : D.L // l ≠ q}, Equiv.swap (Sum.inl (none, 0)) (Sum.inl (none, 2))
        (Sum.inr l : HalfEdge (Option D.V) {l : D.L // l ≠ q}) = Sum.inr l := fun l =>
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)
    constructor
    · intro x
      by_cases hx1 : x = Sum.inr p
      · subst hx1
        rw [fuseEquiv_inl_inr_left, Equiv.swap_apply_right, h0, e3, hpp',
          fuseEquiv_inl_inr_of_ne p q hpq hp'q (Ne.symm hne)]
      · by_cases hx2 : x = Sum.inr p'
        · subst hx2
          rw [fuseEquiv_inl_inr_of_ne p q hpq hp'q (Ne.symm hne), e3, hleg,
            Equiv.swap_apply_left, hp'p, fuseEquiv_inl_inr_left]
        · have hy1 : D.graph.pair x ≠ Sum.inr p := fun h =>
            hx2 ((D.graph.pair_eq_iff.mp h).trans hpp')
          have hy2 : D.graph.pair x ≠ Sum.inr p' := fun h =>
            hx1 ((D.graph.pair_eq_iff.mp h).trans hp'p)
          rw [(key x hx1 hx2).1, (key x hx1 hx2).2, hemb, (key _ hy1 hy2).2, (key _ hy1 hy2).1]
    · have e4 : P' (Sum.inl (none, 2)) = Sum.inr ⟨p, hpq⟩ := by
        have h := hemb (Sum.inr p')
        rw [fuseEquiv_inl_inr_left, hp'p, fuseEquiv_inl_inr_of_ne p' q hp'q hpq hne] at h
        exact h
      rw [Equiv.swap_apply_left, e4, e3]
  obtain ⟨m1, m2⟩ := main (D.fuse p' q hp'q).graph.pair (fuse_pair_emb D hp'q)
    (fuse_pair_none_zero D hp'q) (fuse_pair_leg D hp'q)
  have hid : ∀ z : HalfEdge (Option D.V) {l : D.L // l ≠ q},
      halfEdgeEquiv (Equiv.refl (Option D.V)) (Equiv.refl {l : D.L // l ≠ q}) z = z := fun z => by
    rw [halfEdgeEquiv_refl]
    rfl
  refine Iso.of_fuse D hpq (Equiv.refl _) (Equiv.refl _) (fun x => ?_) ?_ (fun t => ?_)
  · refine (congrArg _ (hid _)).trans ?_
    refine (swapSlots_pair (D.fuse p' q hp'q) none 0 2 _).trans ?_
    exact (m1 x).trans (hid _).symm
  · exact (swapSlots_pair (D.fuse p' q hp'q) none 0 2 _).trans m2
  · exact SiteKind.SameLegs.of_eq _ (List.map_id _).symm

variable {k : Type*} [CommRing k]

/-- Merging a leg into either end of an edge that joins two legs gives opposite classes. -/
theorem of_fuse_strut (D : TangleDiagram S) {p p' q : D.L} (hpq : p ≠ q) (hp'q : p' ≠ q)
    (hpp' : D.graph.pair (Sum.inr p) = Sum.inr p') :
    TangleSpace.of k κ (D.fuse p q hpq) = - TangleSpace.of k κ (D.fuse p' q hp'q) := by
  rw [← TangleSpace.of_iso (k := k) (iso_fuse_strut (κ := κ) D hpq hp'q hpp')]
  exact TangleSpace.of_swapSlots (D.fuse p' q hp'q) none (by decide)

variable [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- STU for two diagrams that each have one leg on the strand `z`, the first without legs on
the other strands: merging the two legs in the stacked diagram gives the commutator of the two
classes. -/
theorem of_fuse_stack (P Q : TangleDiagram S) {z : S} (hz : κ z = SiteKind.interval) {p : P.L}
    {q : Q.L} (hp : P.legs z = [p]) (hq : Q.legs z = [q])
    (hP : ∀ t, t ≠ z → κ t = SiteKind.interval → P.legs t = []) :
    TangleSpace.of k κ ((P.stack Q).fuse (Sum.inl p) (Sum.inr q) Sum.inl_ne_inr)
      = TangleSpace.of k κ P * TangleSpace.of k κ Q
        - TangleSpace.of k κ Q * TangleSpace.of k κ P := by
  have hl : (P.stack Q).legs z = [] ++ Sum.inl p :: Sum.inr q :: [] := by
    change (P.legs z).map Sum.inl ++ (Q.legs z).map Sum.inr = _
    rw [hp, hq]
    rfl
  have hσ : ∀ t, t ≠ z → ((P.stack Q).legs t).map (Equiv.swap (Sum.inl p) (Sum.inr q))
      = (P.stack Q).legs t := by
    intro t ht
    have hpz : (Sum.inl p : P.L ⊕ Q.L) ∈ (P.stack Q).legs z :=
      (inl_mem_stack_legs P Q z p).mpr (by rw [hp]; exact List.mem_singleton_self p)
    have hqz : (Sum.inr q : P.L ⊕ Q.L) ∈ (P.stack Q).legs z :=
      (inr_mem_stack_legs P Q z q).mpr (by rw [hq]; exact List.mem_singleton_self q)
    refine (List.map_congr_left fun a ha => ?_).trans (List.map_id _)
    exact Equiv.swap_apply_of_ne_of_ne
      (fun e => (P.stack Q).legs_disjoint t z ht ha (e ▸ hpz))
      (fun e => (P.stack Q).legs_disjoint t z ht ha (e ▸ hqz))
  have hiso : Iso κ ((P.stack Q).permLegs (Equiv.swap (Sum.inl p) (Sum.inr q))) (Q.stack P) := by
    refine ⟨Equiv.sumComm P.V Q.V, Equiv.sumComm P.L Q.L, sum_comm P.graph Q.graph, fun t => ?_⟩
    by_cases ht : t = z
    · subst ht
      refine SiteKind.SameLegs.of_eq _ ?_
      change (Q.legs t).map Sum.inl ++ (P.legs t).map Sum.inr
        = (((P.stack Q).legs t).map (Equiv.swap (Sum.inl p) (Sum.inr q))).map
          (Equiv.sumComm P.L Q.L)
      rw [hl, hp, hq]
      change [Sum.inl q, Sum.inr p]
        = [Equiv.sumComm P.L Q.L (Equiv.swap (Sum.inl p) (Sum.inr q) (Sum.inl p)),
          Equiv.sumComm P.L Q.L (Equiv.swap (Sum.inl p) (Sum.inr q) (Sum.inr q))]
      rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
      rfl
    · have e1 : ((((P.stack Q).legs t).map (Equiv.swap (Sum.inl p) (Sum.inr q))).map
          (Equiv.sumComm P.L Q.L)) = (P.legs t).map Sum.inr ++ (Q.legs t).map Sum.inl := by
        rw [hσ t ht]
        exact legs_sumComm _ _
      rcases hκ.out t with h | h
      · refine SiteKind.SameLegs.of_eq _ (Eq.trans ?_ e1.symm)
        exact stack_legs_comm_of_nil (P.legs t) (Q.legs t) (Or.inl (hP t ht h))
      · have hperm : ((Q.legs t).map (Sum.inl : Q.L → Q.L ⊕ P.L) ++ (P.legs t).map Sum.inr).Perm
            ((((P.stack Q).legs t).map (Equiv.swap (Sum.inl p) (Sum.inr q))).map
              (Equiv.sumComm P.L Q.L)) := by
          rw [e1]
          exact List.perm_append_comm
        have hgoal : (κ t).SameLegs ((Q.stack P).legs t)
            ((((P.stack Q).permLegs (Equiv.swap (Sum.inl p) (Sum.inr q))).legs t).map
              (Equiv.sumComm P.L Q.L)) := by
          rw [h]
          exact hperm
        exact hgoal
  rw [TangleSpace.of_stu (P.stack Q) Sum.inl_ne_inr (Or.inl hz) hl, TangleSpace.of_mul_of,
    TangleSpace.of_mul_of, TangleSpace.of_iso hiso]

end TangleDiagram

/-- A rooted diagram: a Jacobi diagram with one more colour, the root colour `none`, at which it
has exactly one leg, its root. -/
structure RootedDiagram (S : Type) where
  /-- The diagram, on the sites `Option S`. -/
  diagram : TangleDiagram (Option S)
  /-- The root. -/
  root : diagram.L
  legs_none : diagram.legs none = [root]

namespace RootedDiagram

open TangleDiagram

variable {S : Type} [DecidableEq S]

/-- The rooted diagram with one edge, which joins the root to a leg of colour `s`. -/
def leaf (s : S) : RootedDiagram S where
  diagram := struts none (some s) (Option.some_ne_none s).symm 1
  root := Sum.inl 0
  legs_none := struts_legs_left none (some s) _ 1

/-- The bracket of two rooted diagrams: their roots are merged at a new trivalent vertex, whose
three half-edges lead, in their cyclic order, to the new root, to the second diagram and to the
first diagram. -/
def bracket (A B : RootedDiagram S) : RootedDiagram S where
  diagram := (A.diagram.stack B.diagram).fuse (Sum.inl A.root) (Sum.inr B.root) Sum.inl_ne_inr
  root := ⟨Sum.inl A.root, Sum.inl_ne_inr⟩
  legs_none := by
    change ((A.diagram.legs none).map Sum.inl ++ (B.diagram.legs none).map Sum.inr).filterMap
      (fun l => if h : l ≠ Sum.inr B.root then some (⟨l, h⟩ : {l // l ≠ Sum.inr B.root})
        else none) = _
    rw [A.legs_none, B.legs_none]
    change List.filterMap _ [Sum.inl A.root, Sum.inr B.root] = _
    rw [List.filterMap_cons_some (b := ⟨Sum.inl A.root, Sum.inl_ne_inr⟩) (dif_pos Sum.inl_ne_inr),
      List.filterMap_cons_none (dif_neg (not_not.mpr rfl))]
    rfl

/-- The diagram on the original sites in which the root is put on the site `z`, before the
other legs on `z`. -/
def place (A : RootedDiagram S) (z : S) : TangleDiagram S :=
  A.diagram.rootTo z A.root A.legs_none

/-- The rooted tree of a bracketing pattern of letters, for a colouring `c` of the letters: a
letter `i` gives the edge from the root to a leg of colour `c i`, and a product of two patterns
gives the bracket of their trees. -/
def ofMagma {ι : Type*} (c : ι → S) : FreeMagma ι → RootedDiagram S
  | .of i => leaf (c i)
  | .mul a b => bracket (ofMagma c a) (ofMagma c b)

variable {κ : S → SiteKind}

/-- Putting the root of a bracket on a strand: the two roots are put on the strand, the first
before the second, and merged. -/
theorem iso_place_bracket (A B : RootedDiagram S) (z : S) :
    Iso κ ((A.bracket B).place z)
      (((A.place z).stack (B.place z)).fuse (Sum.inl A.root) (Sum.inr B.root) Sum.inl_ne_inr) := by
  refine Iso.of_same (V := Option (A.diagram.V ⊕ B.diagram.V))
    (L := {l : A.diagram.L ⊕ B.diagram.L // l ≠ Sum.inr B.root}) rfl (fun t => ?_) ..
  change (((if t = z then [A.root] else []) ++ A.diagram.legs (some t)).map Sum.inl
      ++ ((if t = z then [B.root] else []) ++ B.diagram.legs (some t)).map Sum.inr).filterMap
      (fun l => if h : l ≠ Sum.inr B.root then some (⟨l, h⟩ : {l // l ≠ Sum.inr B.root})
        else none)
    = (if t = z then [(⟨Sum.inl A.root, Sum.inl_ne_inr⟩ : {l // l ≠ Sum.inr B.root})] else [])
      ++ ((A.diagram.legs (some t)).map Sum.inl ++ (B.diagram.legs (some t)).map Sum.inr).filterMap
        (fun l => if h : l ≠ Sum.inr B.root then some (⟨l, h⟩ : {l // l ≠ Sum.inr B.root})
          else none)
  by_cases ht : t = z
  · rw [if_pos ht, if_pos ht, if_pos ht]
    simp [List.filterMap_append]
  · rw [if_neg ht, if_neg ht, if_neg ht]
    rfl

/-- When a rooted diagram has no legs at the site `z`, the diagram with its root put on `z` has
the root as its only leg there. -/
theorem place_legs_self (A : RootedDiagram S) {z : S} (hA : A.diagram.legs (some z) = []) :
    (A.place z).legs z = [A.root] := by
  change (if z = z then [A.root] else []) ++ A.diagram.legs (some z) = _
  rw [if_pos rfl, hA]
  rfl

/-- Putting the root of a rooted diagram on the site `z` does not change the legs at the other
sites. -/
theorem place_legs_of_ne (A : RootedDiagram S) {z t : S} (ht : t ≠ z) :
    (A.place z).legs t = A.diagram.legs (some t) := by
  change (if t = z then [A.root] else []) ++ A.diagram.legs (some t) = _
  rw [if_neg ht]
  rfl

/-- The leaf of colour `s` has no legs at the other colours. -/
theorem leaf_legs_some_of_ne {s t : S} (h : s ≠ t) : (leaf s).diagram.legs (some t) = [] :=
  struts_legs_of_ne none (some s) (Option.some_ne_none s).symm 1 (Option.some_ne_none t)
    fun e => h (Option.some_injective _ e).symm

omit [DecidableEq S] in
/-- A bracket has no legs at a colour at which the two diagrams have none. -/
theorem bracket_legs_some_eq_nil (A B : RootedDiagram S) {t : S}
    (hA : A.diagram.legs (some t) = []) (hB : B.diagram.legs (some t) = []) :
    (A.bracket B).diagram.legs (some t) = [] := by
  change List.filterMap _ ((A.diagram.legs (some t)).map Sum.inl
    ++ (B.diagram.legs (some t)).map Sum.inr) = []
  rw [hA, hB]
  rfl

/-- The tree of a bracketing pattern has legs only at the root and at the colours of the
letters. -/
theorem ofMagma_legs_some_eq_nil {ι : Type*} (c : ι → S) {t : S} (ht : ∀ i, c i ≠ t)
    (m : FreeMagma ι) : (ofMagma c m).diagram.legs (some t) = [] := by
  induction m using FreeMagma.rec with
  | of i => exact leaf_legs_some_of_ne (ht i)
  | mul a b ha hb => exact bracket_legs_some_eq_nil _ _ ha hb

/-- The leaf of colour `s` with its root on the strand `z` is the strut from `z` to `s`. -/
theorem iso_place_leaf (z s : S) (hzs : z ≠ s) : Iso κ ((leaf s).place z) (struts z s hzs 1) := by
  refine Iso.of_same (V := Empty) (L := Fin 1 ⊕ Fin 1) rfl (fun t => ?_) ..
  change (if t = z then (List.finRange 1).map Sum.inl else
      if t = s then (List.finRange 1).map Sum.inr else [])
    = (if t = z then [Sum.inl 0] else []) ++ (if some t = none then (List.finRange 1).map Sum.inl
      else if some t = some s then (List.finRange 1).map Sum.inr else [])
  by_cases h1 : t = z
  · subst h1
    rw [if_pos rfl, if_pos rfl, if_neg (Option.some_ne_none t),
      if_neg fun e => hzs (Option.some_injective _ e)]
    rfl
  · rw [if_neg h1, if_neg h1, if_neg (Option.some_ne_none t)]
    by_cases h2 : t = s
    · rw [if_pos h2, if_pos (congrArg some h2)]
      rfl
    · rw [if_neg h2, if_neg fun e => h2 (Option.some_injective _ e)]
      rfl

/-- The degree of the tree of a bracketing pattern is the number of its letters. -/
theorem ofMagma_degree {ι : Type*} (c : ι → S) (m : FreeMagma ι) :
    (ofMagma c m).diagram.degree = m.length := by
  induction m using FreeMagma.rec with
  | of i =>
    change (Fintype.card Empty + Fintype.card (Fin 1 ⊕ Fin 1)) / 2 = 1
    rw [Fintype.card_empty, Fintype.card_sum, Fintype.card_fin]
  | mul a b ha hb =>
    have h1 : ((ofMagma c a).bracket (ofMagma c b)).diagram.degree
        = ((ofMagma c a).diagram.stack (ofMagma c b).diagram).degree :=
      fuse_degree _ Sum.inl_ne_inr
    have h2 : ((ofMagma c a).diagram.stack (ofMagma c b).diagram).degree
        = a.length + b.length := by
      rw [degree_stack, ha, hb]
    exact h1.trans h2

variable {k : Type*} [CommRing k]
  [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)]

/-- The bracket of two rooted diagrams, with its root on a strand, is the commutator of the two
diagrams with their roots on the strand. -/
theorem of_place_bracket (A B : RootedDiagram S) {z : S} (hz : κ z = SiteKind.interval)
    (hA : ∀ t, κ t = SiteKind.interval → A.diagram.legs (some t) = [])
    (hB : B.diagram.legs (some z) = []) :
    TangleSpace.of k κ ((A.bracket B).place z)
      = TangleSpace.of k κ (A.place z) * TangleSpace.of k κ (B.place z)
        - TangleSpace.of k κ (B.place z) * TangleSpace.of k κ (A.place z) := by
  rw [← TangleSpace.of_iso (iso_place_bracket A B z)]
  exact of_fuse_stack (A.place z) (B.place z) hz (place_legs_self A (hA z hz))
    (place_legs_self B hB) fun t ht h => by rw [place_legs_of_ne A ht]; exact hA t h

end RootedDiagram

namespace TangleSpace

open TangleDiagram RootedDiagram

variable {k : Type*} [CommRing k] {S : Type} [DecidableEq S] (κ : S → SiteKind)
  [hκ : Fact (∀ t, κ t = SiteKind.interval ∨ κ t = SiteKind.asterisk)] {ι : Type*}

/-- The class of the rooted tree of a bracketing pattern of letters coloured by `c`. -/
def tree (c : ι → S) (m : FreeMagma ι) : TangleSpace k (rootKinds κ) :=
  of k (rootKinds κ) (ofMagma c m).diagram

omit [DecidableEq S] hκ in
/-- A strand is not a plain colour. -/
theorem ne_of_interval_of_asterisk {z s : S} (hz : κ z = SiteKind.interval)
    (hs : κ s = SiteKind.asterisk) : z ≠ s := fun h => by
  rw [h, hs] at hz
  exact SiteKind.noConfusion hz

/-- The tree of a bracketing pattern of letters of plain colours has no legs on the strands. -/
theorem tree_mem_freeLegged (c : ι → S) (hc : ∀ i, κ (c i) = SiteKind.asterisk)
    (m : FreeMagma ι) : tree (k := k) κ c m ∈ freeLegged (k := k) (rootKinds κ) := by
  refine Submodule.subset_span ⟨(ofMagma c m).diagram, fun o ho => ?_, rfl⟩
  cases o with
  | none => exact absurd ((rootKinds_none κ).symm.trans ho) (by simp)
  | some t =>
    exact ofMagma_legs_some_eq_nil c
      (fun i => (ne_of_interval_of_asterisk κ ((rootKinds_some κ t).symm.trans ho) (hc i)).symm) m

omit hκ in
/-- The tree of a bracketing pattern is homogeneous of degree the number of its letters. -/
theorem tree_mem_degreePart (c : ι → S) (m : FreeMagma ι) :
    tree (k := k) κ c m ∈ degreePart k (rootKinds κ) m.length :=
  Submodule.subset_span ⟨(ofMagma c m).diagram, ofMagma_degree c m, rfl⟩

/-- The tree of a bracketing pattern with its root on a strand `z` is the Lie monomial of the
pattern, with the commutator as bracket, evaluated at the struts from `z` to the colours of the
letters. -/
theorem of_place_ofMagma (c : ι → S) {z : S} (hz : κ z = SiteKind.interval)
    (hc : ∀ i, κ (c i) = SiteKind.asterisk) (hzc : ∀ i, z ≠ c i) (m : FreeMagma ι) :
    of k κ ((ofMagma c m).place z)
      = FreeAlgebra.lift k (fun i => of k κ (struts z (c i) (hzc i) 1))
        (FreeLieAlgebra.toFreeAlgebra k ι (FreeLieAlgebra.monomial k ι m)) := by
  have hfree : ∀ (m : FreeMagma ι) (t : S), κ t = SiteKind.interval →
      (ofMagma c m).diagram.legs (some t) = [] := fun m t ht =>
    ofMagma_legs_some_eq_nil c (fun i => (ne_of_interval_of_asterisk κ ht (hc i)).symm) m
  induction m using FreeMagma.rec with
  | of i =>
    rw [FreeLieAlgebra.monomial_of, FreeLieAlgebra.toFreeAlgebra_of, FreeAlgebra.lift_ι_apply]
    exact (of_iso (iso_place_leaf z (c i) (hzc i))).symm
  | mul a b ha hb =>
    have e : FreeLieAlgebra.monomial k ι (FreeMagma.mul a b)
        = ⁅FreeLieAlgebra.monomial k ι a, FreeLieAlgebra.monomial k ι b⁆ := rfl
    rw [e, FreeLieAlgebra.toFreeAlgebra_lie, map_sub, map_mul, map_mul, ← ha, ← hb]
    exact of_place_bracket (ofMagma c a) (ofMagma c b) hz (hfree a) (hfree b z hz)

/-- Grafting a rooted diagram without legs on the strands into the strut from a strand `z` to a
colour `x`, at the colour `s`: for `x = s` the result is the commutator of the diagram, with its
root on `z`, and the strut; otherwise it is zero. -/
theorem graft_of_struts (A : RootedDiagram S) {z : S} (hz : κ z = SiteKind.interval)
    (hA : ∀ t, κ t = SiteKind.interval → A.diagram.legs (some t) = []) (s : S)
    (hs : κ s = SiteKind.asterisk) (x : S) (hzx : z ≠ x) :
    graft κ s hs (of k (rootKinds κ) A.diagram) (of k κ (struts z x hzx 1))
      = if x = s then of k κ (A.place z) * of k κ (struts z x hzx 1)
          - of k κ (struts z x hzx 1) * of k κ (A.place z) else 0 := by
  have hzs : z ≠ s := ne_of_interval_of_asterisk κ hz hs
  rw [graft_of_of]
  unfold crossFuse
  -- only the root is merged, and only into the end of the strut at the colour
  have h1 : ∀ q : A.diagram.L, q ≠ A.root →
      ∑ v : (struts z x hzx 1).addRoot.L, fuseTerm k (rootKinds κ) (some s) none
        (A.diagram.stack (struts z x hzx 1).addRoot) (Sum.inr v) (Sum.inl q) = 0 := by
    intro q hq
    refine Finset.sum_eq_zero fun v _ => fuseTerm_of_notMem_right _ fun h => hq ?_
    have h' := (inl_mem_stack_legs A.diagram (struts z x hzx 1).addRoot none q).mp h
    rw [A.legs_none] at h'
    exact List.mem_singleton.mp h'
  have h2 : ∀ v : Fin 1 ⊕ Fin 1, v ≠ Sum.inr 0 →
      fuseTerm k (rootKinds κ) (some s) none (A.diagram.stack (struts z x hzx 1).addRoot)
        (Sum.inr v) (Sum.inl A.root) = 0 := by
    intro v hv
    refine fuseTerm_of_notMem_left _ fun h => ?_
    have h' : v ∈ (struts z x hzx 1).legs s :=
      (inr_mem_stack_legs A.diagram (struts z x hzx 1).addRoot (some s) v).mp h
    rcases v with i | i
    · by_cases hxs : s = x
      · rw [hxs, struts_legs_right] at h'
        obtain ⟨j, -, hj⟩ := List.mem_map.mp h'
        exact Sum.inr_ne_inl hj
      · rw [struts_legs_of_ne z x hzx 1 (Ne.symm hzs) hxs] at h'
        exact List.not_mem_nil h'
    · exact hv (congrArg Sum.inr (Subsingleton.elim i 0))
  have e1 : (∑ q : A.diagram.L, ∑ v : (struts z x hzx 1).addRoot.L,
      fuseTerm k (rootKinds κ) (some s) none (A.diagram.stack (struts z x hzx 1).addRoot)
        (Sum.inr v) (Sum.inl q))
      = fuseTerm k (rootKinds κ) (some s) none (A.diagram.stack (struts z x hzx 1).addRoot)
        (Sum.inr (Sum.inr 0)) (Sum.inl A.root) := by
    rw [Finset.sum_eq_single A.root (fun q _ hq => h1 q hq)
      (fun h => absurd (Finset.mem_univ _) h)]
    exact Finset.sum_eq_single (Sum.inr 0) (fun v _ hv => h2 v hv)
      (fun h => absurd (Finset.mem_univ _) h)
  rw [e1]
  by_cases hxs : x = s
  · subst hxs
    rw [if_pos rfl]
    have hne : (Sum.inr (Sum.inr 0) : A.diagram.L ⊕ (Fin 1 ⊕ Fin 1)) ≠ Sum.inl A.root :=
      Sum.inr_ne_inl
    have hne' : (Sum.inr (Sum.inl 0) : A.diagram.L ⊕ (Fin 1 ⊕ Fin 1)) ≠ Sum.inl A.root :=
      Sum.inr_ne_inl
    have hv : (Sum.inr (Sum.inr 0) : A.diagram.L ⊕ (Fin 1 ⊕ Fin 1))
        ∈ (A.diagram.stack (struts z x hzx 1).addRoot).legs (some x) := by
      refine (inr_mem_stack_legs A.diagram (struts z x hzx 1).addRoot (some x) _).mpr ?_
      change Sum.inr 0 ∈ (struts z x hzx 1).legs x
      rw [struts_legs_right]
      exact List.mem_map.mpr ⟨0, List.mem_finRange 0, rfl⟩
    have hq : (Sum.inl A.root : A.diagram.L ⊕ (Fin 1 ⊕ Fin 1))
        ∈ (A.diagram.stack (struts z x hzx 1).addRoot).legs none := by
      refine (inl_mem_stack_legs A.diagram (struts z x hzx 1).addRoot none _).mpr ?_
      rw [A.legs_none]
      exact List.mem_singleton_self _
    have h0 : ((A.diagram.stack (struts z x hzx 1).addRoot).fuse (Sum.inr (Sum.inr 0))
        (Sum.inl A.root) hne).numLegs none = 0 := by
      have h := numLegs_fuse_of_mem (A.diagram.stack (struts z x hzx 1).addRoot) hne hq
      have h' : (A.diagram.stack (struts z x hzx 1).addRoot).numLegs none = 1 := by
        change ((A.diagram.legs none).map Sum.inl
          ++ ([] : List (Fin 1 ⊕ Fin 1)).map Sum.inr).length = 1
        rw [A.legs_none]
        rfl
      exact Nat.add_right_cancel (m := 1) (k := 0) (h.trans h')
    have e2 : fuseTerm k (rootKinds κ) (some x) none
        (A.diagram.stack (struts z x hzx 1).addRoot) (Sum.inr (Sum.inr 0)) (Sum.inl A.root)
        = of k (rootKinds κ) ((A.diagram.stack (struts z x hzx 1).addRoot).fuse
          (Sum.inr (Sum.inr 0)) (Sum.inl A.root) hne) :=
      fuseTerm_of_ne _ hne hv hq
    rw [e2, dropRoot_of, dif_pos h0]
    -- the merged leg may as well stand on the strand
    have hiso : Iso κ (((A.diagram.stack (struts z x hzx 1).addRoot).fuse (Sum.inr (Sum.inr 0))
        (Sum.inl A.root) hne).dropRoot h0)
        (((A.place z).stack (struts z x hzx 1)).fuse (Sum.inr (Sum.inr 0)) (Sum.inl A.root)
          hne) := by
      refine Iso.of_same (V := Option (A.diagram.V ⊕ Empty))
        (L := {l : A.diagram.L ⊕ (Fin 1 ⊕ Fin 1) // l ≠ Sum.inl A.root}) rfl (fun t => ?_) ..
      change List.filterMap _ ((((if t = z then [A.root] else [])
          ++ A.diagram.legs (some t)).map (Sum.inl : A.diagram.L → A.diagram.L ⊕ (Fin 1 ⊕ Fin 1)))
          ++ ((struts z x hzx 1).legs t).map
            (Sum.inr : Fin 1 ⊕ Fin 1 → A.diagram.L ⊕ (Fin 1 ⊕ Fin 1)))
        = List.filterMap _ ((A.diagram.legs (some t)).map
            (Sum.inl : A.diagram.L → A.diagram.L ⊕ (Fin 1 ⊕ Fin 1))
          ++ ((struts z x hzx 1).legs t).map
            (Sum.inr : Fin 1 ⊕ Fin 1 → A.diagram.L ⊕ (Fin 1 ⊕ Fin 1)))
      by_cases ht : t = z
      · rw [if_pos ht]
        exact List.filterMap_cons_none (dif_neg (not_not.mpr rfl))
      · rw [if_neg ht]
        rfl
    have hl : ((A.place z).stack (struts z x hzx 1)).legs z
        = [] ++ Sum.inl A.root :: Sum.inr (Sum.inl 0) :: [] := by
      change ((A.place z).legs z).map Sum.inl ++ ((struts z x hzx 1).legs z).map Sum.inr = _
      rw [place_legs_self A (hA z hz), struts_legs_left]
      rfl
    have e3 := of_fuse_strut (k := k) (κ := κ) ((A.place z).stack (struts z x hzx 1)) hne hne'
      (stack_pair_inr (A.place z) (struts z x hzx 1) (Sum.inr (Sum.inr 0)))
    have e4 := of_fuse_flip (k := k) (κ := κ) ((A.place z).stack (struts z x hzx 1))
      (Ne.symm hne') hne' hl
    have e5 := of_fuse_stack (k := k) (A.place z) (struts z x hzx 1) hz
      (place_legs_self A (hA z hz)) (struts_legs_left z x hzx 1)
      fun t ht h => by rw [place_legs_of_ne A ht]; exact hA t h
    exact (of_iso hiso).symm.trans (e3.trans (e4.symm.trans e5))
  · rw [if_neg hxs]
    have e2 : fuseTerm k (rootKinds κ) (some s) none
        (A.diagram.stack (struts z x hzx 1).addRoot) (Sum.inr (Sum.inr 0)) (Sum.inl A.root)
        = 0 := by
      refine fuseTerm_of_notMem_left _ fun h => ?_
      have h' : Sum.inr 0 ∈ (struts z x hzx 1).legs s :=
        (inr_mem_stack_legs A.diagram (struts z x hzx 1).addRoot (some s) _).mp h
      rw [struts_legs_of_ne z x hzx 1 (Ne.symm hzs) (Ne.symm hxs)] at h'
      exact List.not_mem_nil h'
    rw [e2, map_zero]

/-- Grafting the tree of a bracketing pattern into the strut from the strand `z` to the colour of
a letter `j`, at a colour `s`: for `c j = s` the result is the commutator of the Lie monomial of
the pattern, evaluated at the struts, with the strut of `j`; otherwise it is zero. -/
theorem graft_tree_struts (c : ι → S) {z : S} (hz : κ z = SiteKind.interval)
    (hc : ∀ i, κ (c i) = SiteKind.asterisk) (hzc : ∀ i, z ≠ c i) (m : FreeMagma ι) (s : S)
    (hs : κ s = SiteKind.asterisk) (j : ι) :
    graft κ s hs (tree κ c m) (of k κ (struts z (c j) (hzc j) 1))
      = if c j = s then
          FreeAlgebra.lift k (fun i => of k κ (struts z (c i) (hzc i) 1))
              (FreeLieAlgebra.toFreeAlgebra k ι (FreeLieAlgebra.monomial k ι m))
            * of k κ (struts z (c j) (hzc j) 1)
          - of k κ (struts z (c j) (hzc j) 1)
            * FreeAlgebra.lift k (fun i => of k κ (struts z (c i) (hzc i) 1))
              (FreeLieAlgebra.toFreeAlgebra k ι (FreeLieAlgebra.monomial k ι m))
        else 0 := by
  rw [← of_place_ofMagma κ c hz hc hzc m]
  exact graft_of_struts κ (ofMagma c m) hz
    (fun t ht => ofMagma_legs_some_eq_nil c
      (fun i => (ne_of_interval_of_asterisk κ ht (hc i)).symm) m) s hs (c j) (hzc j)

end TangleSpace

end Jacobi

end
