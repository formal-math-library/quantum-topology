import Canon.Lemmas.Jacobi.Restrict
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.Fuse

/-!
# Part sums respect the STU relation

If a function `g` of diagrams takes equal values on identified diagrams and respects the STU
relation, so does each of its part sums `Jacobi.TangleDiagram.partSum g k`: the colourings of
the diagram in which two neighbouring legs are merged are the colourings of the diagram that
give the two legs the same colour, and for them the part of that colour obeys the STU relation
while the other parts are the same; the colourings that give the two legs different colours have
the same parts in the diagram and in the diagram with the two legs exchanged.

## Main statements

* `Jacobi.TangleDiagram.isNodeColoring_fuse_iff`: the colourings of the diagram with two legs
  merged, read through `Jacobi.Diagram.fuseNode`.
* `Jacobi.TangleDiagram.iso_part_permLegs_of_ne`, `Jacobi.TangleDiagram.iso_part_permLegs_of_eq`:
  the parts of the diagram with two neighbouring legs exchanged.
* `Jacobi.TangleDiagram.iso_part_fuse_of_ne`, `Jacobi.TangleDiagram.iso_part_fuse_of_eq`: the
  parts of the diagram with two legs merged.
* `Jacobi.TangleDiagram.partSum_stu`: part sums respect the STU relation.
-/

namespace Jacobi

namespace Diagram

variable {V L : Type*} [DecidableEq L]

/-- The vertices and legs of a graph with two legs merged, as vertices and legs of the graph:
the new vertex stands for the leg `q` that has gone. -/
def fuseNode (q : L) : Option V ⊕ {l : L // l ≠ q} ≃ V ⊕ L where
  toFun
    | Sum.inl none => Sum.inr q
    | Sum.inl (some v) => Sum.inl v
    | Sum.inr l => Sum.inr l.1
  invFun
    | Sum.inl v => Sum.inl (some v)
    | Sum.inr l => if h : l = q then Sum.inl none else Sum.inr ⟨l, h⟩
  left_inv x := by
    rcases x with (_ | v) | ⟨l, hl⟩
    · simp
    · rfl
    · simp [hl]
  right_inv x := by
    rcases x with v | l
    · rfl
    · by_cases h : l = q
      · subst h; simp
      · simp [h]

/-- The new vertex stands for the leg `q`. -/
@[simp]
theorem fuseNode_none (q : L) : fuseNode (V := V) q (Sum.inl none) = Sum.inr q := rfl

/-- An old vertex stands for itself. -/
@[simp]
theorem fuseNode_some (q : L) (v : V) : fuseNode q (Sum.inl (some v)) = Sum.inl v := rfl

/-- A remaining leg stands for itself. -/
@[simp]
theorem fuseNode_inr (q : L) (l : {l : L // l ≠ q}) :
    fuseNode (V := V) q (Sum.inr l) = Sum.inr l.1 := rfl

/-- An old half-edge sits, in the graph with two legs merged, at the vertex or leg where it sat
before, except for the half-edge of the leg `p`, which sits at the new vertex. -/
theorem fuseNode_vertexOf_fuseEquiv (p q : L) (hpq : p ≠ q) (x : HalfEdge V L)
    (hx : x ≠ Sum.inr p) :
    fuseNode q (vertexOf (fuseEquiv p q hpq (Sum.inl x))) = vertexOf x := by
  rcases x with ⟨v, j⟩ | l
  · rfl
  · by_cases h : l = q
    · subst h
      rw [fuseEquiv_inl_inr_right]
      rfl
    · have h' : l ≠ p := fun h' => hx (by rw [h'])
      rw [fuseEquiv_inl_inr_of_ne p q hpq h h']
      rfl

/-- The half-edge of the leg `p` sits at the new vertex. -/
theorem fuseNode_vertexOf_fuseEquiv_left (p q : L) (hpq : p ≠ q) :
    fuseNode (V := V) q (vertexOf (fuseEquiv p q hpq (Sum.inl (Sum.inr p)))) = Sum.inr q := by
  rw [fuseEquiv_inl_inr_left]
  rfl

/-- For a colouring that gives the legs `p` and `q` the same colour, an old half-edge has, in
the graph with the two legs merged, the colour that it had. -/
theorem apply_fuseNode_vertexOf_fuseEquiv {ι : Type*} (p q : L) (hpq : p ≠ q) (c : V ⊕ L → ι)
    (hc : c (Sum.inr p) = c (Sum.inr q)) (x : HalfEdge V L) :
    c (fuseNode q (vertexOf (fuseEquiv p q hpq (Sum.inl x)))) = c (vertexOf x) := by
  by_cases hx : x = Sum.inr p
  · subst hx
    rw [fuseNode_vertexOf_fuseEquiv_left]
    exact hc.symm
  · rw [fuseNode_vertexOf_fuseEquiv p q hpq x hx]

end Diagram

namespace TangleDiagram

open Diagram

/-- A transposition of two elements that are not in a list fixes the list. -/
private theorem map_swap_of_notMem {α : Type*} [DecidableEq α] {p q : α} {l : List α} (hp : p ∉ l)
    (hq : q ∉ l) : l.map (Equiv.swap p q) = l := by
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun a ha => ?_
  exact Equiv.swap_apply_of_ne_of_ne (fun h => hp (h ▸ ha)) (fun h => hq (h ▸ ha))

/-- Exchanging two neighbouring members of a list without repetition does not change what a
partial map keeps of the list, when the map drops one of the two. -/
private theorem filterMap_map_swap_of_eq_none {α β : Type*} [DecidableEq α] (f : α → Option β)
    {p q : α}
    {l₁ l₂ : List α} (hn : (l₁ ++ p :: q :: l₂).Nodup) (h : f p = none ∨ f q = none) :
    ((l₁ ++ p :: q :: l₂).map (Equiv.swap p q)).filterMap f =
      (l₁ ++ p :: q :: l₂).filterMap f := by
  have hn' := hn
  rw [List.nodup_append] at hn'
  obtain ⟨-, hn2, hd⟩ := hn'
  have hp1 : p ∉ l₁ := fun hm => hd p hm p (by simp) rfl
  have hq1 : q ∉ l₁ := fun hm => hd q hm q (by simp) rfl
  rw [List.nodup_cons, List.nodup_cons] at hn2
  have hp2 : p ∉ l₂ := fun hm => hn2.1 (List.mem_cons_of_mem _ hm)
  have hq2 : q ∉ l₂ := hn2.2.1
  rw [List.map_append, List.map_cons, List.map_cons, map_swap_of_notMem hp1 hq1,
    map_swap_of_notMem hp2 hq2, Equiv.swap_apply_left, Equiv.swap_apply_right]
  simp only [List.filterMap_append, List.filterMap_cons]
  rcases h with h | h <;> rw [h]

variable {S : Type} {κ : S → SiteKind}

/-- The legs of a diagram at the sites other than the site of a given leg do not contain it. -/
private theorem notMem_legs_of_mem_legs (D : TangleDiagram S) {s t : S} (hst : t ≠ s) {p : D.L}
    (hp : p ∈ D.legs s) : p ∉ D.legs t := fun h =>
  D.legs_disjoint t s hst h hp

/-- The bijection of half-edges given by the identities is the identity. -/
private theorem halfEdgeEquiv_refl_apply {V L : Type*} (x : HalfEdge V L) :
    halfEdgeEquiv (Equiv.refl V) (Equiv.refl L) x = x := by
  rcases x with ⟨v, j⟩ | l <;> rfl

/-- Two restricted diagrams are identified as soon as bijections of their vertices and legs are
covered by a map of the half-edges of the ambient diagrams that commutes with the pairings on the
first part, and carry the lists of legs to lists placing the legs in the same way. -/
private theorem Iso.of_restrict {D E : TangleDiagram S} {P : D.V ⊕ D.L → Prop}
    {dP : DecidablePred P}
    {hP : D.IsPart P} {Q : E.V ⊕ E.L → Prop} {dQ : DecidablePred Q} {hQ : E.IsPart Q}
    (f : {v : D.V // P (Sum.inl v)} ≃ {w : E.V // Q (Sum.inl w)})
    (g : {l : D.L // P (Sum.inr l)} ≃ {m : E.L // Q (Sum.inr m)})
    (φ : HalfEdge D.V D.L → HalfEdge E.V E.L)
    (hφ : ∀ x, E.partIncl Q (halfEdgeEquiv f g x) = φ (D.partIncl P x))
    (hpair : ∀ x : HalfEdge {v : D.V // P (Sum.inl v)} {l : D.L // P (Sum.inr l)},
      E.graph.pair (φ (D.partIncl P x)) = φ (D.graph.pair (D.partIncl P x)))
    (hlegs : ∀ s, (κ s).SameLegs ((E.restrict Q hQ).legs s) (((D.restrict P hP).legs s).map g)) :
    Iso κ (D.restrict P hP) (E.restrict Q hQ) := by
  refine Iso.of_pair (D := D.restrict P hP) (E := E.restrict Q hQ) f g (fun x => ?_) hlegs
  apply E.partIncl_injective Q
  have h1 := E.partIncl_restrictGraph_pair Q hQ (halfEdgeEquiv f g x)
  have h2 := D.partIncl_restrictGraph_pair P hP x
  have h3 := hφ ((D.restrictGraph P hP).pair x)
  exact h1.trans ((congrArg _ (hφ x)).trans ((hpair x).trans ((congrArg φ h2.symm).trans h3.symm)))

/-- Exchanging two neighbouring legs does not change a part of a diagram that does not contain
both of them. -/
theorem iso_part_permLegs_of_ne (D : TangleDiagram S) {s : S} {l₁ l₂ : List D.L} {p q : D.L}
    (hl : D.legs s = l₁ ++ p :: q :: l₂) {ι : Type*} [DecidableEq ι] (c : D.V ⊕ D.L → ι)
    (hc : D.IsNodeColoring c) (i : ι) (hi : c (Sum.inr p) ≠ i ∨ c (Sum.inr q) ≠ i) :
    Iso κ (D.part c hc i) ((D.permLegs (Equiv.swap p q)).part c hc i) := by
  have hp : p ∈ D.legs s := by rw [hl]; simp
  have hq : q ∈ D.legs s := by rw [hl]; simp
  refine Iso.of_restrict (D := D) (E := D.permLegs (Equiv.swap p q)) (Equiv.refl _) (Equiv.refl _)
    id (fun x => ?_) (fun x => rfl) (fun t => ?_)
  · rcases x with ⟨v, j⟩ | l <;> rfl
  · refine SiteKind.SameLegs.of_eq _ (Eq.trans ?_ (List.map_id _).symm)
    show ((D.legs t).map (Equiv.swap p q)).filterMap _ = (D.legs t).filterMap _
    by_cases hts : t = s
    · subst hts
      rw [hl]
      refine filterMap_map_swap_of_eq_none _ (hl ▸ D.legs_nodup t) ?_
      rcases hi with hi | hi
      · exact Or.inl (dif_neg hi)
      · exact Or.inr (dif_neg hi)
    · rw [map_swap_of_notMem (D.notMem_legs_of_mem_legs hts hp)
        (D.notMem_legs_of_mem_legs hts hq)]
      rfl

/-- A transposition of two members of a subtype commutes with keeping the members of the subtype
in a list. -/
private theorem filterMap_map_swap_of_mem {α : Type*} [DecidableEq α] (P : α → Prop)
    {dP : DecidablePred P}
    {dS : DecidableEq {a // P a}} {p q : α} (hp : P p) (hq : P q) (l : List α) :
    (l.map (Equiv.swap p q)).filterMap
        (fun a => if h : P a then some (⟨a, h⟩ : {a // P a}) else none) =
      (l.filterMap fun a => if h : P a then some (⟨a, h⟩ : {a // P a}) else none).map
        (Equiv.swap ⟨p, hp⟩ ⟨q, hq⟩) := by
  rw [List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun a _ => ?_
  show (if h : P (Equiv.swap p q a) then some (⟨Equiv.swap p q a, h⟩ : {a // P a}) else none) =
    Option.map (Equiv.swap (⟨p, hp⟩ : {a // P a}) ⟨q, hq⟩) (if h : P a then some ⟨a, h⟩ else none)
  by_cases hap : a = p
  · subst hap
    rw [dif_pos hp, Option.map_some, Equiv.swap_apply_left]
    simp [hq]
  · by_cases haq : a = q
    · subst haq
      rw [dif_pos hq, Option.map_some, Equiv.swap_apply_right]
      simp [hp]
    · rw [Equiv.swap_apply_of_ne_of_ne hap haq]
      by_cases h : P a
      · rw [dif_pos h, Option.map_some, Equiv.swap_apply_of_ne_of_ne]
        · exact fun h' => hap (congrArg Subtype.val h')
        · exact fun h' => haq (congrArg Subtype.val h')
      · rw [dif_neg h, Option.map_none]

/-- The half-edges of a part of a diagram with its legs renamed are included as in the
diagram. -/
private theorem partIncl_permLegs (D : TangleDiagram S) (σ : Equiv.Perm D.L) (P : D.V ⊕ D.L → Prop)
    (x : HalfEdge {v : D.V // P (Sum.inl v)} {l : D.L // P (Sum.inr l)}) :
    (D.permLegs σ).partIncl P x = D.partIncl P x := by
  rcases x with ⟨v, j⟩ | l <;> rfl

/-- Renaming the legs in the lists of a diagram does not change the graph of a part. -/
private theorem restrictGraph_permLegs (D : TangleDiagram S) (σ : Equiv.Perm D.L)
    (P : D.V ⊕ D.L → Prop)
    (hP : D.IsPart P) : (D.permLegs σ).restrictGraph P hP = D.restrictGraph P hP := by
  refine Diagram.ext fun x => D.partIncl_injective P ?_
  have h1 : (D.permLegs σ).partIncl P (((D.permLegs σ).restrictGraph P hP).pair x) =
      D.graph.pair ((D.permLegs σ).partIncl P x) :=
    (D.permLegs σ).partIncl_restrictGraph_pair P hP x
  have h2 : D.graph.pair ((D.permLegs σ).partIncl P x) = D.graph.pair (D.partIncl P x) :=
    congrArg (fun y => D.graph.pair y) (partIncl_permLegs D σ P x)
  exact (partIncl_permLegs D σ P _).symm.trans
    (h1.trans (h2.trans (D.partIncl_restrictGraph_pair P hP x).symm))

/-- Exchanging two neighbouring legs of a diagram exchanges them in the part that contains both
of them. -/
theorem iso_part_permLegs_of_eq (D : TangleDiagram S) {p q : D.L} {ι : Type*} [DecidableEq ι]
    (c : D.V ⊕ D.L → ι) (hc : D.IsNodeColoring c) (i : ι) (hp : c (Sum.inr p) = i)
    (hq : c (Sum.inr q) = i) :
    Iso κ ((D.part c hc i).permLegs (Equiv.swap (⟨p, hp⟩ : (D.part c hc i).L) ⟨q, hq⟩))
      ((D.permLegs (Equiv.swap p q)).part c hc i) := by
  refine Iso.of_pair (Equiv.refl _) (Equiv.refl _) (fun x => ?_) (fun t => ?_)
  · have e : ((D.permLegs (Equiv.swap p q)).part c hc i).graph = (D.part c hc i).graph :=
      restrictGraph_permLegs D _ _ _
    exact (congrArg (fun y => ((D.permLegs (Equiv.swap p q)).part c hc i).graph.pair y)
      (halfEdgeEquiv_refl_apply x)).trans ((congrArg (fun G => Diagram.pair G x) e).trans
        (halfEdgeEquiv_refl_apply _).symm)
  · refine SiteKind.SameLegs.of_eq _ (Eq.trans ?_ (List.map_id _).symm)
    exact filterMap_map_swap_of_mem (fun l : D.L => c (Sum.inr l) = i) hp hq (D.legs t)


/-- The colourings of a diagram with two legs merged that are constant along the edges are the
colourings of the diagram that are constant along the edges and give the two legs the same
colour. -/
theorem isNodeColoring_fuse_iff (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) {ι : Type*}
    (c : D.V ⊕ D.L → ι) :
    (D.fuse p q hpq).IsNodeColoring (fun a => c (fuseNode q a)) ↔
      D.IsNodeColoring c ∧ c (Sum.inr p) = c (Sum.inr q) := by
  constructor
  · intro h
    have hc : c (Sum.inr p) = c (Sum.inr q) := by
      have h0 := h (Sum.inl (none, 0))
      rw [fuse_pair_none_zero] at h0
      exact h0
    refine ⟨fun x => ?_, hc⟩
    have hx := h (fuseEquiv p q hpq (Sum.inl x))
    rw [fuse_pair_emb] at hx
    rw [← apply_fuseNode_vertexOf_fuseEquiv p q hpq c hc,
      ← apply_fuseNode_vertexOf_fuseEquiv p q hpq c hc x]
    exact hx
  · rintro ⟨h, hc⟩ z
    rcases fuse_cases D hpq z with ⟨x, rfl⟩ | rfl | rfl
    · rw [fuse_pair_emb]
      show c (fuseNode q (vertexOf (fuseEquiv p q hpq (Sum.inl (D.graph.pair x))))) =
        c (fuseNode q (vertexOf (fuseEquiv p q hpq (Sum.inl x))))
      rw [apply_fuseNode_vertexOf_fuseEquiv p q hpq c hc,
        apply_fuseNode_vertexOf_fuseEquiv p q hpq c hc]
      exact h x
    · exact (congrArg (fun y => c (fuseNode q (vertexOf y))) (fuse_pair_none_zero D hpq)).trans hc
    · exact (congrArg (fun y => c (fuseNode q (vertexOf y))) (fuse_pair_leg D hpq)).trans hc.symm

/-- A part of a diagram that contains neither of two legs is a part of the diagram with the two
legs merged. -/
theorem iso_part_fuse_of_ne (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) {ι : Type*}
    [DecidableEq ι] (c : D.V ⊕ D.L → ι) (hc : D.IsNodeColoring c)
    (hc' : (D.fuse p q hpq).IsNodeColoring fun a => c (fuseNode q a)) (i : ι)
    (hp : c (Sum.inr p) ≠ i) (hq : c (Sum.inr q) ≠ i) :
    Iso κ (D.part c hc i) ((D.fuse p q hpq).part (fun a => c (fuseNode q a)) hc' i) := by
  let f : {v : D.V // c (Sum.inl v) = i} ≃
      {w : Option D.V // c (fuseNode q (Sum.inl w)) = i} :=
    { toFun := fun v => ⟨some v.1, v.2⟩
      invFun := fun w => match w with
        | ⟨some v, h⟩ => ⟨v, h⟩
        | ⟨none, h⟩ => absurd h hq
      left_inv := fun v => rfl
      right_inv := fun w => by
        rcases w with ⟨_ | v, h⟩
        · exact absurd h hq
        · rfl }
  let g : {l : D.L // c (Sum.inr l) = i} ≃
      {m : {l : D.L // l ≠ q} // c (fuseNode (V := D.V) q (Sum.inr m)) = i} :=
    { toFun := fun l => ⟨⟨l.1, fun h => hq (h ▸ l.2)⟩, l.2⟩
      invFun := fun m => ⟨m.1.1, m.2⟩
      left_inv := fun l => rfl
      right_inv := fun m => rfl }
  refine Iso.of_restrict (D := D) (E := D.fuse p q hpq) f g
    (fun x => fuseEquiv p q hpq (Sum.inl x)) (fun x => ?_) (fun x => fuse_pair_emb D hpq _)
    (fun t => ?_)
  · rcases x with ⟨v, j⟩ | l
    · rfl
    · have h1 : l.1 ≠ q := fun h => hq (h ▸ l.2)
      have h2 : l.1 ≠ p := fun h => hp (h ▸ l.2)
      exact (fuseEquiv_inl_inr_of_ne p q hpq h1 h2).symm
  · refine SiteKind.SameLegs.of_eq _ ?_
    show ((D.legs t).filterMap fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q})
        else none).filterMap
        (fun m => if h : c (fuseNode (V := D.V) q (Sum.inr m)) = i then
          some (⟨m, h⟩ : {m : {l : D.L // l ≠ q} // c (fuseNode (V := D.V) q (Sum.inr m)) = i})
          else none) =
      ((D.legs t).filterMap fun l => if h : c (Sum.inr l) = i then
        some (⟨l, h⟩ : {l : D.L // c (Sum.inr l) = i}) else none).map g
    rw [List.filterMap_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun a _ => ?_
    by_cases ha : a = q
    · subst ha
      simp [hq]
    · by_cases hi : c (Sum.inr a) = i
      · simp [ha, hi]
        rfl
      · simp [ha, hi]

/-- The part of a diagram that contains two legs, with the two legs merged, is a part of the
diagram with the two legs merged. -/
theorem iso_part_fuse_of_eq (D : TangleDiagram S) {p q : D.L} (hpq : p ≠ q) {ι : Type*}
    [DecidableEq ι] (c : D.V ⊕ D.L → ι) (hc : D.IsNodeColoring c)
    (hc' : (D.fuse p q hpq).IsNodeColoring fun a => c (fuseNode q a)) (i : ι)
    (hp : c (Sum.inr p) = i) (hq : c (Sum.inr q) = i)
    (hpq' : (⟨p, hp⟩ : (D.part c hc i).L) ≠ ⟨q, hq⟩) :
    Iso κ ((D.part c hc i).fuse ⟨p, hp⟩ ⟨q, hq⟩ hpq')
      ((D.fuse p q hpq).part (fun a => c (fuseNode q a)) hc' i) := by
  let f : Option {v : D.V // c (Sum.inl v) = i} ≃
      {w : Option D.V // c (fuseNode q (Sum.inl w)) = i} :=
    { toFun := fun v => match v with
        | none => ⟨none, hq⟩
        | some v => ⟨some v.1, v.2⟩
      invFun := fun w => match w with
        | ⟨some v, h⟩ => some ⟨v, h⟩
        | ⟨none, _⟩ => none
      left_inv := fun v => by rcases v with _ | v <;> rfl
      right_inv := fun w => by rcases w with ⟨_ | v, h⟩ <;> rfl }
  let g : {l : {l : D.L // c (Sum.inr l) = i} // l ≠ ⟨q, hq⟩} ≃
      {m : {l : D.L // l ≠ q} // c (fuseNode (V := D.V) q (Sum.inr m)) = i} :=
    { toFun := fun l => ⟨⟨l.1.1, fun h => l.2 (Subtype.ext h)⟩, l.1.2⟩
      invFun := fun m => ⟨⟨m.1.1, m.2⟩, fun h => m.1.2 (congrArg Subtype.val h)⟩
      left_inv := fun l => rfl
      right_inv := fun m => rfl }
  -- the half-edges of the part, in the diagram with the two legs merged
  have comm : ∀ x : HalfEdge {v : D.V // c (Sum.inl v) = i} {l : D.L // c (Sum.inr l) = i},
      (D.fuse p q hpq).partIncl (fun a => c (fuseNode q a) = i)
        (halfEdgeEquiv f g (fuseEquiv (⟨p, hp⟩ : {l : D.L // c (Sum.inr l) = i}) ⟨q, hq⟩ hpq'
          (Sum.inl x))) =
      fuseEquiv p q hpq (Sum.inl (D.partIncl (fun a => c a = i) x)) := by
    intro x
    rcases x with ⟨v, j⟩ | l
    · rfl
    · by_cases h1 : l = ⟨q, hq⟩
      · subst h1
        rw [fuseEquiv_inl_inr_right]
        exact (fuseEquiv_inl_inr_right p q hpq).symm
      · by_cases h2 : l = ⟨p, hp⟩
        · subst h2
          rw [fuseEquiv_inl_inr_left]
          exact (fuseEquiv_inl_inr_left p q hpq).symm
        · rw [fuseEquiv_inl_inr_of_ne _ _ hpq' h1 h2]
          exact (fuseEquiv_inl_inr_of_ne p q hpq (fun h => h1 (Subtype.ext h))
            (fun h => h2 (Subtype.ext h))).symm
  refine Iso.of_fuse (D := D.part c hc i)
    (E := (D.fuse p q hpq).part (fun a => c (fuseNode q a)) hc' i) hpq' f g (fun x => ?_) ?_
    (fun t => ?_)
  · apply (D.fuse p q hpq).partIncl_injective (fun a => c (fuseNode q a) = i)
    have h1 := (D.fuse p q hpq).partIncl_restrictGraph_pair (fun a => c (fuseNode q a) = i)
      (hc'.isPart i) (halfEdgeEquiv f g (fuseEquiv (⟨p, hp⟩ : {l : D.L // c (Sum.inr l) = i})
        ⟨q, hq⟩ hpq' (Sum.inl x)))
    have h2 := D.partIncl_restrictGraph_pair (fun a => c a = i) (hc.isPart i) x
    exact h1.trans ((congrArg _ (comm x)).trans ((fuse_pair_emb D hpq _).trans
      ((congrArg (fun y => fuseEquiv p q hpq (Sum.inl y)) h2.symm).trans (comm _).symm)))
  · apply (D.fuse p q hpq).partIncl_injective (fun a => c (fuseNode q a) = i)
    have h1 := (D.fuse p q hpq).partIncl_restrictGraph_pair (fun a => c (fuseNode q a) = i)
      (hc'.isPart i) (Sum.inl (f none, 0))
    exact h1.trans (fuse_pair_none_zero D hpq)
  · refine SiteKind.SameLegs.of_eq _ ?_
    show ((D.legs t).filterMap fun l => if h : l ≠ q then some (⟨l, h⟩ : {l : D.L // l ≠ q})
        else none).filterMap
        (fun m => if h : c (fuseNode (V := D.V) q (Sum.inr m)) = i then
          some (⟨m, h⟩ : {m : {l : D.L // l ≠ q} // c (fuseNode (V := D.V) q (Sum.inr m)) = i})
          else none) =
      (((D.legs t).filterMap fun l => if h : c (Sum.inr l) = i then
        some (⟨l, h⟩ : {l : D.L // c (Sum.inr l) = i}) else none).filterMap
        fun l => if h : l ≠ ⟨q, hq⟩ then
          some (⟨l, h⟩ : {l : {l : D.L // c (Sum.inr l) = i} // l ≠ ⟨q, hq⟩}) else none).map g
    rw [List.filterMap_filterMap, List.filterMap_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun a _ => ?_
    by_cases ha : a = q
    · subst ha
      simp [hq]
    · by_cases hi : c (Sum.inr a) = i
      · simp [ha, hi]
        rfl
      · simp [ha, hi]

variable {R : Type*} [CommRing R] (g : TangleDiagram S → R)

/-- The summand of a part sum at a colouring: the product of the values of `g` on the parts when
the colouring is constant along the edges, and zero otherwise. -/
private def partTerm (k : ℕ) (D : TangleDiagram S) (c : D.V ⊕ D.L → Fin k) : R :=
  if h : D.IsNodeColoring c then ∏ i, g (D.part c h i) else 0

/-- A part sum is the sum of its summands over all colourings. -/
private theorem partSum_eq_sum_partTerm (k : ℕ) (D : TangleDiagram S) :
    partSum g k D = ∑ c : D.V ⊕ D.L → Fin k, partTerm g k D c := rfl

/-- The summand at a colouring that is constant along the edges. -/
private theorem partTerm_of {k : ℕ} {D : TangleDiagram S} {c : D.V ⊕ D.L → Fin k}
    (h : D.IsNodeColoring c) : partTerm g k D c = ∏ i, g (D.part c h i) := dif_pos h

/-- The summand at a colouring that is not constant along the edges is zero. -/
private theorem partTerm_of_not {k : ℕ} {D : TangleDiagram S} {c : D.V ⊕ D.L → Fin k}
    (h : ¬ D.IsNodeColoring c) : partTerm g k D c = 0 := dif_neg h

/-- The STU relation for the summands of the part sums: a colouring of the diagram with two
legs merged is a colouring of the diagram that gives the two legs the same colour. -/
private theorem partTerm_stu (hiso : ∀ D E : TangleDiagram S, Iso κ D E → g E = g D)
    (hstu : ∀ (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q),
      (κ s = SiteKind.interval ∨ κ s = SiteKind.circle) → D.legs s = l₁ ++ p :: q :: l₂ →
      g (D.fuse p q hpq) = g D - g (D.permLegs (Equiv.swap p q)))
    (k : ℕ) (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) (c : D.V ⊕ D.L → Fin k) :
    partTerm g k (D.fuse p q hpq) (fun a => c (fuseNode q a)) =
      partTerm g k D c - partTerm g k (D.permLegs (Equiv.swap p q)) c := by
  by_cases hc : D.IsNodeColoring c
  · have t2 : partTerm g k (D.permLegs (Equiv.swap p q)) c =
        ∏ i, g ((D.permLegs (Equiv.swap p q)).part c hc i) := dif_pos hc
    rw [partTerm_of g hc, t2]
    by_cases hpq' : c (Sum.inr p) = c (Sum.inr q)
    · have hc' : (D.fuse p q hpq).IsNodeColoring (fun a => c (fuseNode q a)) :=
        (isNodeColoring_fuse_iff D hpq c).2 ⟨hc, hpq'⟩
      rw [partTerm_of g hc']
      obtain ⟨i₀, hq⟩ : ∃ i₀, c (Sum.inr q) = i₀ := ⟨_, rfl⟩
      have hp : c (Sum.inr p) = i₀ := hpq'.trans hq
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ (fun i => g (D.part c hc i)) (Finset.mem_univ i₀),
        ← Finset.mul_prod_erase Finset.univ
          (fun i => g ((D.permLegs (Equiv.swap p q)).part c hc i)) (Finset.mem_univ i₀)]
      have e1 : ∀ i ∈ Finset.univ.erase i₀,
          g ((D.fuse p q hpq).part (fun a => c (fuseNode q a)) hc' i) = g (D.part c hc i) :=
        fun i hi => hiso _ _ (iso_part_fuse_of_ne D hpq c hc hc' i
          (fun h => Finset.ne_of_mem_erase hi (h.symm.trans hp))
          (fun h => Finset.ne_of_mem_erase hi (h.symm.trans hq)))
      have e2 : ∀ i ∈ Finset.univ.erase i₀,
          g ((D.permLegs (Equiv.swap p q)).part c hc i) = g (D.part c hc i) :=
        fun i hi => hiso _ _ (iso_part_permLegs_of_ne D hl c hc i
          (Or.inl fun h => Finset.ne_of_mem_erase hi (h.symm.trans hp)))
      rw [Finset.prod_congr rfl e1, Finset.prod_congr rfl e2]
      have hne : (⟨p, hp⟩ : (D.part c hc i₀).L) ≠ ⟨q, hq⟩ := fun h =>
        hpq (congrArg Subtype.val h)
      have e3 : g ((D.fuse p q hpq).part (fun a => c (fuseNode q a)) hc' i₀) =
          g ((D.part c hc i₀).fuse ⟨p, hp⟩ ⟨q, hq⟩ hne) :=
        hiso _ _ (iso_part_fuse_of_eq D hpq c hc hc' i₀ hp hq hne)
      have e4 : g ((D.permLegs (Equiv.swap p q)).part c hc i₀) =
          g ((D.part c hc i₀).permLegs (Equiv.swap ⟨p, hp⟩ ⟨q, hq⟩)) :=
        hiso _ _ (iso_part_permLegs_of_eq D c hc i₀ hp hq)
      have hlegs : (D.part c hc i₀).legs s =
          (l₁.filterMap fun l => if h : c (Sum.inr l) = i₀ then
            some (⟨l, h⟩ : {l : D.L // c (Sum.inr l) = i₀}) else none) ++
          ⟨p, hp⟩ :: ⟨q, hq⟩ :: (l₂.filterMap fun l => if h : c (Sum.inr l) = i₀ then
            some (⟨l, h⟩ : {l : D.L // c (Sum.inr l) = i₀}) else none) := by
        show (D.legs s).filterMap _ = _
        rw [hl, List.filterMap_append, List.filterMap_cons_some (dif_pos hp),
          List.filterMap_cons_some (dif_pos hq)]
      have e5 := hstu (D.part c hc i₀) s _ _ ⟨p, hp⟩ ⟨q, hq⟩ hne hs hlegs
      rw [e3, e4, e5]
      ring
    · have hc' : ¬ (D.fuse p q hpq).IsNodeColoring (fun a => c (fuseNode q a)) := fun h =>
        hpq' ((isNodeColoring_fuse_iff D hpq c).1 h).2
      rw [partTerm_of_not g hc']
      have e : ∀ i ∈ Finset.univ,
          g ((D.permLegs (Equiv.swap p q)).part c hc i) = g (D.part c hc i) :=
        fun i _ => hiso _ _ (iso_part_permLegs_of_ne D hl c hc i (by
          by_contra h
          rw [not_or, not_not, not_not] at h
          exact hpq' (h.1.trans h.2.symm)))
      rw [Finset.prod_congr rfl e, sub_self]
  · have t2 : partTerm g k (D.permLegs (Equiv.swap p q)) c = 0 := dif_neg hc
    have hc' : ¬ (D.fuse p q hpq).IsNodeColoring (fun a => c (fuseNode q a)) := fun h =>
      hc ((isNodeColoring_fuse_iff D hpq c).1 h).1
    rw [partTerm_of_not g hc', partTerm_of_not g hc, t2, sub_zero]

/-- Part sums respect the STU relation. -/
theorem partSum_stu (hiso : ∀ D E : TangleDiagram S, Iso κ D E → g E = g D)
    (hstu : ∀ (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q),
      (κ s = SiteKind.interval ∨ κ s = SiteKind.circle) → D.legs s = l₁ ++ p :: q :: l₂ →
      g (D.fuse p q hpq) = g D - g (D.permLegs (Equiv.swap p q)))
    (k : ℕ) (D : TangleDiagram S) (s : S) (l₁ l₂ : List D.L) (p q : D.L) (hpq : p ≠ q)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (hl : D.legs s = l₁ ++ p :: q :: l₂) :
    partSum g k (D.fuse p q hpq) =
      partSum g k D - partSum g k (D.permLegs (Equiv.swap p q)) := by
  have e1 : partSum g k (D.fuse p q hpq) = ∑ c : D.V ⊕ D.L → Fin k,
      partTerm g k (D.fuse p q hpq) (fun a => c (fuseNode q a)) :=
    (Fintype.sum_equiv (((fuseNode q).arrowCongr (Equiv.refl (Fin k))).symm) _ _
      (fun c => rfl)).symm
  have e3 : partSum g k (D.permLegs (Equiv.swap p q)) = ∑ c : D.V ⊕ D.L → Fin k,
      partTerm g k (D.permLegs (Equiv.swap p q)) c := rfl
  rw [e1, e3, partSum_eq_sum_partTerm g k D]
  exact (Finset.sum_congr rfl fun c _ =>
    partTerm_stu g hiso hstu k D s l₁ l₂ p q hpq hs hl c).trans (Finset.sum_sub_distrib _ _)

end TangleDiagram

end Jacobi
