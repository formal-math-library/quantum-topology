/-
The free part of a diagram with a new leg on the extra strand.
-/
import Canon.Lemmas.Jacobi.Forest.AttachStar
import Canon.Lemmas.Jacobi.Forest.FreePart

/-!
# The free part of a diagram with a new leg on the extra strand

Attaching a new leg on the extra strand `*` to the edge at a leg `l` of a Jacobi diagram on `m`
strands joins the connected component of `l` to `*` and leaves the other components alone: the
free part of the new diagram is the diagram made of the components that do not contain `l`.

## Main results

* `Jacobi.TangleDiagram.iso_restrict_stack_left`, `iso_away_stack_left`: a part of a stack of two
  diagrams that does not meet the second one is a part of the first one.
* `Jacobi.TangleDiagram.iso_away_freePart_attachStar`: the free part of `D.attachStar j l` is
  `D.away (· = l)`.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type} {κ : S → SiteKind}

/-- Keeping the elements with a property `P` of a list of elements of a first type followed by
elements of a second type, when `P` excludes the second type, is keeping the elements of the first
list with the corresponding property. -/
theorem filterMap_append_map_inl_inr {A B : Type*} (P : A ⊕ B → Prop) {dP : DecidablePred P}
    (Q : A → Prop) {dQ : DecidablePred Q} (hPQ : ∀ a, P (Sum.inl a) ↔ Q a)
    (hB : ∀ b, ¬ P (Sum.inr b)) (g : {a // Q a} → {x // P x})
    (hg : ∀ a, (g a).1 = Sum.inl a.1) (l : List A) (l' : List B) :
    (l.map Sum.inl ++ l'.map Sum.inr).filterMap
        (fun x => if h : P x then some (⟨x, h⟩ : {x // P x}) else none) =
      (l.filterMap fun a => if h : Q a then some (⟨a, h⟩ : {a // Q a}) else none).map g := by
  have h2 : (l'.map Sum.inr).filterMap
      (fun x => if h : P x then some (⟨x, h⟩ : {x // P x}) else none) = [] :=
    List.filterMap_eq_nil_iff.mpr fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact dif_neg (hB y)
  rw [List.filterMap_append, h2, List.append_nil, List.filterMap_map, List.map_filterMap]
  refine List.filterMap_congr fun a _ => ?_
  by_cases ha : Q a
  · have ha' : P (Sum.inl a) := (hPQ a).2 ha
    simp only [Function.comp_apply, dif_pos ha, dif_pos ha', Option.map_some]
    exact congrArg some (Subtype.ext (hg ⟨a, ha⟩).symm)
  · have ha' : ¬ P (Sum.inl a) := fun h => ha ((hPQ a).1 h)
    simp only [Function.comp_apply, dif_neg ha, dif_neg ha', Option.map_none]

/-- A part of a stack of two diagrams that contains no vertex and no leg of the second one is
the part of the first diagram with the same vertices and legs. -/
theorem iso_restrict_stack_left (D E : TangleDiagram S)
    (Q : D.V ⊕ D.L → Prop) {dQ : DecidablePred Q} (hQ : D.IsPart Q)
    (P : (D.stack E).V ⊕ (D.stack E).L → Prop) {dP : DecidablePred P}
    (hP : (D.stack E).IsPart P) (hPQ : ∀ a, P (Sum.map Sum.inl Sum.inl a) ↔ Q a)
    (hE : ∀ b, ¬ P (Sum.map Sum.inr Sum.inr b)) :
    Iso κ (D.restrict Q hQ) ((D.stack E).restrict P hP) := by
  let f : {v : D.V // Q (Sum.inl v)} ≃ {v : D.V ⊕ E.V // P (Sum.inl v)} :=
    { toFun := fun v => ⟨Sum.inl v.1, (hPQ (Sum.inl v.1)).2 v.2⟩
      invFun := fun w => match w with
        | ⟨Sum.inl v, h⟩ => ⟨v, (hPQ (Sum.inl v)).1 h⟩
        | ⟨Sum.inr v, h⟩ => absurd h (hE (Sum.inl v))
      left_inv := fun v => rfl
      right_inv := fun w => by
        rcases w with ⟨v | v, h⟩
        · rfl
        · exact absurd h (hE (Sum.inl v)) }
  let g : {x : D.L // Q (Sum.inr x)} ≃ {x : D.L ⊕ E.L // P (Sum.inr x)} :=
    { toFun := fun x => ⟨Sum.inl x.1, (hPQ (Sum.inr x.1)).2 x.2⟩
      invFun := fun y => match y with
        | ⟨Sum.inl x, h⟩ => ⟨x, (hPQ (Sum.inr x)).1 h⟩
        | ⟨Sum.inr x, h⟩ => absurd h (hE (Sum.inr x))
      left_inv := fun x => rfl
      right_inv := fun y => by
        rcases y with ⟨x | x, h⟩
        · rfl
        · exact absurd h (hE (Sum.inr x)) }
  have hincl : ∀ x : HalfEdge {v : D.V // Q (Sum.inl v)} {x : D.L // Q (Sum.inr x)},
      (D.stack E).partIncl P (halfEdgeEquiv f g x) =
        sumEquiv D.V E.V D.L E.L (Sum.inl (D.partIncl Q x)) := by
    rintro (⟨v, i⟩ | x) <;> rfl
  refine Iso.of_pair f g (fun x => ?_) fun s => ?_
  · apply (D.stack E).partIncl_injective P
    refine ((D.stack E).partIncl_restrictGraph_pair P hP (halfEdgeEquiv f g x)).trans ?_
    refine (congrArg (D.stack E).graph.pair (hincl x)).trans ?_
    refine (sum_pair_inl D.graph E.graph _).trans ?_
    refine (congrArg (fun z => sumEquiv D.V E.V D.L E.L (Sum.inl z))
      (D.partIncl_restrictGraph_pair Q hQ x).symm).trans ?_
    exact (hincl _).symm
  · exact SiteKind.SameLegs.of_eq _ (filterMap_append_map_inl_inr (fun x => P (Sum.inr x))
      (fun x => Q (Sum.inr x)) (fun x => hPQ (Sum.inr x)) (fun y => hE (Sum.inr y)) g
      (fun _ => rfl) (D.legs s) (E.legs s))

/-- The part of a stack of two diagrams away from a set of legs to which the whole second
diagram is joined is the part of the first diagram away from its legs of the set. -/
theorem iso_away_stack_left (D E : TangleDiagram S) (A : (D.stack E).L → Prop)
    (hE : ∀ b : E.V ⊕ E.L, (D.stack E).Touches A (Sum.map Sum.inr Sum.inr b)) :
    Iso κ (D.away fun x => A (Sum.inl x)) ((D.stack E).away A) :=
  iso_restrict_stack_left D E _ _ _ _
    (fun a => by rw [propext (touches_stack_inl D E A a)])
    fun b h => (eq_iff_iff.mp h).mp (hE b)

section attachStar

variable {m : ℕ} (D : TangleDiagram (Fin m)) (j : Fin m) (l : D.L)

/-- The part of a diagram on the strands away from a set of legs is the same with or without
the extra strand `*`. -/
theorem iso_away_dropStar_addStar (κ : Fin m → SiteKind) (B : D.L → Prop)
    (h : (D.addStar.away B).legs (Sum.inr ()) = []) :
    Iso κ (D.away B) ((D.addStar.away B).dropStar h) := by
  have e : ∀ y : HalfEdge (D.away B).V (D.away B).L,
      halfEdgeEquiv (Equiv.refl _) (Equiv.refl _) y = y := fun y => by
    rw [halfEdgeEquiv_refl]
    rfl
  have hi : ∀ y : HalfEdge (D.away B).V (D.away B).L,
      D.addStar.partIncl (fun a => D.Touches B a = False) y =
        D.partIncl (fun a => D.Touches B a = False) y := by
    rintro (⟨v, i⟩ | x) <;> rfl
  refine Iso.of_pair (Equiv.refl _) (Equiv.refl _) (fun x => ?_) fun s => ?_
  · apply D.partIncl_injective (fun a => D.Touches B a = False)
    refine (congrArg _ (congrArg _ (e x))).trans ?_
    refine (hi _).symm.trans ?_
    refine (D.addStar.partIncl_restrictGraph_pair (fun a => D.Touches B a = False)
      ((D.addStar.isNodeColoring_touches B).isPart False) x).trans ?_
    refine (congrArg D.graph.pair (hi x)).trans ?_
    refine (D.partIncl_restrictGraph_pair (fun a => D.Touches B a = False)
      ((D.isNodeColoring_touches B).isPart False) x).symm.trans ?_
    exact congrArg _ (e _).symm
  · exact SiteKind.SameLegs.of_eq _ <|
      (congrArg (List.filterMap _) (addStar_legs_inl D s)).trans (List.map_id _).symm

/-- In a diagram with a new leg on `*` attached at the leg `l`, the leg `l` is joined to the new
leg. -/
theorem linked_attachStarLeg_attachStarNew :
    (D.attachStar j l).graph.Linked (Sum.inr (D.attachStarLeg j l l))
      (Sum.inr (D.attachStarNew j l)) := by
  have h0 := (D.attachStar j l).graph.linked_pair (Sum.inl (none, 0))
  have h1 := (D.attachStar j l).graph.linked_pair (Sum.inl (none, 1))
  have e0 : (D.attachStar j l).graph.pair (Sum.inl (none, 0)) =
      Sum.inr (D.attachStarLeg j l l) :=
    fuse_pair_none_zero (D.addStar.stack (Forest.strut j)) Sum.inl_ne_inr
  have e1 : (D.attachStar j l).graph.pair (Sum.inl (none, 1)) =
      Sum.inr (D.attachStarNew j l) :=
    fuse_pair_none_one (D.addStar.stack (Forest.strut j)) Sum.inl_ne_inr
      (stack_addStar_strut_pair D j) Sum.inl_ne_inr _
  rw [e0] at h0
  rw [e1] at h1
  exact h0.symm.trans h1

/-- The free part of a diagram with a new leg on `*` attached at the leg `l` is the diagram
made of the connected components that do not contain `l`. -/
theorem iso_away_freePart_attachStar (κ' : Fin m ⊕ Unit → SiteKind) :
    Iso (fun s => κ' (Sum.inl s)) (D.away (· = l)) (D.attachStar j l).freePart := by
  let A : (D.addStar.stack (Forest.strut j)).L → Prop :=
    fun x => x = Sum.inl l ∨ ∃ i : Fin 2, x = Sum.inr i
  have hA : ∀ x : D.addStar.L, A (Sum.inl x) ↔ x = l := fun x =>
    ⟨fun h => h.elim (fun e => Sum.inl_injective e) fun ⟨i, hi⟩ => absurd hi Sum.inl_ne_inr,
      fun h => Or.inl (congrArg Sum.inl h)⟩
  have h1 : Iso κ' (D.addStar.away (· = l)) ((D.addStar.stack (Forest.strut j)).away A) := by
    have h := iso_away_stack_left (κ := κ') D.addStar (Forest.strut j) A (by
      rintro (v | i)
      · exact v.elim
      · exact touches_self _ (Or.inr ⟨i, rfl⟩))
    rwa [D.addStar.away_congr hA] at h
  have h2 : Iso κ' ((D.addStar.stack (Forest.strut j)).away A)
      ((D.attachStar j l).away fun x => A x.1) :=
    iso_away_fuse _ Sum.inl_ne_inr (Or.inl rfl) (Or.inr ⟨0, rfl⟩)
  have h3 : (D.attachStar j l).Touches (fun x => A x.1) =
      (D.attachStar j l).Touches (D.attachStar j l).OnStar := by
    funext a
    refine propext ⟨?_, ?_⟩
    · rintro ⟨x, hx, hlink⟩
      refine ⟨D.attachStarNew j l, List.mem_singleton_self _, hlink.trans ?_⟩
      rcases hx with hx | ⟨i, hx⟩
      · obtain rfl : x = D.attachStarLeg j l l := Subtype.ext hx
        exact linked_attachStarLeg_attachStarNew D j l
      · have hi : i = 1 := by
          have h0 : i ≠ 0 := fun e => x.2 (hx.trans (congrArg Sum.inr e))
          fin_cases i
          · exact absurd rfl h0
          · rfl
        obtain rfl : x = D.attachStarNew j l := Subtype.ext (hx.trans (congrArg Sum.inr hi))
        exact Linked.refl _ _
    · rintro ⟨x, hx, hlink⟩
      obtain rfl : x = D.attachStarNew j l := List.mem_singleton.mp hx
      exact ⟨_, Or.inr ⟨1, rfl⟩, hlink⟩
  have h4 : Iso κ' (D.addStar.away (· = l))
      ((D.attachStar j l).away (D.attachStar j l).OnStar) :=
    (h1.trans h2).trans <| Eq.subst
      (motive := fun Z => Iso κ' ((D.attachStar j l).away fun x => A x.1) Z)
      (part_congr_coloring _ h3 ((D.attachStar j l).isNodeColoring_touches _)
        ((D.attachStar j l).isNodeColoring_touches _) False) (Iso.refl κ' _)
  exact (iso_away_dropStar_addStar D _ (· = l) rfl).trans (iso_dropStar κ' h4 rfl _)

/-- The class of the free part of a diagram with a new leg on `*` attached at the leg `l` is
the class of the diagram made of the connected components that do not contain `l`. -/
theorem of_freePart_attachStar {k : Type*} [CommRing k] (κ' : Fin m ⊕ Unit → SiteKind) :
    TangleSpace.of k (fun s => κ' (Sum.inl s)) (D.attachStar j l).freePart =
      TangleSpace.of k (fun s => κ' (Sum.inl s)) (D.away (· = l)) :=
  TangleSpace.of_iso (iso_away_freePart_attachStar D j l κ')

end attachStar

end TangleDiagram

end Jacobi

end
