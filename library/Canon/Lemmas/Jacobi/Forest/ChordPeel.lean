import Canon.Lemmas.Jacobi.Forest.SelfChords

/-!
# Splitting a chord off a Jacobi diagram

A chord of a Jacobi diagram on a skeleton, an edge that joins two legs `a` and `b`, is a
connected component; the rest of the diagram is the diagram restricted to the other vertices and
legs. When the two feet are the first two legs of a strand, the diagram is the chord with both
feet on that strand followed by the rest.

## Main definitions and results

* `Jacobi.TangleDiagram.removeChord F hab`: the diagram `F` without the chord `a — b`.
* `Jacobi.TangleDiagram.iso_stack_strandChord_removeChord`: the diagram is the chord followed
  by the rest, when the legs of every site are those of the chord followed by the other legs,
  up to the identification of lists of legs at the site.
* `Jacobi.TangleDiagram.iso_stack_strandChord_removeChord_of_legs`: on strands, a diagram whose
  first two legs on a strand are the feet of a chord is the isolated chord followed by the rest.
-/

noncomputable section

namespace Jacobi

open TangleDiagram SmallDiagram

namespace TangleDiagram

variable {S : Type}

/-- The elements of a list kept by a decidable condition, with the proofs forgotten. -/
theorem map_val_filterMap_dite {α : Type*} (p : α → Prop) [DecidablePred p] (l : List α) :
    (l.filterMap fun a => if h : p a then some (⟨a, h⟩ : {a // p a}) else none).map
      Subtype.val = l.filter fun a => p a := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · rw [List.filterMap_cons, dif_pos h, List.map_cons, ih, List.filter_cons_of_pos (by simpa)]
    · rw [List.filterMap_cons, dif_neg h, ih, List.filter_cons_of_neg (by simpa)]

/-- The vertices and legs of a diagram other than the two legs `a` and `b`. -/
def offChord (F : TangleDiagram S) (a b : F.L) : F.V ⊕ F.L → Prop :=
  fun x => x ≠ Sum.inr a ∧ x ≠ Sum.inr b

instance (F : TangleDiagram S) (a b : F.L) : DecidablePred (F.offChord a b) := fun x =>
  inferInstanceAs (Decidable (x ≠ Sum.inr a ∧ x ≠ Sum.inr b))

/-- The vertex of a half-edge is a given leg exactly if the half-edge is that of the leg. -/
theorem vertexOf_eq_inr_iff {V L : Type*} (x : HalfEdge V L) (l : L) :
    Diagram.vertexOf x = Sum.inr l ↔ x = Sum.inr l := by
  rcases x with ⟨v, i⟩ | l'
  · exact ⟨fun h => absurd h (by simp [Diagram.vertexOf]), fun h => absurd h (by simp)⟩
  · exact ⟨fun h => congrArg Sum.inr (Sum.inr_injective h), fun h =>
      congrArg Sum.inr (Sum.inr_injective h)⟩

/-- The vertices and legs other than the two feet of a chord form a part. -/
theorem isPart_offChord (F : TangleDiagram S) {a b : F.L}
    (hab : F.graph.pair (Sum.inr a) = Sum.inr b) : F.IsPart (F.offChord a b) := by
  have hba : F.graph.pair (Sum.inr b) = Sum.inr a := by rw [← hab, F.graph.pair_pair]
  intro x
  change (Diagram.vertexOf (F.graph.pair x) ≠ Sum.inr a ∧
      Diagram.vertexOf (F.graph.pair x) ≠ Sum.inr b) ↔
    (Diagram.vertexOf x ≠ Sum.inr a ∧ Diagram.vertexOf x ≠ Sum.inr b)
  rw [Ne, Ne, Ne, Ne, vertexOf_eq_inr_iff, vertexOf_eq_inr_iff, vertexOf_eq_inr_iff,
    vertexOf_eq_inr_iff, F.graph.pair_eq_iff, F.graph.pair_eq_iff, hab, hba]
  exact and_comm

/-- The diagram without the chord that joins the legs `a` and `b`. -/
def removeChord (F : TangleDiagram S) {a b : F.L} (hab : F.graph.pair (Sum.inr a) = Sum.inr b) :
    TangleDiagram S :=
  F.restrict (F.offChord a b) (F.isPart_offChord hab)

/-- The legs of a chord and the legs of the rest of a diagram are the legs of the diagram. -/
def peelLegEquiv (F : TangleDiagram S) {a b : F.L} (hne : a ≠ b) :
    Fin 2 ⊕ {l : F.L // F.offChord a b (Sum.inr l)} ≃ F.L where
  toFun x := match x with
    | Sum.inl i => if i = 0 then a else b
    | Sum.inr l => l.1
  invFun l := if h : l = a then Sum.inl 0 else if h' : l = b then Sum.inl 1
    else Sum.inr ⟨l, fun e => h (Sum.inr_injective e), fun e => h' (Sum.inr_injective e)⟩
  left_inv x := by
    rcases x with i | ⟨l, h1, h2⟩
    · fin_cases i
      · simp
      · simp [hne.symm]
    · have ha : l ≠ a := fun e => h1 (congrArg Sum.inr e)
      have hb : l ≠ b := fun e => h2 (congrArg Sum.inr e)
      simp [ha, hb]
  right_inv l := by
    by_cases h : l = a
    · subst h
      simp
    · by_cases h' : l = b
      · subst h'
        simp [h]
      · simp [h, h']

/-- The vertices of the rest of a diagram, after a chord is taken away, are its vertices. -/
def peelVertexEquiv (F : TangleDiagram S) (a b : F.L) :
    Empty ⊕ {v : F.V // F.offChord a b (Sum.inl v)} ≃ F.V :=
  (Equiv.emptySum Empty _).trans
    (Equiv.subtypeUnivEquiv fun _ => ⟨Sum.inl_ne_inr, Sum.inl_ne_inr⟩)

/-- The legs of a chord followed by the rest of a diagram, as legs of the diagram. -/
theorem map_peelLegEquiv (F : TangleDiagram S) {a b : F.L} (hne : a ≠ b) (lc : List (Fin 2))
    (lr : List {l : F.L // F.offChord a b (Sum.inr l)}) :
    (lc.map Sum.inl ++ lr.map Sum.inr).map (F.peelLegEquiv hne) =
      lc.map (fun i => if i = 0 then a else b) ++ lr.map Subtype.val := by
  rw [List.map_append, List.map_map, List.map_map]
  rfl

variable [DecidableEq S]

/-- A diagram is the chord with both feet on the site `s` followed by the rest of the diagram,
as soon as the legs of the diagram at every site are the feet of the chord, at `s`, followed by
the other legs, up to the identification of lists of legs at the site. -/
theorem iso_stack_strandChord_removeChord (κ : S → SiteKind) (F : TangleDiagram S) {s : S}
    {a b : F.L} (hab : F.graph.pair (Sum.inr a) = Sum.inr b)
    (hlegs : ∀ t, (κ t).SameLegs (F.legs t)
      ((if t = s then [a, b] else []) ++ (F.legs t).filter fun l => F.offChord a b (Sum.inr l))) :
    Iso κ (stack (strandChord s s) (F.removeChord hab)) F := by
  have hne : a ≠ b := by
    rintro rfl
    exact F.graph.pair_ne _ hab
  have hba : F.graph.pair (Sum.inr b) = Sum.inr a := by rw [← hab, F.graph.pair_pair]
  refine Iso.of_pair (D := stack (strandChord s s) (F.removeChord hab)) (E := F)
    (F.peelVertexEquiv a b) (F.peelLegEquiv hne) (fun x => ?_) (fun t => ?_)
  · obtain ⟨x, rfl⟩ := (Diagram.sumEquiv Empty {v : F.V // F.offChord a b (Sum.inl v)} (Fin 2)
      {l : F.L // F.offChord a b (Sum.inr l)}).surjective x
    rcases x with y | z
    · rcases y with ⟨v, _⟩ | i
      · exact v.elim
      · refine Eq.trans ?_ (congrArg (halfEdgeEquiv (F.peelVertexEquiv a b) (F.peelLegEquiv hne))
          (stack_pair_inl (strandChord s s) (F.removeChord hab) (Sum.inr i)).symm)
        change F.graph.pair (Sum.inr (if i = 0 then a else b)) =
          Sum.inr (if Equiv.swap (0 : Fin 2) 1 i = 0 then a else b)
        fin_cases i
        · simpa using hab
        · simpa using hba
    · have key : ∀ z : HalfEdge {v : F.V // F.offChord a b (Sum.inl v)}
          {l : F.L // F.offChord a b (Sum.inr l)},
          halfEdgeEquiv (F.peelVertexEquiv a b) (F.peelLegEquiv hne)
            (Diagram.sumEquiv Empty _ (Fin 2) _ (Sum.inr z)) = F.partIncl (F.offChord a b) z := by
        rintro (⟨v, i⟩ | l) <;> rfl
      exact (congrArg F.graph.pair (key z)).trans
        ((F.partIncl_restrictGraph_pair (F.offChord a b) (F.isPart_offChord hab) z).symm.trans
          ((key _).symm.trans (congrArg (halfEdgeEquiv (F.peelVertexEquiv a b)
            (F.peelLegEquiv hne)) (stack_pair_inr (strandChord s s) (F.removeChord hab) z).symm)))
  · refine (hlegs t).trans (SiteKind.SameLegs.of_eq _ (Eq.trans ?_
      (map_peelLegEquiv F hne ((strandChord s s).legs t) ((F.removeChord hab).legs t)).symm))
    have h1 : (if t = s then [a, b] else []) =
        ((strandChord s s).legs t).map fun i : Fin 2 => if i = 0 then a else b := by
      by_cases hts : t = s
      · subst hts
        rw [if_pos rfl, strandChord_self_legs]
        rfl
      · rw [if_neg hts, strandChord_self_legs_of_ne hts]
        rfl
    have h2 : ((F.legs t).filter fun l => F.offChord a b (Sum.inr l)) =
        ((F.removeChord hab).legs t).map Subtype.val :=
      (map_val_filterMap_dite (fun l => F.offChord a b (Sum.inr l)) (F.legs t)).symm
    exact congrArg₂ (· ++ ·) h1 h2


omit [DecidableEq S] in
/-- A leg lies off a chord exactly if it is none of its two feet. -/
theorem offChord_inr_iff (F : TangleDiagram S) (a b l : F.L) :
    F.offChord a b (Sum.inr l) ↔ l ≠ a ∧ l ≠ b :=
  and_congr (not_congr Sum.inr_injective.eq_iff) (not_congr Sum.inr_injective.eq_iff)

omit [DecidableEq S] in
/-- A list of legs without the feet of a chord lies off the chord. -/
theorem filter_offChord_of_notMem (F : TangleDiagram S) {a b : F.L} {l : List F.L} (ha : a ∉ l)
    (hb : b ∉ l) : (l.filter fun x => F.offChord a b (Sum.inr x)) = l := by
  refine List.filter_eq_self.mpr fun x hx => ?_
  rw [decide_eq_true_iff, offChord_inr_iff]
  exact ⟨fun e => ha (e ▸ hx), fun e => hb (e ▸ hx)⟩

omit [DecidableEq S] in
/-- The feet of a chord do not lie on the sites other than that of the chord. -/
theorem notMem_legs_of_mem_legs_of_ne (F : TangleDiagram S) {s t : S} (hts : t ≠ s) {a : F.L}
    (ha : a ∈ F.legs s) : a ∉ F.legs t :=
  fun h => F.legs_disjoint t s hts h ha

/-- On a skeleton of strands, a diagram whose first two legs on the strand `s` are the feet of
a chord is that chord, with both feet on `s`, followed by the rest of the diagram. -/
theorem iso_stack_strandChord_removeChord_of_legs (F : TangleDiagram S) {s : S} {a b : F.L}
    {rest : List F.L} (hab : F.graph.pair (Sum.inr a) = Sum.inr b)
    (hl : F.legs s = a :: b :: rest) :
    Iso (fun _ : S => SiteKind.interval) (stack (strandChord s s) (F.removeChord hab)) F := by
  have hnd : (a :: b :: rest).Nodup := hl ▸ F.legs_nodup s
  have has : a ∈ F.legs s := by rw [hl]; exact List.mem_cons_self
  have hbs : b ∈ F.legs s := by rw [hl]; exact List.mem_cons_of_mem _ List.mem_cons_self
  rw [List.nodup_cons, List.nodup_cons] at hnd
  refine iso_stack_strandChord_removeChord _ F hab fun t => SiteKind.SameLegs.of_eq _ ?_
  by_cases hts : t = s
  · subst hts
    rw [if_pos rfl, hl, List.filter_cons_of_neg, List.filter_cons_of_neg,
      F.filter_offChord_of_notMem (fun h => hnd.1 (List.mem_cons_of_mem _ h)) hnd.2.1]
    · rfl
    · rw [decide_eq_true_iff, offChord_inr_iff]
      exact fun h => h.2 rfl
    · rw [decide_eq_true_iff, offChord_inr_iff]
      exact fun h => h.1 rfl
  · rw [if_neg hts, F.filter_offChord_of_notMem (F.notMem_legs_of_mem_legs_of_ne hts has)
      (F.notMem_legs_of_mem_legs_of_ne hts hbs)]
    rfl

end TangleDiagram

end Jacobi

end
