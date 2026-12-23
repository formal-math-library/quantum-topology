import Canon.Lemmas.Jacobi.Forest.Deframe
import Canon.Lemmas.Jacobi.Forest.IsolatedChords
import Canon.Lemmas.Jacobi.SplitCopies
import Canon.Lemmas.Kontsevich.Milnor.SelfChords

/-!
# The deframing of the chord diagrams of a string link

The deframing of a chord diagram on strands, in the definition of the Kontsevich integral of a
string link, is the sum over the sets of chords with both feet on one strand of the diagrams in
which these chords are made isolated, with signs. It is the value of the deframing operator of
the algebra of Jacobi diagrams on the strands, the convolution of the character of self-chords
with the identity, on the class of the chord diagram. Hence the terms of the integral without
framing are fixed by the deframing operator.

## Main results

* `Jacobi.TangleDiagram.isSelfChords_part_iff`: when a part of a diagram is made of self-chords.
* `Kontsevich.stringLinkIntegral.deframe_ofFeet`: the deframing operator on the class of a chord
  diagram is its deframing.
* `Kontsevich.stringLinkIntegral.deframe_deframed`, `deframe_unframedTerm`: the deframing
  operator fixes the deframing of a chord diagram and the terms of the integral without framing.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

variable {S : Type}

/-- A part of a diagram for a colouring with two colours is made of self-chords of the strands
`A` exactly when it has no trivalent vertex and every leg of the part lies on a strand of `A`
and is joined by an edge to a leg of the same strand. -/
theorem isSelfChords_part_iff {A : Set S} (D : TangleDiagram S) {c : D.V ⊕ D.L → Fin 2}
    (h : D.IsNodeColoring c) (i : Fin 2) :
    (D.part c h i).IsSelfChords A ↔ (∀ v, c (Sum.inl v) ≠ i) ∧
      ∀ s, ∀ l ∈ D.legs s, c (Sum.inr l) = i →
        s ∈ A ∧ ∃ l' ∈ D.legs s, D.graph.pair (Sum.inr l) = Sum.inr l' := by
  constructor
  · intro hP
    refine ⟨fun v hv => hP.1.false ⟨v, hv⟩, fun s l hl hc => ?_⟩
    obtain ⟨hs, l', hl', hp⟩ := hP.2 s ⟨l, hc⟩
      ((D.mem_legs_restrict (fun a => c a = i) (h.isPart i) s ⟨l, hc⟩).mpr hl)
    exact ⟨hs, l'.1, (D.mem_legs_restrict (fun a => c a = i) (h.isPart i) s l').mp hl',
      TangleSpace.pair_val_of_part_pair D h i hp⟩
  · rintro ⟨hV, hL⟩
    refine ⟨⟨fun v => hV v.1 v.2⟩, fun s l hl => ?_⟩
    obtain ⟨hs, l', hl', hp⟩ := hL s l.1
      ((D.mem_legs_restrict (fun a => c a = i) (h.isPart i) s l).mp hl) l.2
    have hc' : c (Sum.inr l') = i := by
      have := h (Sum.inr l.1)
      rw [hp] at this
      exact this.trans l.2
    refine ⟨hs, ⟨l', hc'⟩,
      (D.mem_legs_restrict (fun a => c a = i) (h.isPart i) s ⟨l', hc'⟩).mpr hl', ?_⟩
    apply D.partIncl_injective (fun a => c a = i)
    exact (D.partIncl_restrictGraph_pair (fun a => c a = i) (h.isPart i) (Sum.inr l)).trans hp

/-- Two lists with the same elements kept by a decidable condition have the same elements kept
together with the proofs. -/
theorem filterMap_dite_congr {α : Type*} (p : α → Prop) [DecidablePred p] {l l' : List α}
    (h : (l.filter fun a => p a) = l'.filter fun a => p a) :
    (l.filterMap fun a => if h : p a then some (⟨a, h⟩ : {a // p a}) else none) =
      l'.filterMap fun a => if h : p a then some (⟨a, h⟩ : {a // p a}) else none := by
  apply List.map_injective_iff.mpr Subtype.val_injective
  rw [map_val_filterMap_dite, map_val_filterMap_dite, h]

/-- Two diagrams with the same vertices and legs, equal graphs and equal lists of legs are
equal. -/
theorem mk_graph_legs_congr {V L : Type} {iV : Fintype V} {dV : DecidableEq V} {iL : Fintype L}
    {dL : DecidableEq L} {graph graph' : Diagram V L} (hg : graph = graph')
    {legs legs' : S → List L} (h : legs = legs')
    (h1 : ∀ s, (legs s).Nodup) (h2 : ∀ s t, s ≠ t → (legs s).Disjoint (legs t))
    (h3 : ∀ l, ∃ s, l ∈ legs s) (h4 : ∀ v : V, ∃ l : L, graph.Linked (Sum.inl v) (Sum.inr l))
    (h1' : ∀ s, (legs' s).Nodup) (h2' : ∀ s t, s ≠ t → (legs' s).Disjoint (legs' t))
    (h3' : ∀ l, ∃ s, l ∈ legs' s)
    (h4' : ∀ v : V, ∃ l : L, graph'.Linked (Sum.inl v) (Sum.inr l)) :
    (@TangleDiagram.mk S V L iV dV iL dL graph legs h1 h2 h3 h4 : TangleDiagram S) =
      @TangleDiagram.mk S V L iV dV iL dL graph' legs' h1' h2' h3' h4' := by
  subst hg
  subst h
  rfl

/-- The graph of a part does not depend on the placement of the legs. -/
theorem restrictGraph_mk_legs (D : TangleDiagram S) (legs' : S → List D.L)
    (h1 : ∀ s, (legs' s).Nodup) (h2 : ∀ s t, s ≠ t → (legs' s).Disjoint (legs' t))
    (h3 : ∀ l, ∃ s, l ∈ legs' s) (P : D.V ⊕ D.L → Prop) (hP : D.IsPart P) :
    (TangleDiagram.mk (V := D.V) (L := D.L) D.graph legs' h1 h2 h3 D.linked_leg).restrictGraph
      P hP = D.restrictGraph P hP := by
  refine Diagram.ext fun x => ?_
  apply D.partIncl_injective P
  rw [D.partIncl_restrictGraph_pair P hP x]
  have e : ∀ y, D.partIncl P y =
      (TangleDiagram.mk (V := D.V) (L := D.L) D.graph legs' h1 h2 h3 D.linked_leg).partIncl
        P y := by
    rintro (⟨v, i⟩ | l) <;> rfl
  rw [e, e x]
  exact (TangleDiagram.mk (V := D.V) (L := D.L) D.graph legs' h1 h2 h3
    D.linked_leg).partIncl_restrictGraph_pair P hP x

/-- A part of a diagram depends on the placement of the legs only through the legs of the
part: placing the legs of the diagram in another way that keeps the lists of the legs of the
part does not change the part. -/
theorem restrict_mk_legs (D : TangleDiagram S) (legs' : S → List D.L)
    (h1 : ∀ s, (legs' s).Nodup) (h2 : ∀ s t, s ≠ t → (legs' s).Disjoint (legs' t))
    (h3 : ∀ l, ∃ s, l ∈ legs' s) (P : D.V ⊕ D.L → Prop) [DecidablePred P] (hP : D.IsPart P)
    (hlegs : ∀ s, ((legs' s).filter fun l => P (Sum.inr l)) =
      (D.legs s).filter fun l => P (Sum.inr l)) :
    (TangleDiagram.mk (V := D.V) (L := D.L) D.graph legs' h1 h2 h3 D.linked_leg).restrict P hP =
      D.restrict P hP :=
  mk_graph_legs_congr (D.restrictGraph_mk_legs legs' h1 h2 h3 P hP)
    (funext fun s => filterMap_dite_congr (fun l : D.L => P (Sum.inr l)) (hlegs s)) _ _ _ _ _ _ _ _

end TangleDiagram

end Jacobi

namespace Kontsevich

namespace stringLinkIntegral

open Jacobi TangleDiagram

variable {m d : ℕ}

/-- The colouring of the feet of a chord diagram that belongs to a set `J` of chords: the feet
of the chords of `J` have the colour `0`, the other feet the colour `1`. -/
def chordColouring (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W) (J : Finset (Fin d)) :
    (feetDiagram W hW).V ⊕ (feetDiagram W hW).L → Fin 2 :=
  Sum.elim (fun _ => 1) fun f => if f.1 ∈ J then 0 else 1

/-- The colour of a foot of a chord of the set. -/
theorem chordColouring_of_mem (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W)
    {J : Finset (Fin d)} {j : Fin d} (hj : j ∈ J) (b : Bool) :
    chordColouring W hW J (Sum.inr (j, b)) = 0 :=
  if_pos hj

/-- The colour of a foot of a chord outside the set. -/
theorem chordColouring_of_notMem (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W)
    {J : Finset (Fin d)} {j : Fin d} (hj : j ∉ J) (b : Bool) :
    chordColouring W hW J (Sum.inr (j, b)) = 1 :=
  if_neg hj

/-- The feet of the colour `0` are the feet of the chords of the set. -/
theorem chordColouring_eq_zero_iff (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W)
    (J : Finset (Fin d)) (j : Fin d) (b : Bool) :
    chordColouring W hW J (Sum.inr (j, b)) = 0 ↔ j ∈ J := by
  by_cases hj : j ∈ J
  · exact iff_of_true (chordColouring_of_mem W hW hj b) hj
  · refine iff_of_false (fun h => ?_) hj
    have h1 := (chordColouring_of_notMem W hW hj b).symm.trans h
    exact absurd h1 (by decide)

/-- The colouring that belongs to a set of chords is constant along the chords. -/
theorem isNodeColoring_chordColouring (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W)
    (J : Finset (Fin d)) : (feetDiagram W hW).IsNodeColoring (chordColouring W hW J) := by
  rintro (⟨v, _⟩ | ⟨j, b⟩)
  · exact Fin.elim0 v
  · rfl

/-- Different sets of chords have different colourings. -/
theorem chordColouring_injective (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W) :
    Function.Injective (chordColouring W hW) := by
  intro J J' h
  ext j
  rw [← chordColouring_eq_zero_iff W hW J j false, ← chordColouring_eq_zero_iff W hW J' j false,
    h]

/-- Every colouring of a chord diagram that is constant along the chords belongs to a set of
chords. -/
theorem eq_chordColouring_of_isNodeColoring (W : Fin m → List (Fin d × Bool))
    (hW : IsFeetCode W) (c : (feetDiagram W hW).V ⊕ (feetDiagram W hW).L → Fin 2)
    (hc : (feetDiagram W hW).IsNodeColoring c) :
    ∃ J : Finset (Fin d), chordColouring W hW J = c := by
  classical
  have hb : ∀ (j : Fin d) (b : Bool), c (Sum.inr (j, b)) = c (Sum.inr (j, false)) := by
    intro j b
    cases b
    · rfl
    · exact hc (Sum.inr (j, false))
  refine ⟨Finset.univ.filter fun j : Fin d => c (Sum.inr (j, false)) = 0, ?_⟩
  funext a
  rcases a with v | ⟨j, b⟩
  · exact Fin.elim0 v
  · have key : ∀ x : Fin 2, (if x = 0 then 0 else 1) = x := by decide
    refine Eq.trans ?_ ((key _).trans (hb j b).symm)
    exact if_congr (by simp) rfl rfl

/-- A sum over the colourings of a chord diagram that are constant along the chords is a sum
over the sets of chords. -/
theorem sum_colourings_feetDiagram {M : Type*} [AddCommMonoid M]
    (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W)
    (g : ∀ c : (feetDiagram W hW).V ⊕ (feetDiagram W hW).L → Fin 2,
      (feetDiagram W hW).IsNodeColoring c → M) :
    (∑ c, if h : (feetDiagram W hW).IsNodeColoring c then g c h else 0) =
      ∑ J : Finset (Fin d), g (chordColouring W hW J) (isNodeColoring_chordColouring W hW J) := by
  classical
  calc (∑ c, if h : (feetDiagram W hW).IsNodeColoring c then g c h else 0)
      = ∑ c ∈ Finset.univ.image (chordColouring W hW),
          if h : (feetDiagram W hW).IsNodeColoring c then g c h else 0 := by
        refine Eq.symm (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_)
        refine dif_neg fun h => hc ?_
        obtain ⟨J, hJ⟩ := eq_chordColouring_of_isNodeColoring W hW c h
        exact Finset.mem_image.mpr ⟨J, Finset.mem_univ _, hJ⟩
    _ = ∑ J : Finset (Fin d),
          if h : (feetDiagram W hW).IsNodeColoring (chordColouring W hW J) then
            g (chordColouring W hW J) h else 0 :=
        Finset.sum_image fun _ _ _ _ h => chordColouring_injective W hW h
    _ = _ := Finset.sum_congr rfl fun J _ => dif_pos _

/-- The part of the colour `0` for the colouring of a set `J` of chords is made of self-chords
exactly when every chord of `J` has both feet on one strand. -/
theorem isSelfChords_part_chordColouring_iff (W : Fin m → List (Fin d × Bool))
    (hW : IsFeetCode W) (J : Finset (Fin d)) :
    ((feetDiagram W hW).part (chordColouring W hW J) (isNodeColoring_chordColouring W hW J)
      0).IsSelfChords Set.univ ↔ J ⊆ selfChords W := by
  rw [isSelfChords_part_iff]
  constructor
  · rintro ⟨-, h⟩ j hj
    obtain ⟨i, hi⟩ := hW.2.2 (j, false)
    obtain ⟨-, l', hl', hp⟩ := h i (j, false) hi (chordColouring_of_mem W hW hj false)
    have e : l' = (j, true) := (Sum.inr_injective hp).symm
    rw [e] at hl'
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, i, hi, hl'⟩
  · intro hJ
    refine ⟨fun v => Fin.elim0 v, ?_⟩
    rintro s ⟨j, b⟩ hl hc
    have hj : j ∈ J := (chordColouring_eq_zero_iff W hW J j b).mp hc
    exact ⟨Set.mem_univ _, (j, !b), mem_of_mem_selfChords hW (hJ hj) hl (!b), rfl⟩

/-- The feet of the colour `1` are the feet of the chords outside the set. -/
theorem chordColouring_eq_one_iff (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W)
    (J : Finset (Fin d)) (j : Fin d) (b : Bool) :
    chordColouring W hW J (Sum.inr (j, b)) = 1 ↔ j ∉ J := by
  by_cases hj : j ∈ J
  · refine iff_of_false (fun h => ?_) (not_not.mpr hj)
    have h1 := (chordColouring_of_mem W hW hj b).symm.trans h
    exact absurd h1 (by decide)
  · exact iff_of_true (chordColouring_of_notMem W hW hj b) hj

/-- The feet of the chords of a list of first feet, each followed by the second foot of its
chord, form a list of chords with neighbouring feet. -/
theorem chordList_flatMap (W : Fin m → List (Fin d × Bool)) (hW : IsFeetCode W)
    (l : List (Fin d × Bool)) (hl : ∀ f ∈ l, f.2 = false) :
    ChordList (feetDiagram W hW) (l.flatMap fun f => [f, (f.1, true)]) := by
  induction l with
  | nil => exact ChordList.nil
  | cons f l ih =>
    obtain ⟨j, b⟩ := f
    have hb : b = false := hl (j, b) List.mem_cons_self
    subst hb
    exact ChordList.cons (F := feetDiagram W hW) (j, false) (j, true) _ rfl
      (ih fun f hf => hl f (List.mem_cons_of_mem _ hf))

/-- The part of the colour `1` of a chord diagram, for the colouring of a set `J` of chords,
depends only on the feet of the chords outside `J`. -/
theorem part_chordColouring_one_congr {W W' : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W)
    (hW' : IsFeetCode W') (J : Finset (Fin d))
    (hlegs : ∀ s, ((W' s).filter fun f => f.1 ∉ J) = (W s).filter fun f => f.1 ∉ J) :
    (feetDiagram W' hW').part (chordColouring W' hW' J)
        (isNodeColoring_chordColouring W' hW' J) 1 =
      (feetDiagram W hW).part (chordColouring W hW J) (isNodeColoring_chordColouring W hW J) 1 := by
  have e : ∀ f : Fin d × Bool,
      decide (chordColouring W hW J (Sum.inr f) = 1) = decide (f.1 ∉ J) := fun f =>
    decide_eq_decide.mpr (chordColouring_eq_one_iff W hW J f.1 f.2)
  have h : ∀ s, ((W' s).filter fun f : Fin d × Bool => chordColouring W hW J (Sum.inr f) = 1) =
      (W s).filter fun f : Fin d × Bool => chordColouring W hW J (Sum.inr f) = 1 := fun s =>
    (List.filter_congr fun f _ => e f).trans
      ((hlegs s).trans (List.filter_congr fun f _ => e f).symm)
  exact restrict_mk_legs (feetDiagram W hW) W' hW'.1 hW'.2.1 hW'.2.2
    (fun a => chordColouring W hW J a = 1) ((isNodeColoring_chordColouring W hW J).isPart 1) h

/-- The feet outside a set of chords are not moved when the chords of the set are made
isolated. -/
theorem filter_notMem_isolated (W : Fin m → List (Fin d × Bool)) (J : Finset (Fin d))
    (s : Fin m) :
    ((isolated W J s).filter fun f => f.1 ∉ J) = (W s).filter fun f => f.1 ∉ J := by
  unfold isolated
  rw [List.filter_append, List.filter_filter]
  have e : ((((W s).filter fun f => f.1 ∈ J ∧ f.2 = false).flatMap
      fun f => [f, (f.1, true)]).filter fun f => f.1 ∉ J) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    obtain ⟨f, hf, haf⟩ := List.mem_flatMap.mp ha
    have hfJ : f.1 ∈ J := by
      have := (List.mem_filter.mp hf).2
      simp only [decide_eq_true_eq] at this
      exact this.1
    have ha1 : a.1 = f.1 := by
      rcases List.mem_cons.mp haf with h | h
      · rw [h]
      · rw [List.mem_singleton.mp h]
    simp [ha1, hfJ]
  rw [e, List.nil_append]
  exact List.filter_congr fun f _ => by simp

/-- The term of a set `J` of chords with both feet on one strand in the deframing operator on
a chord diagram: the product of the negatives of the isolated chords of `J` with the diagram of
the other chords is the diagram in which the chords of `J` are made isolated, with the sign of
the number of these chords. -/
theorem selfChordCharacter_mul_of_part_chordColouring {W : Fin m → List (Fin d × Bool)}
    (hW : IsFeetCode W) {J : Finset (Fin d)} (hJ : J ⊆ selfChords W) :
    TangleSpace.selfChordCharacter ℂ Set.univ
        (TangleSpace.of ℂ _ ((feetDiagram W hW).part (chordColouring W hW J)
          (isNodeColoring_chordColouring W hW J) 0)) *
      TangleSpace.of ℂ _ ((feetDiagram W hW).part (chordColouring W hW J)
        (isNodeColoring_chordColouring W hW J) 1) =
      (-1 : ℂ) ^ J.card • ofFeet (isolated W J) := by
  have hW' := isFeetCode_isolated hW hJ
  rw [ofFeet, dif_pos hW', TangleSpace.selfChordCharacter_of_of_isSelfChords ℂ
    ((isSelfChords_part_chordColouring_iff W hW J).mpr hJ)]
  have hQ := TangleSpace.neg_one_pow_smul_of_eq_chordPower_mul ℂ (feetDiagram (isolated W J) hW')
    (chordColouring (isolated W J) hW' J) (isNodeColoring_chordColouring _ hW' J)
    (fun v => Fin.elim0 v) (fun s => ⟨((W s).filter fun f => f.1 ∈ J ∧ f.2 = false).flatMap
      fun f => [f, (f.1, true)], (W s).filter fun f => f.1 ∉ J, rfl, ?_, ?_, ?_⟩)
  · have hcard : Fintype.card ((feetDiagram (isolated W J) hW').part
        (chordColouring (isolated W J) hW' J) (isNodeColoring_chordColouring _ hW' J) 0).L / 2 =
        J.card := by
      have h2 : Fintype.card ((feetDiagram (isolated W J) hW').part
          (chordColouring (isolated W J) hW' J) (isNodeColoring_chordColouring _ hW' J) 0).L =
          (J ×ˢ (Finset.univ : Finset Bool)).card :=
        Fintype.card_of_subtype (J ×ˢ (Finset.univ : Finset Bool)) fun x => by
          rw [Finset.mem_product]
          exact (and_iff_left (Finset.mem_univ _)).trans
            (chordColouring_eq_zero_iff (isolated W J) hW' J x.1 x.2).symm
      rw [h2, Finset.card_product, Finset.card_univ, Fintype.card_bool, Nat.mul_div_cancel _
        (by norm_num : 0 < 2)]
    have hnum : (fun s => ((feetDiagram (isolated W J) hW').part
        (chordColouring (isolated W J) hW' J) (isNodeColoring_chordColouring _ hW' J) 0).numLegs
          s / 2) = fun s => ((feetDiagram W hW).part (chordColouring W hW J)
            (isNodeColoring_chordColouring W hW J) 0).numLegs s / 2 := by
      funext s
      exact congrArg (· / 2) (((isolated_perm hW hJ s).filterMap _).length_eq)
    rw [hcard, hnum, part_chordColouring_one_congr hW hW' J (filter_notMem_isolated W J)] at hQ
    exact hQ.symm
  · intro a ha
    obtain ⟨f, hf, haf⟩ := List.mem_flatMap.mp ha
    have hfJ : f.1 ∈ J := by
      have := (List.mem_filter.mp hf).2
      simp only [decide_eq_true_eq] at this
      exact this.1
    rcases List.mem_cons.mp haf with h | h
    · rw [h]
      exact chordColouring_of_mem _ hW' hfJ f.2
    · rw [List.mem_singleton.mp h]
      exact chordColouring_of_mem _ hW' hfJ true
  · intro b hb
    have hbJ : b.1 ∉ J := by
      have := (List.mem_filter.mp hb).2
      simp only [decide_eq_true_eq] at this
      exact this
    exact chordColouring_of_notMem _ hW' hbJ b.2
  · refine chordList_flatMap _ hW' _ fun f hf => ?_
    have := (List.mem_filter.mp hf).2
    simp only [decide_eq_true_eq] at this
    exact this.2

/-- The deframing operator of the algebra of Jacobi diagrams on the strands sends the class of
a chord diagram on the strands to the deframing of the chord diagram: the sum over the sets of
chords with both feet on one strand of the diagrams in which these chords are made isolated,
with signs. -/
theorem deframe_ofFeet {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W) :
    TangleSpace.deframe ℂ Set.univ (ofFeet W) = deframed W := by
  unfold deframed
  rw [ofFeet, dif_pos hW, TangleSpace.deframe_of, sum_colourings_feetDiagram W hW fun c h =>
    TangleSpace.selfChordCharacter ℂ Set.univ
      (TangleSpace.of ℂ _ ((feetDiagram W hW).part c h 0)) *
        TangleSpace.of ℂ _ ((feetDiagram W hW).part c h 1)]
  rw [← Finset.sum_subset (Finset.subset_univ (selfChords W).powerset)]
  · exact Finset.sum_congr rfl fun J hJ =>
      selfChordCharacter_mul_of_part_chordColouring hW (Finset.mem_powerset.mp hJ)
  · intro J _ hJ
    rw [TangleSpace.selfChordCharacter_of_of_not ℂ fun h =>
      hJ (Finset.mem_powerset.mpr ((isSelfChords_part_chordColouring_iff W hW J).mp h)), zero_mul]

/-- The deframing operator fixes the deframing of a chord diagram on the strands. -/
theorem deframe_deframed {W : Fin m → List (Fin d × Bool)} (hW : IsFeetCode W) :
    TangleSpace.deframe ℂ Set.univ (deframed W) = deframed W := by
  rw [← deframe_ofFeet hW, TangleSpace.deframe_deframe]

/-- The deframing operator fixes the terms of the Kontsevich integral of a string link without
framing. -/
theorem deframe_unframedTerm (T : TangleB m 0) (d : ℕ) :
    TangleSpace.deframe ℂ Set.univ (unframedTerm T d) = unframedTerm T d := by
  unfold unframedTerm
  by_cases hfin : (Function.support fun W : Fin m → List (Fin d × Bool) =>
      coefficient T d W • deframed W).Finite
  · rw [map_finsum _ hfin]
    refine finsum_congr fun W => ?_
    rw [map_smul]
    by_cases hW : IsFeetCode W
    · rw [deframe_deframed hW]
    · rw [coefficient_eq_zero_of_not_isFeetCode T hW, zero_smul, zero_smul]
  · rw [finsum_of_infinite_support hfin, map_zero]

end stringLinkIntegral

end Kontsevich

end
