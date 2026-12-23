import Canon.Lemmas.Jacobi.Forest.ChordPeel

/-!
# Diagrams that begin with isolated chords

A Jacobi diagram is the stack of its two parts for a splitting, as soon as on every site the
legs of the first part come before the legs of the second part, up to the identification of
lists of legs at the site. A diagram on strands without trivalent vertices whose legs on every
strand are a list of chords with neighbouring feet is a product of isolated chords. Together: a
diagram on strands that begins, on every strand, with isolated chords is the product of these
chords with the rest of the diagram.

## Main definitions and results

* `Jacobi.TangleDiagram.iso_stack_part_part`: a diagram is the stack of its two parts.
* `Jacobi.TangleDiagram.ChordList F l`: the list `l` of legs is made of chords of `F` with
  neighbouring feet.
* `Jacobi.TangleSpace.neg_one_pow_smul_of_eq_chordPower`: the class of a diagram of isolated
  chords.
* `Jacobi.TangleSpace.neg_one_pow_smul_of_eq_chordPower_mul`: the class of a diagram that begins
  with isolated chords.
-/

noncomputable section

namespace Jacobi

open TangleDiagram SmallDiagram

namespace TangleDiagram

variable {S : Type}

/-- The elements with the value `0` and the elements with the value `1` of a function with two
values are all the elements. -/
def finTwoSumEquiv {α : Type*} (f : α → Fin 2) : {a // f a = 0} ⊕ {a // f a = 1} ≃ α where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun a := if h : f a = 0 then Sum.inl ⟨a, h⟩ else
    Sum.inr ⟨a, (Fin.exists_fin_two.mp ⟨f a, rfl⟩).resolve_left h⟩
  left_inv x := by
    rcases x with ⟨a, h⟩ | ⟨a, h⟩
    · simp [h]
    · simp [h]
  right_inv a := by
    by_cases h : f a = 0 <;> simp [h]

/-- The legs of the two parts of a diagram, as legs of the diagram. -/
theorem map_finTwoSumEquiv {α : Type*} (f : α → Fin 2) (l₀ : List {a // f a = 0})
    (l₁ : List {a // f a = 1}) :
    (l₀.map Sum.inl ++ l₁.map Sum.inr).map (finTwoSumEquiv f) =
      l₀.map Subtype.val ++ l₁.map Subtype.val := by
  rw [List.map_append, List.map_map, List.map_map]
  rfl

/-- A diagram is the stack of its two parts for a colouring with two colours, as soon as on
every site the legs of the colour `0` followed by the legs of the colour `1` are the legs of the
diagram, up to the identification of lists of legs at the site. -/
theorem iso_stack_part_part (κ : S → SiteKind) (F : TangleDiagram S) (c : F.V ⊕ F.L → Fin 2)
    (hc : F.IsNodeColoring c)
    (hlegs : ∀ s, (κ s).SameLegs (F.legs s)
      (((F.legs s).filter fun l => c (Sum.inr l) = 0) ++
        (F.legs s).filter fun l => c (Sum.inr l) = 1)) :
    Iso κ (stack (F.part c hc 0) (F.part c hc 1)) F := by
  have k0 : ∀ y : HalfEdge (F.part c hc 0).V (F.part c hc 0).L,
      halfEdgeEquiv (finTwoSumEquiv fun v => c (Sum.inl v)) (finTwoSumEquiv fun l => c (Sum.inr l))
        (Diagram.sumEquiv _ _ _ _ (Sum.inl y)) = F.partIncl (fun a => c a = 0) y := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have k1 : ∀ z : HalfEdge (F.part c hc 1).V (F.part c hc 1).L,
      halfEdgeEquiv (finTwoSumEquiv fun v => c (Sum.inl v)) (finTwoSumEquiv fun l => c (Sum.inr l))
        (Diagram.sumEquiv _ _ _ _ (Sum.inr z)) = F.partIncl (fun a => c a = 1) z := by
    rintro (⟨v, i⟩ | l) <;> rfl
  refine Iso.of_pair (D := stack (F.part c hc 0) (F.part c hc 1)) (E := F)
    (finTwoSumEquiv fun v => c (Sum.inl v)) (finTwoSumEquiv fun l => c (Sum.inr l))
    (fun x => ?_) (fun s => ?_)
  · obtain ⟨x, rfl⟩ := (Diagram.sumEquiv (F.part c hc 0).V (F.part c hc 1).V (F.part c hc 0).L
      (F.part c hc 1).L).surjective x
    rcases x with y | z
    · exact (congrArg F.graph.pair (k0 y)).trans
        ((F.partIncl_restrictGraph_pair (fun a => c a = 0) (hc.isPart 0) y).symm.trans
          ((k0 _).symm.trans (congrArg (halfEdgeEquiv (finTwoSumEquiv fun v => c (Sum.inl v))
            (finTwoSumEquiv fun l => c (Sum.inr l)))
            (stack_pair_inl (F.part c hc 0) (F.part c hc 1) y).symm)))
    · exact (congrArg F.graph.pair (k1 z)).trans
        ((F.partIncl_restrictGraph_pair (fun a => c a = 1) (hc.isPart 1) z).symm.trans
          ((k1 _).symm.trans (congrArg (halfEdgeEquiv (finTwoSumEquiv fun v => c (Sum.inl v))
            (finTwoSumEquiv fun l => c (Sum.inr l)))
            (stack_pair_inr (F.part c hc 0) (F.part c hc 1) z).symm)))
  · refine (hlegs s).trans (SiteKind.SameLegs.of_eq _ (Eq.trans ?_
      (map_finTwoSumEquiv (fun l => c (Sum.inr l)) ((F.part c hc 0).legs s)
        ((F.part c hc 1).legs s)).symm))
    exact congrArg₂ (· ++ ·)
      (map_val_filterMap_dite (fun l => c (Sum.inr l) = 0) (F.legs s)).symm
      (map_val_filterMap_dite (fun l => c (Sum.inr l) = 1) (F.legs s)).symm

/-- A list of legs of a diagram made of chords with neighbouring feet: the first two legs are
joined by an edge, and so on. -/
inductive ChordList (F : TangleDiagram S) : List F.L → Prop
  | nil : ChordList F []
  | cons (a b : F.L) (l : List F.L) (hab : F.graph.pair (Sum.inr a) = Sum.inr b)
      (h : ChordList F l) : ChordList F (a :: b :: l)

/-- The legs of a list of chords that lie in a part form a list of chords of the part. -/
theorem ChordList.restrict {F : TangleDiagram S} (P : F.V ⊕ F.L → Prop) [DecidablePred P]
    (hP : F.IsPart P) {l : List F.L} (h : ChordList F l) :
    ChordList (F.restrict P hP) (l.filterMap fun x =>
      if hx : P (Sum.inr x) then some (⟨x, hx⟩ : {x : F.L // P (Sum.inr x)}) else none) := by
  induction h with
  | nil => exact ChordList.nil
  | cons a b l hab _ ih =>
    have hiff : P (Sum.inr b) ↔ P (Sum.inr a) := by
      have := hP (Sum.inr a)
      rwa [hab] at this
    by_cases ha : P (Sum.inr a)
    · have hb : P (Sum.inr b) := hiff.mpr ha
      rw [List.filterMap_cons, dif_pos ha, List.filterMap_cons, dif_pos hb]
      refine ChordList.cons _ _ _ ?_ ih
      apply F.partIncl_injective P
      exact (F.partIncl_restrictGraph_pair P hP (Sum.inr ⟨a, ha⟩)).trans hab
    · have hb : ¬ P (Sum.inr b) := fun h => ha (hiff.mp h)
      rw [List.filterMap_cons, dif_neg ha, List.filterMap_cons, dif_neg hb]
      exact ih

/-- Identified diagrams have the same number of legs at every site. -/
theorem numLegs_eq_of_iso' {κ : S → SiteKind} {D E : TangleDiagram S} (h : Iso κ D E) (s : S) :
    E.numLegs s = D.numLegs s := by
  obtain ⟨f, g, -, hl⟩ := h
  have := (hl s).perm.length_eq
  rwa [List.length_map] at this

variable [DecidableEq S]

/-- The number of legs of a diagram with a chord whose feet are the first two legs of the strand
`s`: two more on `s` than the rest of the diagram. -/
theorem numLegs_eq_removeChord_add (F : TangleDiagram S) {s : S} {a b : F.L} {rest : List F.L}
    (hab : F.graph.pair (Sum.inr a) = Sum.inr b) (hl : F.legs s = a :: b :: rest) (t : S) :
    F.numLegs t = (F.removeChord hab).numLegs t + if t = s then 2 else 0 := by
  have h := numLegs_eq_of_iso' (F.iso_stack_strandChord_removeChord_of_legs hab hl) t
  rw [numLegs_stack_apply, numLegs_strandChord_self] at h
  rw [h, add_comm]

end TangleDiagram

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} [DecidableEq S] [Fintype S]

/-- The class of a diagram of isolated chords on strands: a diagram without trivalent vertices
whose legs on every strand are a list of chords with neighbouring feet is, up to the sign of the
number of chords, the product of the negatives of the chords with neighbouring feet. -/
theorem neg_one_pow_smul_of_eq_chordPower (X : TangleDiagram S) [IsEmpty X.V]
    (hX : ∀ s, ChordList X (X.legs s)) :
    (-1 : k) ^ (Fintype.card X.L / 2) • of k (fun _ : S => SiteKind.interval) X =
      chordPower k (fun s => X.numLegs s / 2) := by
  suffices key : ∀ (n : ℕ) (X : TangleDiagram S), Fintype.card X.L = n → IsEmpty X.V →
      (∀ s, ChordList X (X.legs s)) →
      (-1 : k) ^ (n / 2) • of k (fun _ : S => SiteKind.interval) X =
        chordPower k (fun s => X.numLegs s / 2) from key _ X rfl inferInstance hX
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro X hn hV hX
    by_cases hL : IsEmpty X.L
    · have h0 : n = 0 := by rw [← hn]; exact Fintype.card_eq_zero
      have hlegs : (fun s => X.numLegs s / 2) = fun _ : S => 0 := by
        funext s
        have : X.legs s = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ => isEmptyElim a
        change (X.legs s).length / 2 = 0
        rw [this, List.length_nil]
      rw [hlegs, chordPower_zero, h0]
      have e : of k (fun _ : S => SiteKind.interval) X = 1 :=
        of_iso (iso_empty_of_isEmpty X)
      rw [e]
      simp
    · rw [not_isEmpty_iff] at hL
      obtain ⟨l₀⟩ := hL
      obtain ⟨s, hs⟩ := X.legs_cover l₀
      obtain ⟨a, b, rest, hl, hab, hrest⟩ : ∃ a b rest, X.legs s = a :: b :: rest ∧
          X.graph.pair (Sum.inr a) = Sum.inr b ∧ ChordList X rest := by
        have h := hX s
        generalize X.legs s = l at h hs
        cases h with
        | nil => exact absurd hs List.not_mem_nil
        | cons a b rest hab h => exact ⟨a, b, rest, rfl, hab, h⟩
      have hne : a ≠ b := by
        rintro rfl
        exact X.graph.pair_ne _ hab
      have hcard : Fintype.card (X.removeChord hab).L + 2 = n := by
        rw [← hn, ← Fintype.card_congr (X.peelLegEquiv hne), Fintype.card_sum, Fintype.card_fin,
          add_comm]
        rfl
      have hV' : IsEmpty (X.removeChord hab).V :=
        inferInstanceAs (IsEmpty {v : X.V // X.offChord a b (Sum.inl v)})
      have hX' : ∀ t, ChordList (X.removeChord hab) ((X.removeChord hab).legs t) := fun t =>
        (hX t).restrict (X.offChord a b) (X.isPart_offChord hab)
      have hrec := ih (Fintype.card (X.removeChord hab).L) (by omega) (X.removeChord hab) rfl hV'
        hX'
      have hnum : (fun t => X.numLegs t / 2) =
          fun t => (fun t => (X.removeChord hab).numLegs t / 2) t + if t = s then 1 else 0 := by
        funext t
        change X.numLegs t / 2 = (X.removeChord hab).numLegs t / 2 + if t = s then 1 else 0
        rw [X.numLegs_eq_removeChord_add hab hl t]
        by_cases hts : t = s
        · rw [if_pos hts, if_pos hts, Nat.add_div_right _ (by norm_num : 0 < 2)]
        · rw [if_neg hts, if_neg hts, Nat.add_zero, Nat.add_zero]
      have hof : of k (fun _ : S => SiteKind.interval) X =
          of k _ (strandChord s s) * of k _ (X.removeChord hab) := by
        rw [of_mul_of_eq_of_stack]
        exact of_iso (k := k) (X.iso_stack_strandChord_removeChord_of_legs hab hl)
      have hpow : (-1 : k) ^ (n / 2) = -(-1 : k) ^ (Fintype.card (X.removeChord hab).L / 2) := by
        have : n / 2 = Fintype.card (X.removeChord hab).L / 2 + 1 := by omega
        rw [this, pow_succ]
        ring
      rw [hnum, chordPower_add_single, ← hrec, hof, hpow, mul_smul_comm, neg_smul]

/-- The class of a diagram on strands that begins with isolated chords: let a colouring with two
colours be constant along the edges, with no trivalent vertex of the colour `0`, and let the legs
of every strand be a list of chords with neighbouring feet, of the colour `0`, followed by legs
of the colour `1`. Then the diagram is, up to the sign of the number of chords of the colour `0`,
the product of the negatives of these chords with the part of the colour `1`. -/
theorem neg_one_pow_smul_of_eq_chordPower_mul (F : TangleDiagram S) (c : F.V ⊕ F.L → Fin 2)
    (hc : F.IsNodeColoring c) (hV : ∀ v, c (Sum.inl v) = 1)
    (hlegs : ∀ s, ∃ l₀ l₁, F.legs s = l₀ ++ l₁ ∧ (∀ a ∈ l₀, c (Sum.inr a) = 0) ∧
      (∀ b ∈ l₁, c (Sum.inr b) = 1) ∧ ChordList F l₀) :
    (-1 : k) ^ (Fintype.card (F.part c hc 0).L / 2) •
        of k (fun _ : S => SiteKind.interval) F =
      chordPower k (fun s => (F.part c hc 0).numLegs s / 2) * of k _ (F.part c hc 1) := by
  have hV0 : IsEmpty (F.part c hc 0).V :=
    ⟨fun v => absurd ((hV v.1).symm.trans v.2) (by decide)⟩
  have hX : ∀ s, ChordList (F.part c hc 0) ((F.part c hc 0).legs s) := by
    intro s
    obtain ⟨l₀, l₁, hl, h₀, h₁, hch⟩ := hlegs s
    have h := hch.restrict (fun a => c a = 0) (hc.isPart 0)
    have e : (F.part c hc 0).legs s = l₀.filterMap fun x =>
        if hx : c (Sum.inr x) = 0 then some (⟨x, hx⟩ : {x : F.L // c (Sum.inr x) = 0})
        else none := by
      change (F.legs s).filterMap _ = _
      rw [hl, List.filterMap_append]
      have : l₁.filterMap (fun x =>
          if hx : c (Sum.inr x) = 0 then some (⟨x, hx⟩ : {x : F.L // c (Sum.inr x) = 0})
          else none) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro b hb
        rw [dif_neg]
        rw [h₁ b hb]
        decide
      rw [this, List.append_nil]
    rw [e]
    exact h
  have hiso : Iso (fun _ : S => SiteKind.interval)
      (TangleDiagram.stack (F.part c hc 0) (F.part c hc 1)) F := by
    refine iso_stack_part_part _ F c hc fun s => SiteKind.SameLegs.of_eq _ ?_
    obtain ⟨l₀, l₁, hl, h₀, h₁, -⟩ := hlegs s
    rw [hl, List.filter_append, List.filter_append]
    have e₀ : l₀.filter (fun l => decide (c (Sum.inr l) = 0)) = l₀ :=
      List.filter_eq_self.mpr fun a ha => by simp [h₀ a ha]
    have e₁ : l₁.filter (fun l => decide (c (Sum.inr l) = 0)) = [] :=
      List.filter_eq_nil_iff.mpr fun b hb => by simp [h₁ b hb]
    have e₂ : l₀.filter (fun l => decide (c (Sum.inr l) = 1)) = [] :=
      List.filter_eq_nil_iff.mpr fun a ha => by simp [h₀ a ha]
    have e₃ : l₁.filter (fun l => decide (c (Sum.inr l) = 1)) = l₁ :=
      List.filter_eq_self.mpr fun b hb => by simp [h₁ b hb]
    rw [e₀, e₁, e₂, e₃, List.append_nil, List.nil_append]
  have hof : of k (fun _ : S => SiteKind.interval) F =
      of k _ (F.part c hc 0) * of k _ (F.part c hc 1) := by
    rw [of_mul_of_eq_of_stack]
    exact of_iso (k := k) hiso
  rw [hof, ← smul_mul_assoc, neg_one_pow_smul_of_eq_chordPower k (F.part c hc 0) hX]

end TangleSpace

end Jacobi

end
