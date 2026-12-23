import Canon.Jacobi.StrandAlgebra
import Canon.Lemmas.Jacobi.ChordSlide
import Canon.Lemmas.Jacobi.StrandChordDiagrams
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.Forest.SplitSumStack
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Self-chords of strands and their character

A chord whose two feet are neighbours on a strand commutes with every Jacobi diagram on the
strands: it slides along the strand. A diagram on strands is *made of self-chords* of a set `A`
of strands when each of its components is a chord with both feet on one strand of `A`. The
*character of self-chords* sends such a diagram to the class of as many isolated chords on
every strand, with the sign of the number of chords, and every other diagram to zero; it is a
multiplicative linear map with central values. Convolved with the identity along the coproduct
it gives the deframing of diagrams on strands (`Canon.Lemmas.Jacobi.Forest.Deframe`).

## Main definitions and results

* `Jacobi.TangleSpace.of_strandChord_self_mul`: a chord with neighbouring feet is central.
* `Jacobi.TangleSpace.chordPower k n`: the class of `n s` isolated chords on every strand `s`,
  with the sign of the number of chords.
* `Jacobi.TangleDiagram.IsSelfChords A D`: the diagram `D` is made of self-chords of `A`.
* `Jacobi.TangleSpace.selfChordCharacter k A`: the character of self-chords, with
  `selfChordCharacter_mul`, `selfChordCharacter_one`, `selfChordCharacter_mul_comm` and
  `selfChordCharacter_strandChord`.
-/

noncomputable section

namespace Jacobi

open TangleDiagram SmallDiagram

variable {S : Type} [DecidableEq S]

namespace TangleDiagram

/-- The legs of the chord with both feet on the strand `s`, at that strand. -/
theorem strandChord_self_legs (s : S) : (strandChord s s).legs s = ([0, 1] : List (Fin 2)) := by
  change (if s = s then [(0 : Fin 2)] else []) ++ (if s = s then [(1 : Fin 2)] else []) = [0, 1]
  rw [if_pos rfl, if_pos rfl]
  rfl

/-- The chord with both feet on the strand `s` has no leg on the other strands. -/
theorem strandChord_self_legs_of_ne {s t : S} (h : t ≠ s) :
    (strandChord s s).legs t = ([] : List (Fin 2)) := by
  change (if t = s then [(0 : Fin 2)] else []) ++ (if t = s then [(1 : Fin 2)] else []) = []
  rw [if_neg h, if_neg h]
  rfl

/-- The number of legs of the chord with both feet on the strand `s`, at each strand. -/
theorem numLegs_strandChord_self (s t : S) :
    (strandChord s s).numLegs t = if t = s then 2 else 0 := by
  change ((if t = s then [(0 : Fin 2)] else []) ++ (if t = s then [(1 : Fin 2)] else [])).length
    = _
  split_ifs <;> rfl

/-- A diagram `E` followed by a diagram `C` with legs on the strand `s` only, with the legs of
`C` moved to the start of that strand, is `C` followed by `E`. -/
theorem iso_setLegs_stack_comm (κ : S → SiteKind) (E C : TangleDiagram S) (s : S)
    (hC : ∀ t, t ≠ s → C.legs t = []) :
    Iso κ ((stack E C).setLegs s ((C.legs s).map Sum.inr ++ (E.legs s).map Sum.inl))
      (stack C E) := by
  have hperm : List.Perm (α := (stack E C).L) ((C.legs s).map Sum.inr ++ (E.legs s).map Sum.inl)
      ((stack E C).legs s) := List.perm_append_comm
  refine ⟨Equiv.sumComm E.V C.V, Equiv.sumComm E.L C.L, Diagram.sum_comm E.graph C.graph,
    fun t => ?_⟩
  refine SiteKind.SameLegs.of_eq _ ?_
  by_cases ht : t = s
  · subst ht
    refine Eq.trans ?_ (congrArg (List.map (Equiv.sumComm E.L C.L))
      (setLegs_legs_self (stack E C) hperm).symm)
    change (C.legs t).map Sum.inl ++ (E.legs t).map Sum.inr =
      ((C.legs t).map Sum.inr ++ (E.legs t).map Sum.inl).map (Equiv.sumComm E.L C.L)
    simp [Function.comp_def]
  · refine Eq.trans ?_ (congrArg (List.map (Equiv.sumComm E.L C.L))
      (setLegs_legs_of_ne (stack E C) _ ht).symm)
    change (C.legs t).map Sum.inl ++ (E.legs t).map Sum.inr =
      ((E.legs t).map Sum.inl ++ (C.legs t).map Sum.inr).map (Equiv.sumComm E.L C.L)
    rw [hC t ht]
    simp [Function.comp_def]

end TangleDiagram

namespace TangleDiagram

omit [DecidableEq S] in
/-- The number of legs of a stack at a site. -/
theorem numLegs_stack_apply (D E : TangleDiagram S) (s : S) :
    (stack D E).numLegs s = D.numLegs s + E.numLegs s := by
  change ((D.legs s).map Sum.inl ++ (E.legs s).map Sum.inr).length = _
  rw [List.length_append, List.length_map, List.length_map]
  rfl

/-- A diagram made of self-chords of the strands `A`: it has no trivalent vertex, all its legs
lie on strands of `A`, and every edge joins two legs of one strand. -/
def IsSelfChords (A : Set S) (D : TangleDiagram S) : Prop :=
  IsEmpty D.V ∧ ∀ s, ∀ l ∈ D.legs s, s ∈ A ∧
    ∃ l' ∈ D.legs s, D.graph.pair (Sum.inr l) = Sum.inr l'

omit [DecidableEq S] in
/-- A diagram with a trivalent vertex is not made of self-chords. -/
theorem not_isSelfChords_of_vertex {A : Set S} {D : TangleDiagram S} (v : D.V) :
    ¬ IsSelfChords A D := fun h => h.1.false v

omit [DecidableEq S] in
/-- The empty diagram is made of self-chords. -/
theorem isSelfChords_empty (A : Set S) : IsSelfChords A (empty S) :=
  ⟨inferInstanceAs (IsEmpty Empty), fun _ l _ => l.elim⟩

omit [DecidableEq S] in
/-- Being made of self-chords is a property of identified diagrams. -/
theorem IsSelfChords.of_iso {κ : S → SiteKind} {A : Set S} {D E : TangleDiagram S}
    (h : Iso κ D E) (hD : IsSelfChords A D) : IsSelfChords A E := by
  obtain ⟨f, g, hg, hl⟩ := h
  have := hD.1
  refine ⟨f.symm.isEmpty, fun s l hl' => ?_⟩
  obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp ((hl s).perm.mem_iff.mp hl')
  obtain ⟨hs, l₁, hl₁, hp⟩ := hD.2 s l₀ hl₀
  refine ⟨hs, g l₁, (hl s).perm.mem_iff.mpr (List.mem_map.mpr ⟨l₁, hl₁, rfl⟩), ?_⟩
  have e := Iso.pair_eq hg (Sum.inr l₀)
  rw [hp] at e
  exact e

omit [DecidableEq S] in
/-- Being made of self-chords depends on the graph and on the set of legs of each site only. -/
theorem isSelfChords_permLegs_iff {A : Set S} (D : TangleDiagram S) (σ : Equiv.Perm D.L)
    (hσ : ∀ s l, σ l ∈ D.legs s ↔ l ∈ D.legs s) :
    IsSelfChords A (D.permLegs σ) ↔ IsSelfChords A D := by
  have hmem : ∀ s (l : D.L), l ∈ (D.permLegs σ).legs s ↔ l ∈ D.legs s := by
    intro s l
    change l ∈ (D.legs s).map σ ↔ _
    constructor
    · intro h
      obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp h
      exact (hσ s l₀).mpr hl₀
    · intro h
      refine List.mem_map.mpr ⟨σ.symm l, ?_, by simp⟩
      refine (hσ s _).mp ?_
      rwa [Equiv.apply_symm_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun s l hl => ?_⟩
    obtain ⟨hs, l', hl', hp⟩ := h2 s l ((hmem s l).mpr hl)
    exact ⟨hs, l', (hmem s l').mp hl', hp⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun s l hl => ?_⟩
    obtain ⟨hs, l', hl', hp⟩ := h2 s l ((hmem s l).mp hl)
    exact ⟨hs, l', (hmem s l').mpr hl', hp⟩

omit [DecidableEq S] in
/-- Exchanging two legs of one site keeps the set of legs of every site. -/
theorem swap_mem_legs_iff (D : TangleDiagram S) {s : S} {p q : D.L} (hp : p ∈ D.legs s)
    (hq : q ∈ D.legs s) (t : S) (l : D.L) : Equiv.swap p q l ∈ D.legs t ↔ l ∈ D.legs t := by
  have key : ∀ x ∈ D.legs s, ∀ y ∈ D.legs s, (x ∈ D.legs t ↔ y ∈ D.legs t) := by
    intro x hx y hy
    by_cases hts : t = s
    · subst hts
      exact ⟨fun _ => hy, fun _ => hx⟩
    · exact ⟨fun h => absurd hx (fun hx => D.legs_disjoint t s hts h hx),
        fun h => absurd hy (fun hy => D.legs_disjoint t s hts h hy)⟩
  by_cases h1 : l = p
  · subst h1
    rw [Equiv.swap_apply_left]
    exact key q hq l hp
  · by_cases h2 : l = q
    · subst h2
      rw [Equiv.swap_apply_right]
      exact key p hp l hq
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

omit [DecidableEq S] in
/-- A stack is made of self-chords exactly if both factors are. -/
theorem isSelfChords_stack_iff {A : Set S} (D E : TangleDiagram S) :
    IsSelfChords A (stack D E) ↔ IsSelfChords A D ∧ IsSelfChords A E := by
  have hmem : ∀ s (l : D.L ⊕ E.L), l ∈ (stack D E).legs s ↔
      (∃ a ∈ D.legs s, Sum.inl a = l) ∨ ∃ b ∈ E.legs s, Sum.inr b = l := by
    intro s l
    exact (List.mem_append (s := (D.legs s).map Sum.inl) (t := (E.legs s).map Sum.inr)
      (a := l)).trans (or_congr List.mem_map List.mem_map)
  have hpl : ∀ l : D.L, (stack D E).graph.pair (Sum.inr (Sum.inl l)) =
      Diagram.sumEquiv D.V E.V D.L E.L (Sum.inl (D.graph.pair (Sum.inr l))) :=
    fun l => stack_pair_inl D E (Sum.inr l)
  have hpr : ∀ l : E.L, (stack D E).graph.pair (Sum.inr (Sum.inr l)) =
      Diagram.sumEquiv D.V E.V D.L E.L (Sum.inr (E.graph.pair (Sum.inr l))) :=
    fun l => stack_pair_inr D E (Sum.inr l)
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : IsEmpty (D.V ⊕ E.V) := h1
    rw [isEmpty_sum] at h1'
    have := h1'.1
    have := h1'.2
    refine ⟨⟨h1'.1, fun s l hl => ?_⟩, ⟨h1'.2, fun s l hl => ?_⟩⟩
    · obtain ⟨hs, l', hl', hp⟩ := h2 s (Sum.inl l) ((hmem s _).mpr (Or.inl ⟨l, hl, rfl⟩))
      refine ⟨hs, ?_⟩
      rw [hpl] at hp
      rcases hx : D.graph.pair (Sum.inr l) with ⟨v, _⟩ | l₁
      · exact isEmptyElim v
      · rw [hx] at hp
        have e : (Sum.inl l₁ : D.L ⊕ E.L) = l' := Sum.inr_injective hp
        subst e
        rcases (hmem s _).mp hl' with ⟨a, ha, hal⟩ | ⟨b, -, hb⟩
        · exact ⟨l₁, by rwa [← Sum.inl_injective hal], rfl⟩
        · exact absurd hb (by simp)
    · obtain ⟨hs, l', hl', hp⟩ := h2 s (Sum.inr l) ((hmem s _).mpr (Or.inr ⟨l, hl, rfl⟩))
      refine ⟨hs, ?_⟩
      rw [hpr] at hp
      rcases hx : E.graph.pair (Sum.inr l) with ⟨v, _⟩ | l₁
      · exact isEmptyElim v
      · rw [hx] at hp
        have e : (Sum.inr l₁ : D.L ⊕ E.L) = l' := Sum.inr_injective hp
        subst e
        rcases (hmem s _).mp hl' with ⟨a, -, ha⟩ | ⟨b, hb, hbl⟩
        · exact absurd ha (by simp)
        · exact ⟨l₁, by rwa [← Sum.inr_injective hbl], rfl⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine ⟨(isEmpty_sum.mpr ⟨h1, h3⟩ : IsEmpty (D.V ⊕ E.V)), fun s l hl => ?_⟩
    rcases (hmem s l).mp hl with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · obtain ⟨hs, l', hl', hp⟩ := h2 s a ha
      refine ⟨hs, Sum.inl l', (hmem s _).mpr (Or.inl ⟨l', hl', rfl⟩), ?_⟩
      rw [hpl, hp]
      rfl
    · obtain ⟨hs, l', hl', hp⟩ := h4 s b hb
      refine ⟨hs, Sum.inr l', (hmem s _).mpr (Or.inr ⟨l', hl', rfl⟩), ?_⟩
      rw [hpr, hp]
      rfl

omit [DecidableEq S] in
/-- A diagram made of self-chords has an even number of legs on every strand. -/
theorem IsSelfChords.even_numLegs {A : Set S} {D : TangleDiagram S} (h : IsSelfChords A D)
    (s : S) : Even (D.numLegs s) := by
  classical
  let T := {l : D.L // l ∈ D.legs s}
  have hex : ∀ l : T, ∃ l' : T, D.graph.pair (Sum.inr l.1) = Sum.inr l'.1 := fun l => by
    obtain ⟨-, l', hl', hp⟩ := h.2 s l.1 l.2
    exact ⟨⟨l', hl'⟩, hp⟩
  choose τ hτ using hex
  have hinv : Function.Involutive τ := fun l => by
    have e := hτ (τ l)
    rw [← hτ l, D.graph.pair_pair] at e
    exact Subtype.ext (Sum.inr_injective e).symm
  have hne : ∀ l, τ l ≠ l := fun l e => by
    have e' := hτ l
    rw [e] at e'
    exact D.graph.pair_ne _ e'
  have h2 := Equiv.Perm.two_dvd_card_support (σ := hinv.toPerm τ) (by
    ext l
    simp [sq, hinv l])
  have hs : (hinv.toPerm τ).support = Finset.univ := by
    ext l
    simp [Equiv.Perm.mem_support, hne l]
  have hc : Fintype.card T = D.numLegs s := by
    rw [Fintype.card_of_subtype (D.legs s).toFinset (fun x => List.mem_toFinset),
      List.toFinset_card_of_nodup (D.legs_nodup s)]
    rfl
  rw [hs, Finset.card_univ, hc] at h2
  exact even_iff_two_dvd.mpr h2

end TangleDiagram

namespace TangleSpace

variable (k : Type*) [CommRing k]

/-- A chord whose two feet are the last two legs of a strand can be moved to the start of the
strand without changing the class of the diagram. -/
theorem of_eq_of_setLegs_chord_first (κ : S → SiteKind) (F : TangleDiagram S) {s : S}
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) {a b : F.L} {r : List F.L}
    (hab : F.graph.pair (Sum.inr a) = Sum.inr b) (hl : F.legs s = r ++ [a, b]) :
    of k κ F = of k κ (F.setLegs s (a :: b :: r)) := by
  have hp : ([] ++ r ++ a :: b :: []).Perm (F.legs s) := by
    rw [hl]
    exact List.Perm.refl _
  have e := TangleDiagram.of_setLegs_chord_slide (k := k) (κ := κ) F hs hab r [] [] hp
  have e1 : ([] : List F.L) ++ r ++ a :: b :: [] = F.legs s := by rw [hl]; simp
  have e2 : ([] : List F.L) ++ a :: b :: (r ++ []) = a :: b :: r := by simp
  rw [e1, e2, setLegs_self] at e
  exact e

/-- A chord with neighbouring feet on a strand commutes with every diagram on the strands. -/
theorem of_strandChord_self_mul_of (s : S) (E : TangleDiagram S) :
    of k (fun _ : S => SiteKind.interval) (strandChord s s) * of k _ E =
      of k _ E * of k _ (strandChord s s) := by
  change stack k _ _ (of k _ (strandChord s s)) (of k _ E) =
    stack k _ _ (of k _ E) (of k _ (strandChord s s))
  rw [stack_of_of, stack_of_of]
  have hab : (TangleDiagram.stack E (strandChord s s)).graph.pair
      (Sum.inr (Sum.inr (0 : Fin 2))) = Sum.inr (Sum.inr (1 : Fin 2)) :=
    stack_pair_inr E (strandChord s s) (Sum.inr (0 : Fin 2))
  have hl : (TangleDiagram.stack E (strandChord s s)).legs s =
      (E.legs s).map Sum.inl ++ [Sum.inr (0 : Fin 2), Sum.inr (1 : Fin 2)] :=
    congrArg (fun l => (E.legs s).map Sum.inl ++ l.map Sum.inr) (strandChord_self_legs s)
  rw [of_eq_of_setLegs_chord_first k _ (TangleDiagram.stack E (strandChord s s)) (Or.inl rfl)
    hab hl]
  have key := iso_setLegs_stack_comm (fun _ : S => SiteKind.interval) E (strandChord s s) s
    (fun t ht => strandChord_self_legs_of_ne ht)
  have hc : ((strandChord s s).legs s).map (Sum.inr : Fin 2 → E.L ⊕ Fin 2) ++
      (E.legs s).map Sum.inl = Sum.inr (0 : Fin 2) :: Sum.inr (1 : Fin 2) ::
        (E.legs s).map Sum.inl :=
    congrArg (fun l => l.map (Sum.inr : Fin 2 → E.L ⊕ Fin 2) ++ (E.legs s).map Sum.inl)
      (strandChord_self_legs s)
  exact of_iso ((congrArg (fun l : List (TangleDiagram.stack E (strandChord s s)).L =>
    Iso (fun _ : S => SiteKind.interval) ((TangleDiagram.stack E (strandChord s s)).setLegs s l)
      (TangleDiagram.stack (strandChord s s) E)) hc).mp key)

/-- A chord with neighbouring feet on a strand commutes with every element of the algebra of
diagrams on the strands. -/
theorem of_strandChord_self_mul (s : S) (x : TangleSpace k (fun _ : S => SiteKind.interval)) :
    of k (fun _ : S => SiteKind.interval) (strandChord s s) * x =
      x * of k _ (strandChord s s) := by
  induction x using induction_on with
  | h0 => simp
  | hof E => exact of_strandChord_self_mul_of k s E
  | hadd x y hx hy => rw [mul_add, add_mul, hx, hy]
  | hsmul r x hx => rw [mul_smul_comm, smul_mul_assoc, hx]

/-- The class of the chord with neighbouring feet on the strand `s`, an element of the centre of
the algebra of diagrams on the strands. -/
def chordCenter (s : S) : Subalgebra.center k (TangleSpace k (fun _ : S => SiteKind.interval)) :=
  ⟨of k _ (strandChord s s), Subalgebra.mem_center_iff.mpr fun b =>
    (of_strandChord_self_mul k s b).symm⟩

/-- As an element of the algebra, `chordCenter k s` is the class of the chord with neighbouring feet
on the strand `s`. -/
@[simp]
theorem coe_chordCenter (s : S) :
    (chordCenter k s : TangleSpace k (fun _ : S => SiteKind.interval)) =
      of k _ (strandChord s s) :=
  rfl

variable [Fintype S]

/-- The product, over the strands `s`, of the `n s`-th power of minus the chord with neighbouring
feet on `s`: the class of `n s` isolated chords on every strand `s`, with the sign of the number
of chords. -/
def chordPower (n : S → ℕ) : TangleSpace k (fun _ : S => SiteKind.interval) :=
  ((∏ s, (-chordCenter k s) ^ n s : Subalgebra.center k (TangleSpace k _)) :
    TangleSpace k (fun _ : S => SiteKind.interval))

/-- With no chord on any strand, the class of the isolated chords is the unit. -/
theorem chordPower_zero : chordPower k (fun _ : S => 0) = 1 := by
  simp [chordPower]

/-- Adding the numbers of isolated chords on every strand multiplies the classes. -/
theorem chordPower_add (n n' : S → ℕ) :
    chordPower k (fun s => n s + n' s) = chordPower k n * chordPower k n' := by
  unfold chordPower
  rw [← MulMemClass.coe_mul, ← Finset.prod_mul_distrib]
  congr 1
  exact Finset.prod_congr rfl fun s _ => pow_add _ _ _

/-- Isolated chords commute with everything. -/
theorem chordPower_mul_comm (n : S → ℕ) (x : TangleSpace k (fun _ : S => SiteKind.interval)) :
    chordPower k n * x = x * chordPower k n :=
  (Subalgebra.mem_center_iff.mp (∏ s, (-chordCenter k s) ^ n s : Subalgebra.center k _).2 x).symm

/-- One more chord on the strand `s`. -/
theorem chordPower_add_single (n : S → ℕ) (s : S) :
    chordPower k (fun t => n t + if t = s then 1 else 0) =
      -(of k (fun _ : S => SiteKind.interval) (strandChord s s) * chordPower k n) := by
  rw [chordPower_add, chordPower_mul_comm, ← neg_mul]
  congr 1
  unfold chordPower
  rw [Finset.prod_eq_single s]
  · simp
  · intro t _ hts
    simp [hts]
  · exact fun h => absurd (Finset.mem_univ s) h

open Classical in
/-- The value on a diagram of the character of self-chords: a diagram made of self-chords of
the strands `A` goes to the class of as many isolated chords on every strand, with the sign of
the number of chords, and every other diagram to zero. -/
def selfChordValue (A : Set S) (D : TangleDiagram S) :
    TangleSpace k (fun _ : S => SiteKind.interval) :=
  if D.IsSelfChords A then chordPower k (fun s => D.numLegs s / 2) else 0

/-- The character of self-chords of the strands `A`: the linear map of the algebra of diagrams
on strands that sends a diagram made of `n s` chords with both feet on the strand `s`, for
strands `s` of `A`, to `(-1) ^ n` times the class of `n s` isolated chords on every strand `s`,
where `n` is the number of all chords, and every other diagram to zero. -/
def selfChordCharacter (A : Set S) :
    TangleSpace k (fun _ : S => SiteKind.interval) →ₗ[k]
      TangleSpace k (fun _ : S => SiteKind.interval) :=
  lift (selfChordValue k A)
    (fun D E h => by
      have hn : (fun s => E.numLegs s / 2) = fun s => D.numLegs s / 2 := by
        funext s
        obtain ⟨f, g, -, hl⟩ := h
        have := (hl s).perm.length_eq
        rw [List.length_map] at this
        exact congrArg (· / 2) this
      unfold selfChordValue
      by_cases hD : D.IsSelfChords A
      · rw [if_pos hD, if_pos (hD.of_iso h), hn]
      · rw [if_neg hD, if_neg fun hE => hD (hE.of_iso h.symm)])
    (fun D v i j _ => by
      unfold selfChordValue
      rw [if_neg (not_isSelfChords_of_vertex (D := D.swapSlots v i j) v),
        if_neg (not_isSelfChords_of_vertex v), neg_zero])
    (fun D v w hD _ => by
      unfold selfChordValue
      rw [if_neg (not_isSelfChords_of_vertex v),
        if_neg (not_isSelfChords_of_vertex (D := D.ihxSwap v w 1 hD (by decide)) v),
        if_neg (not_isSelfChords_of_vertex (D := D.ihxSwap v w 2 hD (by decide)) v), add_zero])
    (fun D s l₁ l₂ p q hpq _ hl => by
      have hp : p ∈ D.legs s := by rw [hl]; simp
      have hq : q ∈ D.legs s := by rw [hl]; simp
      have hn : (fun t => (D.permLegs (Equiv.swap p q)).numLegs t / 2) =
          fun t => D.numLegs t / 2 := by
        funext t
        change ((D.legs t).map (Equiv.swap p q)).length / 2 = _
        rw [List.length_map]
        rfl
      have hiff := isSelfChords_permLegs_iff (A := A) D (Equiv.swap p q)
        (fun t l => D.swap_mem_legs_iff hp hq t l)
      unfold selfChordValue
      rw [if_neg (not_isSelfChords_of_vertex (D := D.fuse p q hpq) none), hn]
      by_cases hD : D.IsSelfChords A
      · rw [if_pos hD, if_pos (hiff.mpr hD), sub_self]
      · rw [if_neg hD, if_neg fun h => hD (hiff.mp h), sub_self])
    (fun _ s _ hs _ => absurd hs (by decide))

/-- The character of self-chords on the class of a diagram is the value `selfChordValue` of the
diagram. -/
theorem selfChordCharacter_of (A : Set S) (D : TangleDiagram S) :
    selfChordCharacter k A (of k _ D) = selfChordValue k A D :=
  lift_of _ _ _ _ _ _ D

/-- The character of self-chords on a diagram made of self-chords. -/
theorem selfChordCharacter_of_of_isSelfChords {A : Set S} {D : TangleDiagram S}
    (h : D.IsSelfChords A) :
    selfChordCharacter k A (of k _ D) = chordPower k (fun s => D.numLegs s / 2) := by
  rw [selfChordCharacter_of, selfChordValue, if_pos h]

/-- The character of self-chords vanishes on the diagrams that are not made of self-chords. -/
theorem selfChordCharacter_of_of_not {A : Set S} {D : TangleDiagram S}
    (h : ¬ D.IsSelfChords A) : selfChordCharacter k A (of k _ D) = 0 := by
  rw [selfChordCharacter_of, selfChordValue, if_neg h]

/-- The character of self-chords sends the unit to the unit. -/
theorem selfChordCharacter_one (A : Set S) :
    selfChordCharacter k A (1 : TangleSpace k (fun _ : S => SiteKind.interval)) = 1 := by
  change selfChordCharacter k A (of k _ (empty S)) = 1
  rw [selfChordCharacter_of_of_isSelfChords k (isSelfChords_empty A)]
  have hn : (fun s => (empty S).numLegs s / 2) = fun _ : S => 0 :=
    funext fun s => Nat.zero_div 2
  rw [hn]
  exact chordPower_zero k

omit [DecidableEq S] [Fintype S] in
/-- The product of the classes of two diagrams on strands is the class of the stack. -/
theorem of_mul_of_eq_of_stack (D E : TangleDiagram S) :
    of k (fun _ : S => SiteKind.interval) D * of k _ E = of k _ (TangleDiagram.stack D E) :=
  stack_of_of k _ _ D E

/-- The character of self-chords is multiplicative. -/
theorem selfChordCharacter_mul (A : Set S)
    (x y : TangleSpace k (fun _ : S => SiteKind.interval)) :
    selfChordCharacter k A (x * y) = selfChordCharacter k A x * selfChordCharacter k A y := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    induction y using induction_on with
    | h0 => simp
    | hof E =>
      rw [of_mul_of_eq_of_stack]
      by_cases hD : D.IsSelfChords A
      · by_cases hE : E.IsSelfChords A
        · rw [selfChordCharacter_of_of_isSelfChords k ((isSelfChords_stack_iff D E).mpr ⟨hD, hE⟩),
            selfChordCharacter_of_of_isSelfChords k hD,
            selfChordCharacter_of_of_isSelfChords k hE, ← chordPower_add]
          congr 1
          funext s
          rw [numLegs_stack_apply]
          obtain ⟨a, ha⟩ := hD.even_numLegs s
          obtain ⟨b, hb⟩ := hE.even_numLegs s
          omega
        · rw [selfChordCharacter_of_of_not k hE,
            selfChordCharacter_of_of_not k fun h => hE ((isSelfChords_stack_iff D E).mp h).2,
            mul_zero]
      · rw [selfChordCharacter_of_of_not k hD,
          selfChordCharacter_of_of_not k fun h => hD ((isSelfChords_stack_iff D E).mp h).1,
          zero_mul]
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
    | hsmul r y hy => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, hy]
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
  | hsmul r x hx => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, hx]

/-- The values of the character of self-chords commute with everything. -/
theorem selfChordCharacter_mul_comm (A : Set S)
    (x y : TangleSpace k (fun _ : S => SiteKind.interval)) :
    selfChordCharacter k A x * y = y * selfChordCharacter k A x := by
  induction x using induction_on with
  | h0 => simp
  | hof D =>
    by_cases hD : D.IsSelfChords A
    · rw [selfChordCharacter_of_of_isSelfChords k hD]
      exact chordPower_mul_comm k _ y
    · rw [selfChordCharacter_of_of_not k hD, zero_mul, mul_zero]
  | hadd x x' hx hx' => rw [map_add, add_mul, mul_add, hx, hx']
  | hsmul r x hx => rw [map_smul, smul_mul_assoc, mul_smul_comm, hx]

omit [Fintype S] in
/-- The chord with both feet on a strand of `A` is made of self-chords of `A`. -/
theorem isSelfChords_strandChord {A : Set S} {s : S} (hs : s ∈ A) :
    (strandChord s s).IsSelfChords A := by
  refine ⟨inferInstanceAs (IsEmpty Empty), fun t l hl => ?_⟩
  have hts : t = s := by
    by_contra hne
    rw [strandChord_self_legs_of_ne hne] at hl
    exact List.not_mem_nil hl
  subst hts
  refine ⟨hs, Equiv.swap (0 : Fin 2) 1 l, ?_, rfl⟩
  rw [strandChord_self_legs]
  change Equiv.swap (0 : Fin 2) 1 l ∈ ([0, 1] : List (Fin 2))
  fin_cases l <;> simp

/-- The character of self-chords sends the chord with neighbouring feet on a strand of `A` to
its negative. -/
theorem selfChordCharacter_strandChord {A : Set S} {s : S} (hs : s ∈ A) :
    selfChordCharacter k A (of k _ (strandChord s s)) = - of k _ (strandChord s s) := by
  rw [selfChordCharacter_of_of_isSelfChords k (isSelfChords_strandChord hs)]
  have hn : (fun t => (strandChord s s).numLegs t / 2) =
      fun t => (fun _ : S => 0) t + if t = s then 1 else 0 := by
    funext t
    rw [numLegs_strandChord_self]
    by_cases hts : t = s <;> simp [hts]
  rw [hn, chordPower_add_single, chordPower_zero, mul_one]

end TangleSpace

end Jacobi

end
