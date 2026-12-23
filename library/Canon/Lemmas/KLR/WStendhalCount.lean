/-
Counting diagrams with crossing red strands, after Webster, Knot invariants and higher
representation theory, §6.1.
-/
import Canon.Lemmas.KLR.WStendhalDiagram
import Canon.Lemmas.KLR.WStendhalExamples
import Mathlib.Data.Set.Card

/-!
# The number of `w`-Stendhal diagrams

Without black strands a stack of pieces is a word in the crossings of neighbouring red strands. It
is a `w`-Stendhal diagram when the word is a reduced word of `w`, and two words are isotopic
diagrams when they differ by exchanging neighbouring letters that move four different strands.
With a black strand, which may carry any number of dots, there are infinitely many diagrams.

## Main definitions

* `FurtherTheory.WStendhalCount.word lam L`: the stack of the red crossings in the places `L`.
* `FurtherTheory.WStendhalCount.IsReducedWord w L`: the crossings in the places `L` draw a reduced
  string diagram of `w`.
* `FurtherTheory.WStendhalCount.FarSwap L L'`: two words differ by exchanging two neighbouring
  letters that move different strands.
* `FurtherTheory.WStendhalCount.WordClass w`: the reduced words of `w` up to such exchanges, which
  are the diagrams (`FurtherTheory.WStendhalCount.equivDiagram`).
-/

universe u

namespace FurtherTheory.WStendhalCount

open KLR KLR.WStendhalDiagram KLR.WStendhalExamples
open KLRAlgebra (lo hi)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ}

/-- Without black strands there is one arrangement of the strands. -/
theorem eq_bare (s : StendhalTriple lam (0 : Multiset I)) : s = bare lam := by
  obtain ⟨⟨i, hi⟩, κ⟩ := s
  have h1 : i = (bare lam).seq.1 := funext fun a => absurd a.isLt (by simp)
  have h2 : κ = (bare lam).kappa := by
    ext m
    have h := (κ m).isLt
    have h' := ((bare lam).kappa m).isLt
    simp only [Multiset.card_zero] at h h'
    omega
  subst h1 h2
  rfl

/-- A family over two arrangements without black strands has one member. -/
theorem card_sigma {lam' : Fin l → I → ℕ}
    (F : StendhalTriple lam' (0 : Multiset I) → StendhalTriple lam (0 : Multiset I) → Type*) :
    Nat.card (Σ s t, F s t) = Nat.card (F (bare lam') (bare lam)) :=
  letI : Unique (StendhalTriple lam' (0 : Multiset I)) := ⟨⟨bare lam'⟩, eq_bare⟩
  letI : Unique (StendhalTriple lam (0 : Multiset I)) := ⟨⟨bare lam⟩, eq_bare⟩
  Nat.card_congr ((Equiv.uniqueSigma _).trans (Equiv.uniqueSigma _))

/-- The stack of crossings of the red strands in the places `L`, listed from the top. -/
def word (lam : Fin l → I → ℕ) (L : List (Fin (l - 1))) : List (Piece lam (0 : Multiset I)) :=
  L.map fun m => redCross m (bare lam)

/-- The crossings in the places `L`, from the top, draw a reduced string diagram of `w`. -/
def IsReducedWord (w : Equiv.Perm (Fin l)) (L : List (Fin (l - 1))) : Prop :=
  (L.map fun m => Equiv.swap (lo m) (hi m)).prod = w⁻¹ ∧ L.length = inversions w

/-- The words `L` and `L'` differ by exchanging two neighbouring letters that move four different
strands. -/
def FarSwap (L L' : List (Fin (l - 1))) : Prop :=
  ∃ (u v : List (Fin (l - 1))) (m m' : Fin (l - 1)), m ≠ m' ∧ hi m ≠ lo m' ∧ hi m' ≠ lo m ∧
    L = u ++ [m, m'] ++ v ∧ L' = u ++ [m', m] ++ v

/-- Without black strands no piece of a Stendhal diagram is a local picture. -/
theorem not_isValid_inl (p : StendhalDiagram.Piece lam (0 : Multiset I)) :
    ¬ Piece.IsValid (Sum.inl p : Piece lam (0 : Multiset I)) := by
  rcases p with ⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩
  · exact absurd a.isLt (by simp)
  · exact absurd a.isLt (by simp)
  all_goals
    intro h
    have h1 : (t.kappa m : ℕ) = Nat.succ (s.kappa m) := h.2.1
    have h2 := (t.kappa m).isLt
    simp only [Multiset.card_zero] at h2
    omega

/-- A stack without black strands is the stack of a word. -/
theorem exists_eq_word {D : List (Piece lam (0 : Multiset I))}
    {s t : StendhalTriple lam (0 : Multiset I)} (h : IsStack D s t) : ∃ L, D = word lam L := by
  induction D generalizing t with
  | nil => exact ⟨[], rfl⟩
  | cons p D ih =>
    obtain ⟨L, rfl⟩ := ih h.2.2
    rcases p with p | ⟨m, r⟩
    · exact absurd h.1 (not_isValid_inl p)
    · exact ⟨m :: L, by rw [eq_bare r]; rfl⟩

/-- A word is a stack. -/
theorem isStack_word (L : List (Fin (l - 1))) (s t : StendhalTriple lam (0 : Multiset I)) :
    IsStack (word lam L) s t := by
  induction L generalizing t with
  | nil => exact (eq_bare s).trans (eq_bare t).symm
  | cons m L ih => exact ⟨rfl, (eq_bare t).symm, ih _⟩

/-- The stack of a word is reduced exactly when the word is. -/
theorem isReducedFor_word (w : Equiv.Perm (Fin l)) (L : List (Fin (l - 1))) :
    IsReducedFor w (word lam L) ↔ IsReducedWord w L := by
  have h1 : redPerm (word lam L) = (L.map fun m => Equiv.swap (lo m) (hi m)).prod := by
    rw [redPerm, word, List.map_map]
    rfl
  have h2 : ((word lam L).map Piece.redCount).sum = L.length := by
    simp [word, Piece.redCount, redCross, Function.comp_def]
  rw [IsReducedFor, h1, h2, IsReducedWord]

/-- Different words are different stacks. -/
theorem word_injective : Function.Injective (word lam) :=
  List.map_injective_iff.2 fun _ _ h => congrArg Prod.fst (Sum.inr_injective h)

/-- Two words are stacks that differ by one exchange of heights exactly when they differ by
exchanging two neighbouring letters that move different strands. -/
theorem slide_word {L L' : List (Fin (l - 1))} :
    Slide (word lam L) (word lam L') ↔ FarSwap L L' := by
  constructor
  · rintro ⟨u, v, p, q, he, h, h'⟩
    have no : ∀ x ∈ p, ∀ y, x ≠ Sum.inl y := by
      intro x hx y e
      have h1 : x ∈ word lam L := h ▸ (by simp [hx])
      subst e
      simp [word, redCross] at h1
    rcases he with ⟨p', q', he, rfl, rfl⟩ | ⟨m, b, s, rfl, rfl⟩ | ⟨m, a, s, rfl, rfl⟩ |
      ⟨m, m', s, t, -, -, rfl, rfl⟩ | ⟨m, m', s, t, -, -, rfl, rfl⟩ |
      ⟨m, m', s, h1, h2, h3, rfl, rfl⟩
    · cases p' with
      | nil =>
        rcases he with ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, h, _⟩ |
          ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ | ⟨_, _, _, _, h, _⟩ |
          ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩ | ⟨_, _, _, _, _, _, _, h, _⟩
        all_goals simp at h
      | cons x p' => exact absurd rfl (no _ (by simp) x)
    · exact absurd rfl (no _ (List.mem_cons_of_mem _ List.mem_cons_self) _)
    · exact absurd rfl (no _ (List.mem_cons_of_mem _ List.mem_cons_self) _)
    · exact absurd rfl (no _ (List.mem_cons_of_mem _ List.mem_cons_self) _)
    · exact absurd rfl (no _ (List.mem_cons_of_mem _ List.mem_cons_self) _)
    · have e := eq_bare s
      subst e
      obtain ⟨L₁, L₂, rfl, h4, rfl⟩ := List.map_eq_append_iff.1 h
      obtain ⟨L₃, L₄, rfl, rfl, h5⟩ := List.map_eq_append_iff.1 h4
      have h6 : L₄ = [m, m'] := word_injective (lam := lam) h5
      subst h6
      exact ⟨L₃, L₂, m, m', h1, h2, h3, rfl,
        word_injective (lam := lam) (by rw [h']; simp [word])⟩
  · rintro ⟨u, v, m, m', h1, h2, h3, rfl, rfl⟩
    exact ⟨word lam u, word lam v, _, _,
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨m, m', bare lam, h1, h2, h3, rfl, rfl⟩)))),
      by simp [word], by simp [word]⟩

/-- The reduced words of `w` are the reduced stacks for `w` without black strands. -/
noncomputable def equivStack (w : Equiv.Perm (Fin l)) (s t : StendhalTriple lam (0 : Multiset I)) :
    {L : List (Fin (l - 1)) // IsReducedWord w L} ≃
      {D : List (Piece lam (0 : Multiset I)) // IsStack D s t ∧ IsReducedFor w D} :=
  Equiv.ofBijective
    (fun L => ⟨word lam L.1, isStack_word L.1 s t, (isReducedFor_word w L.1).2 L.2⟩)
    ⟨fun _ _ h => Subtype.ext (word_injective (congrArg Subtype.val h)), fun ⟨D, h, h'⟩ => by
      obtain ⟨L, rfl⟩ := exists_eq_word h
      exact ⟨⟨L, (isReducedFor_word w L).1 h'⟩, rfl⟩⟩

/-- The reduced words of `w` up to exchanging neighbouring letters that move different strands. -/
def WordClass (w : Equiv.Perm (Fin l)) : Type :=
  Quot fun L L' : {L : List (Fin (l - 1)) // IsReducedWord w L} => FarSwap L.1 L'.1

/-- Without black strands the `w`-Stendhal diagrams are the reduced words of `w` up to exchanging
neighbouring letters that move different strands. -/
noncomputable def equivDiagram (w : Equiv.Perm (Fin l))
    (s : StendhalTriple (lam ∘ ⇑w⁻¹) (0 : Multiset I)) (t : StendhalTriple lam (0 : Multiset I)) :
    WordClass w ≃ WStendhalDiagram lam w s t :=
  Quot.congr (equivStack w _ t) fun _ _ => slide_word.symm

/-- The identity has one reduced word, without letters. -/
theorem isReducedWord_one_iff (L : List (Fin (l - 1))) :
    IsReducedWord 1 L ↔ L = [] := by
  have h0 : inversions (1 : Equiv.Perm (Fin l)) = 0 :=
    Finset.card_eq_zero.2 <| Finset.filter_eq_empty_iff.2 fun x _ hx => hx.1.asymm hx.2
  refine ⟨fun h => List.length_eq_zero_iff.1 (h.2.trans h0), ?_⟩
  rintro rfl
  exact ⟨by simp, h0.symm⟩

/-- A crossing of two neighbouring strands has one reduced word. -/
theorem isReducedWord_swap_iff (m : Fin (l - 1)) (L : List (Fin (l - 1))) :
    IsReducedWord (Equiv.swap (lo m) (hi m)) L ↔ L = [m] := by
  have hlo (m : Fin (l - 1)) : (lo m : ℕ) = m := rfl
  have hhi (m : Fin (l - 1)) : (hi m : ℕ) = m + 1 := rfl
  have h1 : inversions (Equiv.swap (lo m) (hi m)) = 1 := by
    refine Finset.card_eq_one.2 ⟨(lo m, hi m), Finset.ext fun x => ?_⟩
    simp only [Finset.mem_filter_univ, Finset.mem_singleton, Equiv.swap_apply_def, Prod.ext_iff,
      Fin.lt_def, Fin.ext_iff]
    split_ifs <;> simp only [hlo, hhi] at * <;> omega
  constructor
  · intro h
    obtain ⟨m', rfl⟩ := List.length_eq_one_iff.1 (h.2.trans h1)
    have h2 : Equiv.swap (lo m') (hi m') (lo m) = hi m := by
      have := congrArg (· (lo m)) h.1
      simpa using this
    rw [Equiv.swap_apply_def] at h2
    have : m' = m := by
      split_ifs at h2 <;> simp only [Fin.ext_iff, hlo, hhi] at * <;> omega
    rw [this]
  · rintro rfl
    exact ⟨by simp, h1.symm⟩

/-- Two crossings of four different strands have two reduced words. -/
theorem isReducedWord_far_iff (L : List (Fin 3)) :
    IsReducedWord (l := 4) (Equiv.swap 0 1 * Equiv.swap 2 3) L ↔ L = [0, 2] ∨ L = [2, 0] := by
  constructor
  · intro h
    have h2 : L.length = 2 := h.2.trans (by decide)
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h2
    revert a b
    unfold IsReducedWord
    decide
  · rintro (rfl | rfl) <;> unfold IsReducedWord <;> decide

/-- The reversal of three strands has two reduced words. -/
theorem isReducedWord_longest_iff (L : List (Fin 2)) :
    IsReducedWord (l := 3) (Equiv.swap 0 2) L ↔ L = [0, 1, 0] ∨ L = [1, 0, 1] := by
  constructor
  · intro h
    have h2 : L.length = 3 := h.2.trans (by decide)
    obtain ⟨a, b, c, rfl⟩ := List.length_eq_three.1 h2
    revert a b c
    unfold IsReducedWord
    decide
  · rintro (rfl | rfl) <;> unfold IsReducedWord <;> decide

/-- There is one reduced diagram of the identity. -/
theorem card_wordClass_one : Nat.card (WordClass (1 : Equiv.Perm (Fin l))) = 1 := by
  refine Nat.card_eq_one_iff_exists.2 ⟨Quot.mk _ ⟨[], (isReducedWord_one_iff _).2 rfl⟩, fun x => ?_⟩
  induction x using Quot.ind with
  | mk L => exact congrArg (Quot.mk _) (Subtype.ext ((isReducedWord_one_iff _).1 L.2))

/-- There is one reduced diagram of the crossing of two neighbouring strands. -/
theorem card_wordClass_swap (m : Fin (l - 1)) :
    Nat.card (WordClass (Equiv.swap (lo m) (hi m))) = 1 := by
  refine Nat.card_eq_one_iff_exists.2
    ⟨Quot.mk _ ⟨[m], (isReducedWord_swap_iff m _).2 rfl⟩, fun x => ?_⟩
  induction x using Quot.ind with
  | mk L => exact congrArg (Quot.mk _) (Subtype.ext ((isReducedWord_swap_iff m _).1 L.2))

/-- Two crossings of four different strands draw one diagram, at whatever heights. -/
theorem card_wordClass_far :
    Nat.card (WordClass (Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3)) = 1 := by
  refine Nat.card_eq_one_iff_exists.2
    ⟨Quot.mk _ ⟨[0, 2], (isReducedWord_far_iff _).2 (Or.inl rfl)⟩, fun x => ?_⟩
  induction x using Quot.ind with
  | mk L =>
    obtain ⟨L, hL⟩ := L
    rcases (isReducedWord_far_iff _).1 hL with rfl | rfl
    · rfl
    · exact Quot.sound ⟨[], [], 2, 0, by decide, by decide, by decide, rfl, rfl⟩

/-- There are two reduced diagrams of the reversal of three strands. -/
theorem card_wordClass_longest : Nat.card (WordClass (Equiv.swap (0 : Fin 3) 2)) = 2 := by
  have no : ∀ L L' : {L : List (Fin 2) // IsReducedWord (l := 3) (Equiv.swap 0 2) L},
      ¬ FarSwap (l := 3) L.1 L'.1 := by
    rintro L L' ⟨u, v, m, m', h1, h2, h3, -, -⟩
    revert h1 h2 h3
    revert m m'
    decide
  have hb : Function.Bijective (Quot.mk
      fun L L' : {L : List (Fin (3 - 1)) // IsReducedWord (Equiv.swap (0 : Fin 3) 2) L} =>
        FarSwap L.1 L'.1) := by
    refine ⟨fun a b h => ?_, Quot.mk_surjective⟩
    have h' := Quot.eqvGen_exact h
    induction h' with
    | rel a b hab => exact (no _ _ hab).elim
    | refl a => rfl
    | symm a b _ ih => exact (ih (Quot.eqvGen_sound ‹_›)).symm
    | trans a b c h1 h2 ih1 ih2 =>
      exact (ih1 (Quot.eqvGen_sound h1)).trans (ih2 (Quot.eqvGen_sound h2))
  rw [WordClass, ← Nat.card_congr (Equiv.ofBijective _ hb)]
  have e : {L : List (Fin 2) | IsReducedWord (l := 3) (Equiv.swap 0 2) L} =
      {[0, 1, 0], [1, 0, 1]} := Set.ext isReducedWord_longest_iff
  exact (Nat.card_coe_set_eq _).trans ((congrArg Set.ncard e).trans (Set.ncard_pair (by decide)))

variable {ν : Multiset I} {w : Equiv.Perm (Fin l)}

/-- Exchanging the heights of two pieces keeps their number. -/
theorem length_eq_of_slide {D D' : List (Piece lam ν)} (h : Slide D D') :
    D.length = D'.length := by
  obtain ⟨u, v, p, q, he, rfl, rfl⟩ := h
  have e : p.length = q.length := by
    rcases he with ⟨p', q', he, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, -, -, rfl, rfl⟩ | ⟨_, _, _, _, -, -, rfl, rfl⟩ | ⟨_, _, _, -, -, -, rfl, rfl⟩
    · rcases he with ⟨_, _, _, -, rfl, rfl⟩ | ⟨_, _, _, -, -, rfl, rfl⟩ |
        ⟨_, _, _, -, -, -, rfl, rfl⟩ | ⟨_, _, _, _, -, rfl, rfl⟩ | ⟨_, _, _, _, -, rfl, rfl⟩ |
        ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, -, rfl, rfl⟩ |
        ⟨_, _, _, _, _, _, -, rfl, rfl⟩ | ⟨_, _, _, _, _, _, -, rfl, rfl⟩ <;> rfl
    all_goals rfl
  simp [e]

/-- With dots on a black strand each diagram gives infinitely many others. -/
theorem infinite_diagram {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (D : WStendhalDiagram lam w s t) (a : Fin (Multiset.card ν)) :
    Infinite (WStendhalDiagram lam w s t) := by
  induction D using Quot.ind with
  | mk D =>
    have h : ∀ n, IsStack ((List.replicate n (StendhalDiagram.dot a t)).map Sum.inl ++ D.1)
        (s.relabel lam) t := fun n => by
      induction n with
      | zero => exact D.2.1
      | succ n ih => exact ⟨trivial, rfl, ih⟩
    let length : WStendhalDiagram lam w s t → ℕ :=
      Quot.lift (fun D => D.1.length) fun _ _ h => length_eq_of_slide h
    refine Infinite.of_injective (fun n => WStendhalDiagram.mk _ (h n) (D.2.2.black_append _))
      fun m n e => ?_
    simpa [length, WStendhalDiagram.mk] using congrArg length e

end FurtherTheory.WStendhalCount
