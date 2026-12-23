import Canon.Lemmas.KLR.StackValue
import Canon.Lemmas.KLR.StendhalPicture.Events
import Canon.Lemmas.KLR.WStendhalPicture.Basic

/-!
# Events on strands and stacks with red crossings

A stack of pieces of a `w`-Stendhal diagram is given by its events, the crossings and dots as they
happen to the named strands from the bottom to the top. Two stacks are the same diagram up to
isotopy exactly when the same events happen on every strand, in the same order.

## Main statements

* `KLR.WStrandRow.exists_run`: every stack is the stack of some events.
* `KLR.WStrandRow.Run.swap`: successive events on different strands may be exchanged.
* `KLR.WStrandRow.Run.mk_eq_iff`: isotopy of stacks in terms of the events.
-/

universe u

namespace KLR

open KLRAlgebra (Seq lo hi)
open WStendhalDiagram (Piece IsStack IsReducedFor Slide Exchange redCross)

variable {I : Type u} {l : ℕ} {lam : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}

namespace WStrandRow

variable {i : Seq ν} {r r' r'' : WStrandRow l ν} {M M' : List (Sym2 (Strand l ν))}
  {E E' : List (Piece lam ν)} {e e' : Sym2 (Strand l ν)} {p p' : Piece lam ν}

/-- The piece of an event is a local picture between the triples of the two rows. -/
theorem Draws.isValid (h : Draws i r e p r') :
    p.IsValid ∧ p.bottom = r.triple i ∧ p.top = r'.triple i := by
  cases h with
  | inl σ h => exact h.isValid
  | redCross r σ m h => exact ⟨h, rfl, rfl⟩

/-- The pieces of successive events are a stack. -/
theorem Run.isStack (h : Run i r M E r') : IsStack E (r.triple i) (r'.triple i) := by
  induction h with
  | nil r => exact rfl
  | cons h _ ih => exact ih.append ⟨h.isValid.1, h.isValid.2.2, h.isValid.2.1.symm⟩

/-- Successive runs. -/
theorem Run.append (h : Run i r M E r') (h' : Run i r' M' E' r'') :
    Run i r (M ++ M') (E' ++ E) r'' := by
  induction h with
  | nil r => rwa [List.append_nil]
  | cons h _ ih =>
    rw [← List.append_assoc]
    exact .cons h (ih h')

/-- A run ends with a run for the last events. -/
theorem Run.exists_append (h : Run i r (M ++ M') E r'') :
    ∃ r' E₁ E₂, Run i r M E₁ r' ∧ Run i r' M' E₂ r'' ∧ E = E₂ ++ E₁ := by
  induction M generalizing r E with
  | nil => exact ⟨r, [], E, .nil r, h, by rw [List.append_nil]⟩
  | cons e M ih =>
    cases h with
    | cons h hM =>
      obtain ⟨r', E₁, E₂, h1, h2, rfl⟩ := ih hM
      exact ⟨r', _, E₂, .cons h h1, h2, by rw [List.append_assoc]⟩

/-- Every local picture over a row is the piece of an event. -/
theorem exists_draws (hp : p.IsValid) (h : p.bottom = r.triple i) :
    ∃ e r', Draws i r e p r' ∧ r'.triple i = p.top := by
  obtain ⟨r, σ⟩ := r
  rcases p with p | ⟨m, s⟩
  · obtain ⟨e, r', h1, h2⟩ := StrandRow.exists_draws (r := r) (i := i) hp h
    exact ⟨_, _, .inl σ h1, h2⟩
  · obtain rfl : s = r.triple i := h
    exact ⟨_, _, .redCross r σ m hp, rfl⟩

/-- Every stack is the stack of some events. -/
theorem exists_run {t : StendhalTriple lam ν} (h : IsStack E (r.triple i) t) :
    ∃ M r', Run i r M E r' ∧ r'.triple i = t := by
  induction E generalizing t with
  | nil => exact ⟨[], r, .nil r, h⟩
  | cons p E ih =>
    obtain ⟨M, r', hr, ht⟩ := ih h.2.2
    obtain ⟨e, r'', he, ht'⟩ := exists_draws h.1 ht.symm
    exact ⟨M ++ [e], r'', hr.append (.cons he (.nil _)), ht'.trans h.2.1⟩

/-- The event of a piece of a Stendhal diagram. -/
theorem Draws.of_inl {p : StendhalDiagram.Piece lam ν} (h : Draws i r e (Sum.inl p) r') :
    ∃ e₀, StrandRow.Draws i r.toStrandRow e₀ p r'.toStrandRow ∧ r'.red = r.red ∧
      e = e₀.map (Sum.map r.red id) := by
  cases h with
  | inl σ h => exact ⟨_, h, rfl, rfl⟩

/-- The event of a crossing of two red strands. -/
theorem Draws.of_redCross {m : Fin (l - 1)} {s : StendhalTriple lam ν}
    (h : Draws i r e (WStendhalDiagram.redCross m s) r') :
    s = r.triple i ∧ r' = ⟨r.toStrandRow, (Equiv.swap (lo m) (hi m)).trans r.red⟩ ∧
      e = s(Sum.inl (r.red (lo m)), Sum.inl (r.red (hi m))) ∧ r.kappa (lo m) = r.kappa (hi m) := by
  cases h with
  | redCross r σ m h => exact ⟨rfl, rfl, rfl, h⟩

/-- Every event of a Stendhal diagram happens to a black strand. -/
theorem exists_inr_mem {r r' : StrandRow l ν} {p : StendhalDiagram.Piece lam ν}
    (h : StrandRow.Draws i r e p r') : ∃ a, Sum.inr a ∈ e := by
  cases h <;> exact ⟨_, Sym2.mem_mk_right _ _⟩

/-- A crossing of two red strands is no event of a Stendhal diagram with other names. -/
theorem map_ne_red {r r' : StrandRow l ν} {p : StendhalDiagram.Piece lam ν}
    (h : StrandRow.Draws i r e p r') (σ : Equiv.Perm (Fin l)) (m m' : Fin l) :
    e.map (Sum.map σ id) ≠ s((Sum.inl m : Strand l ν), Sum.inl m') := fun he => by
  obtain ⟨a, ha⟩ := exists_inr_mem h
  have h1 : (Sum.inr a : Strand l ν) ∈ e.map (Sum.map σ id) := Sym2.mem_map.2 ⟨_, ha, rfl⟩
  rw [he, Sym2.mem_iff] at h1
  simp at h1

/-- Renaming the red strands is injective on events. -/
theorem map_injective (σ : Equiv.Perm (Fin l)) :
    Function.Injective (Sym2.map (Sum.map σ id : Strand l ν → Strand l ν)) :=
  Sym2.map.injective (Sum.map_injective.2 ⟨σ.injective, Function.injective_id⟩)

/-- A crossing of two red strands determines their places. -/
theorem eq_of_red_eq {σ : Equiv.Perm (Fin l)} {m m' : Fin (l - 1)}
    (h : s((Sum.inl (σ (lo m)) : Strand l ν), Sum.inl (σ (hi m))) =
      s(Sum.inl (σ (lo m')), Sum.inl (σ (hi m')))) : m = m' := by
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact StrandRow.lo_injective (σ.injective (Sum.inl.inj h1))
  · have h1 := Fin.mk.inj_iff.1 (σ.injective (Sum.inl.inj h1))
    have h2 := Fin.mk.inj_iff.1 (σ.injective (Sum.inl.inj h2))
    omega

/-- An event determines its piece and the row above it. -/
theorem Draws.unique (h : Draws i r e p r') (h' : Draws i r e' p' r'') (he : e = e') :
    p = p' ∧ r' = r'' := by
  cases h with
  | inl σ h =>
    cases h' with
    | inl _ h' =>
      obtain ⟨rfl, rfl⟩ := h.unique h' (map_injective σ he)
      exact ⟨rfl, rfl⟩
    | redCross _ _ m hm => exact (map_ne_red h σ _ _ he).elim
  | redCross r σ m hm =>
    cases h' with
    | inl _ h' => exact (map_ne_red h' σ _ _ he.symm).elim
    | redCross _ _ m' hm' =>
      obtain rfl := eq_of_red_eq he
      exact ⟨rfl, rfl⟩

/-- The events determine the stack and the row at the top. -/
theorem Run.unique (h : Run i r M E r') (h' : Run i r M E' r'') : E = E' ∧ r' = r'' := by
  induction h generalizing E' with
  | nil r =>
    cases h'
    exact ⟨rfl, rfl⟩
  | cons h _ ih =>
    cases h' with
    | cons h₁ h₂ =>
      obtain ⟨rfl, rfl⟩ := h.unique h₁ rfl
      obtain ⟨rfl, rfl⟩ := ih h₂
      exact ⟨rfl, rfl⟩

/-- A piece over a row determines its event and the row above it. -/
theorem Draws.unique_of_piece (h : Draws i r e p r') (h' : Draws i r e' p' r'') (hp : p = p') :
    e = e' ∧ r' = r'' := by
  cases h with
  | inl σ h =>
    cases h' with
    | inl _ h' =>
      obtain ⟨rfl, rfl⟩ := h.unique_of_piece h' (Sum.inl.inj hp)
      exact ⟨rfl, rfl⟩
    | redCross _ _ m hm => cases hp
  | redCross r σ m hm =>
    cases h' with
    | inl _ h' => cases hp
    | redCross _ _ m' hm' =>
      obtain rfl : m = m' := (Prod.mk.inj (Sum.inr.inj hp)).1
      exact ⟨rfl, rfl⟩

/-- The stack determines the events and the row at the top. -/
theorem Run.unique_of_stack (h : Run i r M E r') (h' : Run i r M' E r'') :
    M = M' ∧ r' = r'' := by
  induction h generalizing M' with
  | nil r =>
    generalize hE : ([] : List (Piece lam ν)) = E at h'
    cases h' with
    | nil r => exact ⟨rfl, rfl⟩
    | cons h hM => exact (List.append_ne_nil_of_right_ne_nil _ (by simp) hE.symm).elim
  | @cons r r₁ r₂ e p M E h _ ih =>
    generalize hE : E ++ [p] = E' at h'
    cases h' with
    | nil r => exact (List.append_ne_nil_of_right_ne_nil _ (by simp) hE).elim
    | cons h₁ h₂ =>
      obtain ⟨rfl, hp⟩ := List.append_inj' hE rfl
      obtain ⟨rfl, rfl⟩ := h.unique_of_piece h₁ (List.cons.inj hp).1
      obtain ⟨rfl, rfl⟩ := ih h₂
      exact ⟨rfl, rfl⟩

/-! ### Exchanging two successive events -/

/-- A crossing of two red strands may be exchanged with an event on other strands. -/
theorem exchange_redCross {r r' : StrandRow l ν} {p : StendhalDiagram.Piece lam ν}
    (h : StrandRow.Draws i r e p r') {m : Fin (l - 1)} (h1 : Sum.inl (lo m) ∉ e)
    (h2 : Sum.inl (hi m) ∉ e) :
    (r.kappa (lo m) = r.kappa (hi m) ↔ r'.kappa (lo m) = r'.kappa (hi m)) ∧
      Exchange [redCross m (r'.triple i), Sum.inl p] [Sum.inl p, redCross m (r.triple i)] := by
  cases h with
  | dot r j => exact ⟨.rfl, .inr (.inl ⟨m, j, _, rfl, rfl⟩)⟩
  | cross r j h => exact ⟨.rfl, .inr (.inr (.inl ⟨m, j, _, rfl, rfl⟩))⟩
  | left r r' m' ho h =>
    have h3 : lo m ≠ m' := by
      rintro rfl
      exact h1 (Sym2.mem_mk_left _ _)
    have h4 : hi m ≠ m' := by
      rintro rfl
      exact h2 (Sym2.mem_mk_left _ _)
    have h5 : r'.kappa (lo m) = r.kappa (lo m) := h.2.2 _ h3
    have h6 : r'.kappa (hi m) = r.kappa (hi m) := h.2.2 _ h4
    exact ⟨by rw [h5, h6], .inr (.inr (.inr (.inl ⟨m, m', _, _, h3.symm, h4.symm, rfl, rfl⟩)))⟩
  | right r r' m' ho h =>
    have h3 : lo m ≠ m' := by
      rintro rfl
      exact h1 (Sym2.mem_mk_left _ _)
    have h4 : hi m ≠ m' := by
      rintro rfl
      exact h2 (Sym2.mem_mk_left _ _)
    have h5 : r.kappa (lo m) = r'.kappa (lo m) := h.2.2 _ h3
    have h6 : r.kappa (hi m) = r'.kappa (hi m) := h.2.2 _ h4
    exact ⟨by rw [h5, h6],
      .inr (.inr (.inr (.inr (.inl ⟨m, m', _, _, h3.symm, h4.symm, rfl, rfl⟩))))⟩

/-- Exchanging the names of two red strands does not change the events on other strands. -/
theorem map_swap {σ : Equiv.Perm (Fin l)} {a b : Fin l} (ha : Sum.inl a ∉ e) (hb : Sum.inl b ∉ e) :
    e.map (Sum.map ((Equiv.swap a b).trans σ) id) = e.map (Sum.map σ id) :=
  Sym2.map_congr fun x hx => by
    rcases x with x | x
    · have h1 : x ≠ a := by
        rintro rfl
        exact ha hx
      have h2 : x ≠ b := by
        rintro rfl
        exact hb hx
      exact congrArg (fun x => Sum.inl (σ x)) (Equiv.swap_apply_of_ne_of_ne h1 h2)
    · rfl

/-- Two successive events on different strands may be exchanged, and so may their pieces. -/
theorem Draws.exists_swap (h : Draws i r e p r') (h' : Draws i r' e' p' r'')
    (he : ∀ s, ¬ (s ∈ e ∧ s ∈ e')) :
    ∃ r₁ q q', Draws i r e' q r₁ ∧ Draws i r₁ e q' r'' ∧
      (Exchange [p', p] [q', q] ∨ Exchange [q', q] [p', p]) := by
  cases h with
  | @inl r r' e p σ h =>
    cases h' with
    | inl _ h' =>
      obtain ⟨r₁, q, q', h1, h2, h3⟩ := h.exists_swap h' fun s hs =>
        he _ ⟨Sym2.mem_map.2 ⟨s, hs.1, rfl⟩, Sym2.mem_map.2 ⟨s, hs.2, rfl⟩⟩
      exact ⟨_, _, _, .inl σ h1, .inl σ h2, h3.imp (fun h => .inl ⟨_, _, h, rfl, rfl⟩)
        fun h => .inl ⟨_, _, h, rfl, rfl⟩⟩
    | redCross _ _ m hm =>
      have h1 : Sum.inl (lo m) ∉ e := fun h1 =>
        he _ ⟨Sym2.mem_map.2 ⟨_, h1, rfl⟩, Sym2.mem_mk_left _ _⟩
      have h2 : Sum.inl (hi m) ∉ e := fun h2 =>
        he _ ⟨Sym2.mem_map.2 ⟨_, h2, rfl⟩, Sym2.mem_mk_right _ _⟩
      obtain ⟨h3, h4⟩ := exchange_redCross h h1 h2
      exact ⟨_, _, _, .redCross r σ m (h3.2 hm), map_swap (σ := σ) h1 h2 ▸ .inl _ h, .inl h4⟩
  | redCross r σ m hm =>
    cases h' with
    | @inl _ r' e p _ h =>
      have h1 : Sum.inl (lo m) ∉ e := fun h1 =>
        he _ ⟨Sym2.mem_mk_right _ _, Sym2.mem_map.2 ⟨_, h1, by simp⟩⟩
      have h2 : Sum.inl (hi m) ∉ e := fun h2 =>
        he _ ⟨Sym2.mem_mk_left _ _, Sym2.mem_map.2 ⟨_, h2, by simp⟩⟩
      obtain ⟨h3, h4⟩ := exchange_redCross h h1 h2
      exact ⟨_, _, _, map_swap (σ := σ) h1 h2 ▸ .inl σ h, .redCross r' σ m (h3.1 hm), .inr h4⟩
    | redCross _ _ m' hm' =>
      have h1 : lo m' ≠ lo m := fun h => he (.inl (σ (hi m))) ⟨Sym2.mem_mk_right _ _, by simp [h]⟩
      have h2 : lo m' ≠ hi m := fun h => he (.inl (σ (lo m))) ⟨Sym2.mem_mk_left _ _, by simp [h]⟩
      have h3 : hi m' ≠ lo m := fun h => he (.inl (σ (hi m))) ⟨Sym2.mem_mk_right _ _, by simp [h]⟩
      have h4 : hi m' ≠ hi m := fun h => he (.inl (σ (lo m))) ⟨Sym2.mem_mk_left _ _, by simp [h]⟩
      have h5 : Commute (Equiv.swap (lo m) (hi m)) (Equiv.swap (lo m') (hi m')) :=
        (Equiv.Perm.disjoint_swap_swap (by
          have := StrandRow.lo_ne_hi m
          have := StrandRow.lo_ne_hi m'
          simp_all [eq_comm])).commute
      have h6 := Draws.redCross (lam := lam) (i := i) r ((Equiv.swap (lo m') (hi m')).trans σ) m hm
      refine ⟨⟨r, (Equiv.swap (lo m') (hi m')).trans σ⟩, _, _, ?_, ?_, .inl (.inr (.inr (.inr (.inr
        (.inr ⟨m', m, r.triple i, ?_, ?_, ?_, rfl, rfl⟩)))))⟩
      · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h3 h4] using
          Draws.redCross (lam := lam) (i := i) r σ m' hm'
      · have h7 : (Equiv.swap (lo m') (hi m')).trans ((Equiv.swap (lo m) (hi m)).trans σ) =
            (Equiv.swap (lo m) (hi m)).trans ((Equiv.swap (lo m') (hi m')).trans σ) :=
          Equiv.ext fun x => congrArg σ (DFunLike.congr_fun h5 x)
        simpa [Equiv.swap_apply_of_ne_of_ne h1.symm h3.symm,
          Equiv.swap_apply_of_ne_of_ne h2.symm h4.symm, h7] using h6
      · exact fun h => h1 (congrArg lo h)
      · exact h3
      · exact h2.symm

/-- A swap of the events keeps the two rows, and the stack changes by an exchange of heights. -/
theorem Run.swap (h : Run i r M E r') (hM : StrandRow.Swap M M') :
    ∃ E', Run i r M' E' r' ∧ (Slide E E' ∨ Slide E' E) := by
  obtain ⟨u, v, e, e', he, rfl, rfl⟩ := hM
  obtain ⟨r₁, E₁, E₂, h1, h2, rfl⟩ := h.exists_append
  cases h2 with
  | cons h2 h3 =>
    cases h3 with
    | @cons _ r₃ _ _ p' _ E₃ h3 h4 =>
      obtain ⟨r₂, q, q', h5, h6, h7⟩ := h2.exists_swap h3 he
      refine ⟨_, h1.append (.cons h5 (.cons h6 h4)), ?_⟩
      exact h7.imp (fun h => ⟨E₃, E₁, _, _, h, by simp, by simp⟩)
        fun h => ⟨E₃, E₁, _, _, h, by simp, by simp⟩

/-! ### Events of the same diagram -/

/-- Rows are given by their rows of places and the names of the red strands. -/
theorem eq_of_toStrandRow_eq (h : r.toStrandRow = r'.toStrandRow) (h' : r.red = r'.red) :
    r = r' := by
  obtain ⟨r, σ⟩ := r
  obtain ⟨r', σ'⟩ := r'
  obtain rfl : r = r' := h
  obtain rfl : σ = σ' := h'
  rfl

/-- When a crossing of two red strands and another piece may be exchanged, the events are on
different strands, and they are exchanged. -/
theorem events_of_redCross {p : StendhalDiagram.Piece lam ν} {m : Fin (l - 1)}
    {s t : StendhalTriple lam ν} {f f' : Sym2 (Strand l ν)} {r₁ r₂ : WStrandRow l ν}
    (h : Draws i r e (Sum.inl p) r') (h' : Draws i r' e' (redCross m t) r'')
    (g : Draws i r f (redCross m s) r₁) (g' : Draws i r₁ f' (Sum.inl p) r₂)
    (hp : ∀ {r r' e}, StrandRow.Draws i r e p r' → Sum.inl (lo m) ∉ e ∧ Sum.inl (hi m) ∉ e) :
    f = e' ∧ f' = e ∧ r₂ = r'' ∧ ∀ s, ¬ (s ∈ e ∧ s ∈ e') := by
  obtain ⟨e₀, h1, h2, rfl⟩ := h.of_inl
  obtain ⟨-, rfl, rfl, -⟩ := h'.of_redCross
  obtain ⟨-, rfl, rfl, -⟩ := g.of_redCross
  obtain ⟨f₀, h3, h4, rfl⟩ := g'.of_inl
  obtain ⟨rfl, h5⟩ := h1.unique_of_piece h3 rfl
  obtain ⟨h6, h7⟩ := hp h1
  refine ⟨by rw [h2], map_swap h6 h7, eq_of_toStrandRow_eq h5.symm (h4.trans (by rw [h2])),
    fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hx.1
  rw [h2, Sym2.mem_iff] at hx
  rcases y with y | y
  · rcases hx.2 with h8 | h8
    · obtain rfl : y = lo m := by simpa using h8
      exact h6 hy
    · obtain rfl : y = hi m := by simpa using h8
      exact h7 hy
  · simp at hx

/-- When the pieces of two successive events may be exchanged, the events are on different
strands, and they are exchanged. -/
theorem events_of_exchange {q q' : Piece lam ν} {f f' : Sym2 (Strand l ν)} {r₁ r₂ : WStrandRow l ν}
    (hE : Exchange [p', p] [q', q]) (h : Draws i r e p r') (h' : Draws i r' e' p' r'')
    (g : Draws i r f q r₁) (g' : Draws i r₁ f' q' r₂) :
    f = e' ∧ f' = e ∧ r₂ = r'' ∧ ∀ s, ¬ (s ∈ e ∧ s ∈ e') := by
  rcases hE with ⟨x, y, hE, hp, hq⟩ | ⟨m, b, s, hp, hq⟩ | ⟨m, a, s, hp, hq⟩ |
    ⟨m, m', s, t, h1, h2, hp, hq⟩ | ⟨m, m', s, t, h1, h2, hp, hq⟩ | ⟨m, m', s, h1, h2, h3, hp, hq⟩
  · obtain ⟨a, a', b, b', rfl, rfl⟩ := StrandRow.exists_pair_of_exchange hE
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hp hq
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl⟩ := hq
    obtain ⟨e₀, h1, h2, rfl⟩ := h.of_inl
    obtain ⟨e₀', h3, h4, rfl⟩ := h'.of_inl
    obtain ⟨f₀, h5, h6, rfl⟩ := g.of_inl
    obtain ⟨f₀', h7, h8, rfl⟩ := g'.of_inl
    obtain ⟨rfl, rfl, h9, h10⟩ := StrandRow.events_of_exchange hE h1 h3 h5 h7
    refine ⟨by rw [h2], by rw [h6], eq_of_toStrandRow_eq h9 (by rw [h8, h6, h4, h2]),
      fun x hx => ?_⟩
    rw [h2] at hx
    obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hx.1
    obtain ⟨z, hz, hyz⟩ := Sym2.mem_map.1 hx.2
    obtain rfl := Sum.map_injective.2 ⟨r.red.injective, Function.injective_id⟩ hyz
    exact h10 z ⟨hy, hz⟩
  all_goals
    simp only [List.cons.injEq, and_true] at hp hq
    obtain ⟨rfl, rfl⟩ := hp
    obtain ⟨rfl, rfl⟩ := hq
  · refine events_of_redCross h h' g g' fun h => ?_
    obtain ⟨-, rfl⟩ := h.of_dot
    simp
  · refine events_of_redCross h h' g g' fun h => ?_
    obtain ⟨-, rfl, -⟩ := h.of_cross
    simp
  · refine events_of_redCross h h' g g' fun h => ?_
    obtain ⟨-, -, -, -, c, -, rfl⟩ := h.of_left
    simp [h1.symm, h2.symm]
  · refine events_of_redCross h h' g g' fun h => ?_
    obtain ⟨-, -, -, -, c, -, rfl⟩ := h.of_right
    simp [h1.symm, h2.symm]
  · obtain ⟨-, rfl, rfl, -⟩ := h.of_redCross
    obtain ⟨-, rfl, rfl, -⟩ := h'.of_redCross
    obtain ⟨-, rfl, rfl, -⟩ := g.of_redCross
    obtain ⟨-, rfl, rfl, -⟩ := g'.of_redCross
    have h4 : lo m ≠ lo m' := fun h => h1 (StrandRow.lo_injective h)
    have h5 : hi m ≠ hi m' := fun h => h1 (StrandRow.hi_injective h)
    have h6 : Commute (Equiv.swap (lo m) (hi m)) (Equiv.swap (lo m') (hi m')) :=
      (Equiv.Perm.disjoint_swap_swap (by
        have := StrandRow.lo_ne_hi m
        have := StrandRow.lo_ne_hi m'
        simp_all [eq_comm])).commute
    have h7 := Equiv.swap_apply_of_ne_of_ne h4 h3.symm
    have h8 := Equiv.swap_apply_of_ne_of_ne h2 h5
    have h9 := Equiv.swap_apply_of_ne_of_ne h4.symm h2.symm
    have h10 := Equiv.swap_apply_of_ne_of_ne h3 h5.symm
    refine ⟨by simp [h7, h8], by simp [h9, h10], eq_of_toStrandRow_eq rfl (Equiv.ext fun x =>
      congrArg r.red (DFunLike.congr_fun h6 x)), fun x hx => ?_⟩
    simp only [Equiv.trans_apply, h7, h8, Sym2.mem_iff] at hx
    rcases hx with ⟨rfl | rfl, h11 | h11⟩ <;> have h11 := r.red.injective (Sum.inl.inj h11)
    exacts [h4 h11.symm, h2 h11.symm, h3 h11, h5 h11.symm]

/-- A run starts with a run for the lower part of its stack. -/
theorem Run.exists_append_stack {E₁ E₂ : List (Piece lam ν)} (h : Run i r M (E₂ ++ E₁) r') :
    ∃ r₁ M₁ M₂, Run i r M₁ E₁ r₁ ∧ Run i r₁ M₂ E₂ r' ∧ M = M₁ ++ M₂ := by
  generalize hE : E₂ ++ E₁ = E at h
  induction h generalizing E₁ with
  | nil r =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.1 hE
    exact ⟨r, [], [], .nil r, .nil r, rfl⟩
  | cons h hM ih =>
    rcases List.eq_nil_or_concat' E₁ with rfl | ⟨E₁, p', rfl⟩
    · rw [List.append_nil] at hE
      subst hE
      exact ⟨_, [], _, .nil _, .cons h hM, rfl⟩
    · rw [← List.append_assoc] at hE
      obtain ⟨hE', hp⟩ := List.append_inj' hE rfl
      obtain rfl := (List.cons.inj hp).1
      obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := ih hE'
      exact ⟨r₁, _, M₂, .cons h h1, h2, rfl⟩

/-- A run of two pieces has two events. -/
theorem Run.exists_pair (h : Run i r M [p', p] r'') :
    ∃ e e' r', M = [e, e'] ∧ Draws i r e p r' ∧ Draws i r' e' p' r'' := by
  have h1 : ∀ {r r' : WStrandRow l ν} {M : List (Sym2 (Strand l ν))} {p : Piece lam ν},
      Run i r M [p] r' → ∃ e, M = [e] ∧ Draws i r e p r' := fun {r r' M p} h => by
    generalize hE : [p] = E at h
    cases h with
    | nil => cases hE
    | cons h hM =>
      obtain ⟨hE', hp⟩ := List.append_inj' (s₁ := []) hE rfl
      obtain rfl := (List.cons.inj hp).1
      subst hE'
      obtain ⟨rfl, rfl⟩ := hM.unique_of_stack (.nil _)
      exact ⟨_, rfl, h⟩
  obtain ⟨r', M₁, M₂, h2, h3, rfl⟩ := h.exists_append_stack (E₂ := [p']) (E₁ := [p])
  obtain ⟨e, rfl, h4⟩ := h1 h2
  obtain ⟨e', rfl, h5⟩ := h1 h3
  exact ⟨e, e', r', rfl, h4, h5⟩

/-- Pieces are exchanged in pairs. -/
theorem exists_pair_of_exchange {x y : List (Piece lam ν)} (h : Exchange x y) :
    ∃ p p' q q', x = [p', p] ∧ y = [q', q] := by
  rcases h with ⟨x, y, h, hp, hq⟩ | ⟨m, b, s, hp, hq⟩ | ⟨m, a, s, hp, hq⟩ |
    ⟨m, m', s, t, -, -, hp, hq⟩ | ⟨m, m', s, t, -, -, hp, hq⟩ | ⟨m, m', s, -, -, -, hp, hq⟩
  · obtain ⟨a, a', b, b', rfl, rfl⟩ := StrandRow.exists_pair_of_exchange h
    exact ⟨_, _, _, _, hp, hq⟩
  all_goals exact ⟨_, _, _, _, hp, hq⟩

/-- Runs whose stacks differ by a slide have the same row at the top, and their events differ by a
swap. -/
theorem Run.swap_of_slide (h : Run i r M E r') (h' : Run i r M' E' r'') (hE : Slide E E') :
    StrandRow.Swap M M' ∧ r'' = r' := by
  obtain ⟨u, v, x, y, hE, rfl, rfl⟩ := hE
  obtain ⟨p, p', q, q', rfl, rfl⟩ := exists_pair_of_exchange hE
  obtain ⟨r₁, M₁, M₂, h1, h2, rfl⟩ := h.exists_append_stack
  obtain ⟨r₁', M₁', M₂', h1', h2', rfl⟩ := h'.exists_append_stack
  obtain ⟨rfl, rfl⟩ := h1.unique_of_stack h1'
  obtain ⟨r₂, N₁, N₂, h3, h4, rfl⟩ := h2.exists_append_stack
  obtain ⟨r₂', N₁', N₂', h3', h4', rfl⟩ := h2'.exists_append_stack
  obtain ⟨e, e', r₃, rfl, h5, h6⟩ := h3.exists_pair
  obtain ⟨f, f', r₄, rfl, h7, h8⟩ := h3'.exists_pair
  obtain ⟨rfl, rfl, rfl, he⟩ := events_of_exchange hE h5 h6 h7 h8
  obtain ⟨rfl, rfl⟩ := h4.unique_of_stack h4'
  exact ⟨⟨M₁, N₂, _, _, he, by simp, by simp⟩, rfl⟩

end WStrandRow

namespace WStendhalDiagram

variable {E E' : List (Piece lam ν)}

/-- An exchange of heights keeps the permutation of the red strands and the number of their
crossings. -/
theorem Exchange.red_eq (h : Exchange E E') :
    redPerm E = redPerm E' ∧ (E.map Piece.redCount).sum = (E'.map Piece.redCount).sum := by
  rcases h with ⟨p, q, -, rfl, rfl⟩ | ⟨m, b, s, rfl, rfl⟩ | ⟨m, a, s, rfl, rfl⟩ |
    ⟨m, m', s, t, -, -, rfl, rfl⟩ | ⟨m, m', s, t, -, -, rfl, rfl⟩ | ⟨m, m', s, h1, h2, h3, rfl, rfl⟩
  · simp [redPerm, Function.comp_def, Piece.redPerm, Piece.redCount]
  · simp [redPerm, Piece.redPerm, Piece.redCount, redCross]
  · simp [redPerm, Piece.redPerm, Piece.redCount, redCross]
  · simp [redPerm, Piece.redPerm, Piece.redCount, redCross]
  · simp [redPerm, Piece.redPerm, Piece.redCount, redCross]
  · have h5 : Commute (Equiv.swap (lo m) (hi m)) (Equiv.swap (lo m') (hi m')) :=
      (Equiv.Perm.disjoint_swap_swap (by
        have := StrandRow.lo_ne_hi m
        have := StrandRow.lo_ne_hi m'
        have : lo m ≠ lo m' := fun h => h1 (StrandRow.lo_injective h)
        have : hi m ≠ hi m' := fun h => h1 (StrandRow.hi_injective h)
        simp_all [eq_comm])).commute
    simpa [redPerm, Piece.redPerm, Piece.redCount, redCross] using h5.eq

/-- An exchange of heights keeps the diagram of the red strands reduced. -/
theorem Slide.isReducedFor_iff (h : Slide E E') : IsReducedFor w E ↔ IsReducedFor w E' := by
  obtain ⟨u, v, p, q, h, rfl, rfl⟩ := h
  obtain ⟨h1, h2⟩ := h.red_eq
  simp only [IsReducedFor, redPerm, List.map_append, List.prod_append, List.sum_append] at h1 ⊢
  rw [h1, h2]

end WStendhalDiagram

namespace WStrandRow

variable {i : Seq ν} {r r' r'' : WStrandRow l ν} {M M' : List (Sym2 (Strand l ν))}
  {E E' : List (Piece lam ν)} {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}

/-- **Isotopy and events.** Two stacks over the same row are the same `w`-Stendhal diagram exactly
when the same events happen on every strand, in the same order. -/
theorem Run.mk_eq_iff (h : Run i r M E r') (h' : Run i r M' E' r'')
    (hs : r.triple i = s.relabel lam) (hE : IsStack E (s.relabel lam) t) (hw : IsReducedFor w E)
    (hE' : IsStack E' (s.relabel lam) t) (hw' : IsReducedFor w E') :
    WStendhalDiagram.mk E hE hw = WStendhalDiagram.mk E' hE' hw' ↔ ∀ x : Strand l ν,
      M.filter (fun e => decide (x ∈ e)) = M'.filter (fun e => decide (x ∈ e)) := by
  constructor
  · have key : ∀ {x y : {D : List (Piece lam ν) // IsStack D (s.relabel lam) t ∧ IsReducedFor w D}},
        Relation.EqvGen (fun x y => Slide x.1 y.1) x y → ∀ {M M' r₁ r₂}, Run i r M x.1 r₁ →
          Run i r M' y.1 r₂ → ∀ x : Strand l ν, M.filter (fun e => decide (x ∈ e)) =
            M'.filter (fun e => decide (x ∈ e)) := fun {x y} hxy => by
      induction hxy with
      | rel x y hxy => exact fun h h' => (h.swap_of_slide h' hxy).1.filter_eq
      | refl x => exact fun h h' _ => by rw [(h.unique_of_stack h').1]
      | symm x y _ ih => exact fun h h' s => (ih h' h s).symm
      | trans x y z _ _ ih ih' =>
        intro M M' r₁ r₂ h h'
        obtain ⟨M₀, r₀, h₀, -⟩ := exists_run (hs.symm ▸ y.2.1 : IsStack y.1 (r.triple i) t)
        exact fun s => (ih h h₀ s).trans (ih' h₀ h' s)
    exact fun h0 => key (Quot.eqvGen_exact h0) h h'
  · intro h0
    have ht : r'.triple i = t := by
      have h1 := h.isStack
      rcases E with _ | ⟨p, E⟩
      · exact h1.symm.trans (hs.trans hE)
      · exact h1.2.1.symm.trans hE.2.1
    have key : ∀ {M'}, Relation.ReflTransGen StrandRow.Swap M M' → ∃ E' hE' hw', Run i r M' E' r' ∧
        WStendhalDiagram.mk E hE hw = WStendhalDiagram.mk (s := s) (t := t) E' hE' hw' :=
      fun hM => by
        induction hM with
        | refl => exact ⟨E, hE, hw, h, rfl⟩
        | tail _ hM ih =>
          obtain ⟨E₁, hE₁, hw₁, h1, h2⟩ := ih
          obtain ⟨E₂, h3, h4⟩ := h1.swap hM
          have hw₂ : IsReducedFor w E₂ :=
            h4.elim (fun h => h.isReducedFor_iff.1 hw₁) fun h => h.isReducedFor_iff.2 hw₁
          have hE₂ : IsStack E₂ (s.relabel lam) t := hs ▸ ht ▸ h3.isStack
          refine ⟨E₂, hE₂, hw₂, h3, h2.trans ?_⟩
          exact h4.elim (fun h => Quot.sound h) fun h => (Quot.sound h :
            WStendhalDiagram.mk E₂ hE₂ hw₂ = WStendhalDiagram.mk E₁ hE₁ hw₁).symm
    obtain ⟨E₁, hE₁, hw₁, h1, h2⟩ := key (StrandRow.swaps_of_filter_eq h0)
    obtain ⟨rfl, -⟩ := h1.unique h'
    exact h2

end WStrandRow

end KLR
