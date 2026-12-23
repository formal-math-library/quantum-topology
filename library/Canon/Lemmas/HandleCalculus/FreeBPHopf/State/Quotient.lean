/-
Layered states: layouts with elements up to exchanges of neighbouring heights.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Sort

/-!
# Layered states

* `HandleCalculus.FreeBP.SwapData.State`: layouts with elements up to exchanges of heights.
* `HandleCalculus.FreeBP.SwapData.State.liftKey`: a function of sorted layouts as a function of
  states, computed on any layout which `liftKey_cls` relates to its sorted one.
* `HandleCalculus.FreeBP.posKey`: the key putting the chords at given positions on top.
-/

namespace HandleCalculus.FreeBP

/-- The key of a chord that puts the chords at the listed positions first, in that order. -/
def posKey : List ℕ → Chord → ℕ
  | [], u => u.1
  | i :: L, u => if Has u i then 0 else posKey L u + 1

/-- The position key tells apart the chords of a layout. -/
theorem posKey_injOn : ∀ (L : List ℕ) {l : List Chord}, Good l →
    SwapData.KeyOn (posKey L) l
  | [], l, hl => fun u hu v hv e => hl.eq_of_has hu hv (Or.inl rfl) (Or.inl e.symm)
  | i :: L, l, hl => fun u hu v hv e => by
    unfold posKey at e
    split_ifs at e with h h'
    · exact hl.eq_of_has hu hv h h'
    · exact posKey_injOn L hl u hu v hv (Nat.succ_injective e)

/-- The chord at the first listed position has key zero. -/
theorem posKey_cons_of_has {i : ℕ} {L : List ℕ} {u : Chord} (h : Has u i) :
    posKey (i :: L) u = 0 :=
  if_pos h

/-- Other chords are ranked by the remaining positions. -/
theorem posKey_cons_of_not {i : ℕ} {L : List ℕ} {u : Chord} (h : ¬ Has u i) :
    posKey (i :: L) u = posKey L u + 1 :=
  if_neg h

namespace SwapData

variable {E : Type*} (S : SwapData E)

/-- One exchange of neighbouring heights in a layout with a matching element. -/
def Step (s t : Raw E) : Prop :=
  ∃ (pre : List Chord) (a b : Chord) (post : List Chord),
    s.1 = pre ++ a :: b :: post ∧ t.1 = pre ++ b :: a :: post ∧
      t.2 = S.swap a b pre.length s.2 ∧ Good s.1 ∧ S.len s.2 = s.1.length

/-- Layouts with elements up to exchanges of heights. -/
def State : Type _ :=
  Quot S.Step

/-- The state of a layout with its element. -/
def cls (s : Raw E) : S.State :=
  Quot.mk _ s

/-- A layout with a matching element. -/
structure Valid (s : Raw E) : Prop where
  good : Good s.1
  len : S.len s.2 = s.1.length

/-- An exchange keeps a layout valid. -/
theorem Valid.exchange {pre : List Chord} {a b : Chord} {post : List Chord} {x : E}
    (h : S.Valid (pre ++ a :: b :: post, x)) :
    S.Valid (pre ++ b :: a :: post, S.swap a b pre.length x) :=
  ⟨h.good.of_perm ((List.Perm.swap b a post).append_left pre), by
    have hl := h.len
    simp only [S.len_swap, List.length_append, List.length_cons] at hl ⊢
    exact hl⟩

/-- An exchange keeps the state. -/
theorem cls_exchange {pre : List Chord} {a b : Chord} {post : List Chord} {x : E}
    (h : S.Valid (pre ++ a :: b :: post, x)) :
    S.cls (pre ++ a :: b :: post, x) = S.cls (pre ++ b :: a :: post, S.swap a b pre.length x) :=
  Quot.sound ⟨pre, a, b, post, rfl, rfl, rfl, h.good, h.len⟩

/-- Exchanges keep a layout valid. -/
theorem Moves.valid {P : Chord → Chord → Prop} {s t : Raw E} (h : S.Moves P s t) :
    S.Valid s → S.Valid t := by
  induction h with
  | refl => exact id
  | step pre a b post x _ _ ih => exact fun hs => ih hs.exchange

/-- Exchanges keep the state. -/
theorem Moves.cls_eq {P : Chord → Chord → Prop} {s t : Raw E} (h : S.Moves P s t) :
    S.Valid s → S.cls s = S.cls t := by
  induction h with
  | refl => exact fun _ => rfl
  | step pre a b post x _ _ ih => exact fun hs => (S.cls_exchange hs).trans (ih hs.exchange)

/-- The sorted form of a whole layout. -/
def sorted (key : Chord → ℕ) (s : Raw E) : Raw E :=
  S.sort key 0 s.1 s.2

/-- A whole layout is sorted by exchanges of pairs out of order. -/
theorem moves_sorted (key : Chord → ℕ) (s : Raw E) :
    S.Moves (Inverted key) s (S.sorted key s) :=
  S.moves_sort key [] s.1 s.2

/-- The sorted layout is valid. -/
theorem valid_sorted {key : Chord → ℕ} {s : Raw E} (h : S.Valid s) : S.Valid (S.sorted key s) :=
  (S.moves_sorted key s).valid S h

/-- The sorted layout has the same state. -/
theorem cls_sorted {key : Chord → ℕ} {s : Raw E} (h : S.Valid s) :
    S.cls (S.sorted key s) = S.cls s :=
  ((S.moves_sorted key s).cls_eq S h).symm

/-- Layouts one exchange apart sort alike. -/
theorem sorted_step {key : Chord → ℕ} (hkey : ∀ l, Good l → KeyOn key l) {s t : Raw E}
    (h : S.Step s t) : S.sorted key s = S.sorted key t := by
  obtain ⟨pre, a, b, post, hs, ht, hx, hg, hl⟩ := h
  obtain ⟨l, x⟩ := s
  obtain ⟨l', x'⟩ := t
  simp only at hs ht hx hg hl
  subst hs ht hx
  have := S.sort_exchange key 0 pre (x := x) hg (by omega) (hkey _ hg)
  rw [Nat.zero_add] at this
  exact this.symm

/-- States are sorted layouts: two layouts have one state if and only if they sort alike. -/
theorem cls_eq_cls_iff {key : Chord → ℕ} (hkey : ∀ l, Good l → KeyOn key l) {s t : Raw E}
    (hs : S.Valid s) (ht : S.Valid t) :
    S.cls s = S.cls t ↔ S.sorted key s = S.sorted key t :=
  ⟨fun h => congrArg (Quot.lift (S.sorted key) fun _ _ => S.sorted_step hkey) h,
    fun h => (S.cls_sorted hs).symm.trans ((congrArg S.cls h).trans (S.cls_sorted ht))⟩

/-- The states of valid layouts. -/
def IsValid (q : S.State) : Prop :=
  ∃ s, S.Valid s ∧ S.cls s = q

/-- A function of the layout sorted by the position key of `L`, as a function of states. -/
def liftKey {T : Type*} (L : List ℕ) (F : Raw E → T) : S.State → T :=
  Quot.lift (fun s => F (S.sorted (posKey L) s))
    fun _ _ h => congrArg F (S.sorted_step (fun _ => posKey_injOn L) h)

/-- The lifted function may be computed on every layout that satisfies a property kept by the
exchanges towards the sorted layout, if the function ignores these exchanges. -/
theorem liftKey_cls {T : Type*} {L : List ℕ} {F : Raw E → T} (Ok : List Chord → Prop)
    (hF : ∀ (pre : List Chord) (a b : Chord) (post : List Chord) (x : E),
      S.Valid (pre ++ a :: b :: post, x) → Ok (pre ++ a :: b :: post) →
      posKey L b < posKey L a →
      Ok (pre ++ b :: a :: post) ∧
        F (pre ++ b :: a :: post, S.swap a b pre.length x) = F (pre ++ a :: b :: post, x))
    {s : Raw E} (hs : S.Valid s) (hok : Ok s.1) : S.liftKey L F (S.cls s) = F s := by
  change F (S.sorted (posKey L) s) = F s
  have h := S.moves_sorted (posKey L) s
  revert hs hok
  generalize S.sorted (posKey L) s = t at h
  induction h with
  | refl => exact fun _ _ => rfl
  | step pre a b post x hp _ ih =>
    intro hv hk
    obtain ⟨h1, h2⟩ := hF pre a b post x hv hk hp
    exact (ih hv.exchange h1).trans h2

end SwapData

end HandleCalculus.FreeBP
