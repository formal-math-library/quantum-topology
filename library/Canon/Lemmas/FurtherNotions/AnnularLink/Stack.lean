/-
Annular tangles with the same diagram are isotopic.
-/
import Canon.Lemmas.PlanarAlgebra.AnnularTL.GluingIsotopy
import Canon.Lemmas.FurtherNotions.AnnularLink.Uniqueness

/-!
# Lists of slices up to isotopy

The lists of slices up to isotopy that end at a closed lower edge have an annular action. With their
lower points moved to the upper edge, all lists with one hole are made from this hole. So a list is
determined up to isotopy by the annular diagram that it draws, if no circle bounds a disc.

## Main definitions

* `FurtherNotions.AnnularLink.Stack N b`: lists of slices between two edges, up to isotopy.
* `FurtherNotions.AnnularLink.stackAction`: their annular action.

## Main results

* `FurtherNotions.AnnularLink.Stack.IsMade.around`: every list is made from its hole.
* `FurtherNotions.AnnularLink.isIsotopic_of_drawing_eq`: tangles with the same diagram are isotopic.
-/

namespace FurtherNotions.AnnularLink

open AnnularTL PlanarAlgebraB Drawing

/-- The lists of slices between an upper edge with `N` points and a lower edge with `b` points, up
to isotopies that fix both edges and turn no hole. -/
def Stack (N b : ℕ) : Type :=
  Quot fun w w' : { w : List HSlice // Rows N w b } => Step (fun x => x.2.isSome) w.1 w'.1

namespace Stack

variable {N K b c i j : ℕ} {w w' : List HSlice}

/-- A list of slices fits between edges with given numbers of points. -/
theorem _root_.FurtherNotions.AnnularLink.rows_cast (h : Rows N w b) (e : N = K) : Rows K w b :=
  e ▸ h

/-- One more string on the right. -/
theorem _root_.FurtherNotions.AnnularLink.rows_succ (h : Rows N w b) : Rows (N + 1) w (b + 1) :=
  Drawing.map_shift_zero w ▸ rows_shift h 0 1

/-- The hole with strings on both sides. -/
theorem _root_.FurtherNotions.AnnularLink.rows_hole (a r i : ℕ) :
    Rows (a + r + i) [(i, Sum.inr ⟨a, none⟩)] (a + r + i) :=
  ⟨show i + a ≤ _ by omega, show a + r + i - a + a = _ by omega⟩

/-- The class of a list of slices that fits. -/
def mk (w : List HSlice) (h : Rows N w b) : Stack N b :=
  Quot.mk _ ⟨w, h⟩

/-- Equal lists have equal classes. -/
theorem mk_eq (h : Rows N w b) (e : w = w') : mk w h = mk w' (e ▸ h) := by
  subst e
  rfl

/-- Two distant slices exchange heights. -/
theorem mk_exchange (g t : HSlice) (h : Rows N (g :: t.shift (g.pos + g.bot) :: w) b)
    (h' : Rows N (t.shift (g.pos + g.top) :: g :: w) b) : mk _ h = mk _ h' :=
  Quot.sound ⟨[], w, _, _, rfl, rfl, Or.inr (Or.inl ⟨g, t.2, t.1, rfl, rfl⟩)⟩

/-- One more slice above. -/
def cons (g : HSlice) (h : g.pos + g.top ≤ N) : Stack (N - g.top + g.bot) b → Stack N b :=
  Quot.map (fun w => ⟨g :: w.1, h, w.2⟩) fun _ _ hs => hs.append_left [g]

/-- More slices below. -/
def append (v : List HSlice) (h : Rows b v c) : Stack N b → Stack N c :=
  Quot.map (fun w => ⟨w.1 ++ v, rows_append w.2 h⟩) fun _ _ hs => hs.append_right v

/-- A slice on the right of all others moves to the lower edge. -/
theorem mk_right (h : Rows N w b) (e : Bool) (h₁ : Rows K ((N, Sum.inl e) :: w) c)
    (h₂ : Rows K (w ++ [(b, Sum.inl e)]) c) : mk _ h₁ = mk _ h₂ := by
  induction w generalizing N K with
  | nil =>
    obtain rfl : N = b := h
    rfl
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hg
    rw [show g.pos + g.top + d - g.top + g.bot = g.pos + g.bot + d by omega] at hw
    have h₃ : Rows K (g :: (g.pos + g.bot + d, Sum.inl e) :: w) c := by
      obtain ⟨h₃, h₄, h₅⟩ := h₁
      rcases e with _ | _
      · have h₃' : g.pos + g.top + d + 2 ≤ K := h₃
        exact ⟨h₂.1, show g.pos + g.bot + d + 2 ≤ K - g.top + g.bot by omega, rows_cast h₅
          (show K - 2 + 0 - g.top + g.bot = K - g.top + g.bot - 2 + 0 by omega)⟩
      · have h₃' : g.pos + g.top + d + 0 ≤ K := h₃
        exact ⟨h₂.1, show g.pos + g.bot + d + 0 ≤ K - g.top + g.bot by omega, rows_cast h₅
          (show K - 0 + 2 - g.top + g.bot = K - g.top + g.bot - 0 + 2 by omega)⟩
    exact (mk_exchange g (d, Sum.inl e) h₃ h₁).symm.trans
      (congrArg (cons g h₃.1) (ih hw h₃.2 h₂.2))

/-- A slice on the left of all others moves to the lower edge. -/
theorem mk_left (g : HSlice) (w : List HSlice)
    (h₁ : Rows N (g :: w.map (Slice.shift (g.pos + g.bot))) c)
    (h₂ : Rows N (w.map (Slice.shift (g.pos + g.top)) ++ [g]) c) : mk _ h₁ = mk _ h₂ := by
  induction w generalizing N with
  | nil => rfl
  | cons t w ih =>
    have h₃ : Rows N (t.shift (g.pos + g.top) :: g :: w.map (Slice.shift (g.pos + g.bot))) c := by
      obtain ⟨-, h₄, h₅⟩ := h₁
      have h₆ := h₂.1
      rw [Slice.pos_shift, Slice.top_shift] at h₄ h₆
      rw [Slice.top_shift, Slice.bot_shift] at h₅
      refine ⟨h₂.1, ?_, rows_cast h₅ ?_⟩ <;> rw [Slice.top_shift, Slice.bot_shift] <;> omega
    exact (mk_exchange g t h₁ h₃).trans
      (congrArg (cons (t.shift (g.pos + g.top)) h₃.1) (ih h₃.2 h₂.2))

/-- A new curve between the upper points numbered `i` and `i + 1`. -/
def add (i : ℕ) (h : i ≤ N) : Stack N b → Stack (N + 2) b :=
  cons (i, Sum.inl false) (Nat.add_le_add_right h 2)

/-- The upper points numbered `i` and `i + 1` joined. -/
def join (i : ℕ) (h : i ≤ N) : Stack (N + 2) b → Stack N b :=
  cons (i, Sum.inl true) h

/-- One more string on the left. -/
def shift : Stack N b → Stack (N + 1) (b + 1) :=
  Quot.map (fun w => ⟨w.1.map (Slice.shift 1), rows_shift w.2 1 0⟩) fun _ _ hs => hs.map_shift 1

/-- The last lower point moved to the upper edge. -/
def up : Stack N (b + 1) → Stack (N + 1) b :=
  Quot.map (fun w => ⟨w.1 ++ [(b, Sum.inl false)], rows_append (M := b + 2) (rows_succ w.2)
    ⟨le_rfl, show b = b from rfl⟩⟩)
    fun _ _ hs => hs.append_right _

/-- A curve across the cut between the periods. -/
def wrap (x : Stack N 0) : Stack (N + 2) 0 :=
  x.shift.up

/-- Cups and caps at different places can exchange heights. -/
theorem mk_comm (u : List HSlice) (e e' : Bool) (hij : i ≤ j)
    (h : Rows N (u ++ (i, Sum.inl e) :: (j + (bif e then 2 else 0), Sum.inl e') :: w) b)
    (h' : Rows N (u ++ (j + (bif e then 0 else 2), Sum.inl e') :: (i, Sum.inl e) :: w) b) :
    mk _ h = mk _ h' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  refine Quot.sound ⟨u, w, [_, _], [_, _], (List.append_assoc _ [_, _] _).symm,
    (List.append_assoc _ [_, _] _).symm,
    Or.inr (Or.inl ⟨(i, Sum.inl e), Sum.inl e', d, ?_, ?_⟩)⟩ <;>
    cases e <;> simp [Slice.pos, Slice.top, Slice.bot, Nat.add_right_comm]

/-- Two new curves can be drawn in either order. -/
theorem add_add (hij : i ≤ j) (hj : j ≤ N) (x : Stack N b) :
    add (j + 2) (by omega) (add i (by omega) x) = add i (by omega) (add j hj x) :=
  Quot.inductionOn x fun _ => (mk_comm [] false false hij _ _).symm

/-- Two pairs of points can be joined in either order. -/
theorem join_join (hij : i ≤ j) (hj : j ≤ N) (x : Stack (N + 2 + 2) b) :
    join i (by omega) (join (j + 2) (by omega) x) = join j hj (join i (by omega) x) :=
  Quot.inductionOn x fun _ => mk_comm [] true true hij _ _

/-- A new curve and joined points after it can be drawn in either order. -/
theorem join_add_of_le (hij : i ≤ j) (hj : j ≤ N) (x : Stack (N + 2) b) :
    join (j + 2) (by omega) (add i (by omega) x) = add i (by omega) (join j hj x) :=
  Quot.inductionOn x fun _ => (mk_comm [] false true hij _ _).symm

/-- A new curve and joined points before it can be drawn in either order. -/
theorem join_add_of_ge (hij : i ≤ j) (hj : j ≤ N) (x : Stack (N + 2) b) :
    join i (by omega) (add (j + 2) (by omega) x) = add j hj (join i (by omega) x) :=
  Quot.inductionOn x fun _ => mk_comm [] true false hij _ _

/-- A zigzag, its middle part going back, is pulled straight. -/
theorem join_succ_add (h : i + 1 ≤ N) (x : Stack N b) : join (i + 1) h (add i (by omega) x) = x :=
  Quot.inductionOn x fun w =>
    Quot.sound ⟨[], w.1, [_, _], [], rfl, rfl, Or.inl ⟨⟨i, Or.inr rfl⟩, rfl⟩⟩

/-- A zigzag, its middle part going forwards, is pulled straight. -/
theorem join_add_succ (h : i + 1 ≤ N) (x : Stack N b) : join i (by omega) (add (i + 1) h x) = x :=
  Quot.inductionOn x fun w =>
    Quot.sound ⟨[], w.1, [_, _], [], rfl, rfl, Or.inl ⟨⟨i, Or.inl rfl⟩, rfl⟩⟩

/-- A new curve can be drawn before or after the curve across the cut. -/
theorem wrap_add (h : i ≤ N) (x : Stack N 0) :
    wrap (add i h x) = add (i + 1) (by omega) (wrap x) :=
  Quot.inductionOn x fun _ => congrArg (Quot.mk _) (Subtype.ext
    (congrArg (fun j => (j, Sum.inl false) :: _) (Nat.add_comm 1 i)))

/-- Points can be joined before or after the curve across the cut is drawn. -/
theorem wrap_join (h : i ≤ N) (x : Stack (N + 2) 0) :
    wrap (join i h x) = join (i + 1) (by omega) (wrap x) :=
  Quot.inductionOn x fun _ => congrArg (Quot.mk _) (Subtype.ext
    (congrArg (fun j => (j, Sum.inl true) :: _) (Nat.add_comm 1 i)))

/-- Two nested curves at the lower edge. -/
theorem rows_cups : Rows 4 [(1, Sum.inl false), (0, Sum.inl false)] 0 :=
  ⟨show 1 + 2 ≤ 4 by omega, show 0 + 2 ≤ 2 by omega, rfl⟩

/-- Two curves across the cut. -/
theorem wrap_wrap_mk (h : Rows N w 0) : wrap (wrap (mk w h)) =
    append _ rows_cups (mk (w.map (Slice.shift 2)) (rows_shift h 2 2)) := by
  refine congrArg (Quot.mk _) (Subtype.ext ?_)
  simp [Slice.shift, ← Nat.add_assoc]

/-- Two curves across the cut, joined on one side of it, are a new curve on the other side. -/
theorem join_zero_wrap_wrap (x : Stack N 0) :
    join 0 (Nat.zero_le _) (wrap (wrap x)) = add N le_rfl x := by
  induction x using Quot.inductionOn with
  | _ w =>
    obtain ⟨w, hw⟩ := w
    have h₁ : Rows (N + 2) (w.map (Slice.shift 0) ++ [(0, Sum.inl true)]) 4 :=
      rows_append (rows_shift hw 0 2) ⟨Nat.zero_le _, rfl⟩
    have h₂ : Rows (N + 2) (w ++ [(0, Sum.inl false)]) 0 :=
      rows_append (rows_succ (rows_succ hw)) ⟨le_rfl, rfl⟩
    refine (congrArg _ (wrap_wrap_mk hw)).trans ((congrArg (append _ rows_cups)
      (mk_left (0, Sum.inl true) w ⟨Nat.zero_le _, rows_shift hw 2 2⟩ h₁)).trans ?_)
    refine Eq.trans ?_ (mk_right hw false ⟨le_rfl, hw⟩ h₂).symm
    refine Quot.sound ⟨w, [(0, Sum.inl false)], [Slice.cap 0, Slice.cup 1], [], ?_, ?_,
      Or.inl ⟨⟨0, Or.inl rfl⟩, rfl⟩⟩
    · show w.map (Slice.shift 0) ++ [Slice.cap 0] ++ [Slice.cup 1, Slice.cup 0] = _
      rw [Drawing.map_shift_zero]
      exact (List.append_assoc _ [_] _).trans (List.append_assoc _ [_, _] [_]).symm
    · rw [List.append_nil]

/-- Two curves across the cut, joined behind it, are a new curve before it. -/
theorem join_last_wrap_wrap (x : Stack N 0) :
    join (N + 2) le_rfl (wrap (wrap x)) = add 0 (Nat.zero_le _) x := by
  induction x using Quot.inductionOn with
  | _ w =>
    obtain ⟨w, hw⟩ := w
    have h₁ : Rows (N + 2) (w.map (Slice.shift 2) ++ [(2, Sum.inl true)]) 4 :=
      rows_append (rows_shift hw 2 0) ⟨le_rfl, rfl⟩
    have h₂ : Rows (N + 2) (w.map (Slice.shift 2) ++ [(0, Sum.inl false)]) 0 :=
      rows_append (rows_shift hw 2 0) ⟨le_rfl, rfl⟩
    refine (congrArg _ (wrap_wrap_mk hw)).trans ((congrArg (append _ rows_cups)
      (mk_right (rows_shift hw 2 0) true ⟨le_rfl, rows_shift hw 2 2⟩ h₁)).trans ?_)
    have h₃ : Rows (N + 2) ((0, Sum.inl false) :: w.map (Slice.shift 0)) 0 :=
      ⟨Nat.le_add_left _ _, rows_shift hw 0 0⟩
    refine Eq.trans ?_ ((mk_left (0, Sum.inl false) w h₃ h₂).symm.trans ?_)
    · exact Quot.sound ⟨w.map (Slice.shift 2), [(0, Sum.inl false)], [Slice.cap 2, Slice.cup 1], [],
        (List.append_assoc _ [_] _).trans (List.append_assoc _ [_, _] [_]).symm,
        by rw [List.append_nil]; rfl, Or.inl ⟨⟨1, Or.inr rfl⟩, rfl⟩⟩
    · exact mk_eq h₃ (by rw [Drawing.map_shift_zero])

end Stack

/-- The lists of slices above a closed lower edge, continued upwards. -/
def stackAction : AnnularAction fun N => Stack N 0 where
  add := Stack.add
  join := Stack.join
  turn {N} := match N with
    | 0 => Equiv.refl _
    | N + 1 =>
      { toFun := fun x => Stack.join (N + 1) le_rfl x.wrap
        invFun := fun x => Stack.join 0 (Nat.zero_le _) x.wrap
        left_inv := fun x => by
          beta_reduce
          rw [Stack.wrap_join, Stack.join_join (Nat.zero_le N) (Nat.le_succ N),
            Stack.join_zero_wrap_wrap, Stack.join_add_succ]
        right_inv := fun x => by
          beta_reduce
          rw [Stack.wrap_join, ← Stack.join_join (Nat.succ_le_succ (Nat.zero_le N)) le_rfl,
            Stack.join_last_wrap_wrap, Stack.join_succ_add] }
  add_add := Stack.add_add
  join_join := Stack.join_join
  join_add_of_le := Stack.join_add_of_le
  join_add_of_ge := Stack.join_add_of_ge
  join_succ_add := Stack.join_succ_add
  join_add_succ := Stack.join_add_succ
  turn_add {N i} h x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
    exact (congrArg _ (Stack.wrap_add _ x)).trans (Stack.join_add_of_le h le_rfl _)
  turn_join {N i} h x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
    exact (congrArg _ (Stack.wrap_join _ x)).trans (Stack.join_join h le_rfl _).symm
  turn_add_last {N} x :=
    ((congrArg _ (Stack.wrap_add _ x)).trans (Stack.join_succ_add le_rfl _)).trans
      ((congrArg _ (Stack.wrap_add _ x)).trans (Stack.join_add_succ _ _)).symm
  join_last_turn {N} x := (Stack.join_join (Nat.zero_le N) le_rfl _).symm
  turn_zero _ := rfl

/-! ### Lists of slices are made outwards from the hole -/

namespace Stack

variable {n N b c i j : ℕ} {w : List HSlice}

/-- The last upper point moved to the lower edge. -/
def down : Stack (N + 1) b → Stack N (b + 1) :=
  Quot.map (fun w => ⟨(N, Sum.inl true) :: w.1, le_rfl, rows_succ w.2⟩)
    fun _ _ hs => hs.append_left [_]

/-- A point moved up and down again. -/
theorem down_up (x : Stack N (b + 1)) : down (up x) = x := by
  induction x using Quot.inductionOn with
  | _ w =>
    obtain ⟨w, hw⟩ := w
    have h₁ : Rows N (w ++ [(b + 1, Sum.inl true)]) (b + 3) := rows_append hw ⟨le_rfl, rfl⟩
    refine (congrArg (append [(b, Sum.inl false)] ⟨Nat.le_succ _, rfl⟩)
      (mk_right hw true ⟨le_rfl, rows_succ (rows_succ hw)⟩ h₁)).trans ?_
    exact Quot.sound ⟨w, [], [Slice.cap (b + 1), Slice.cup b], [],
      (List.append_assoc _ [_] _).trans (List.append_nil _).symm, by simp,
      Or.inl ⟨⟨b, Or.inr rfl⟩, rfl⟩⟩

/-- The lower points numbered `j` and `j + 1` joined. -/
def cup (j : ℕ) (h : j ≤ b) : Stack N (b + 2) → Stack N b :=
  append [(j, Sum.inl false)] ⟨Nat.add_le_add_right h 2, rfl⟩

/-- A new curve between the lower points numbered `j` and `j + 1`. -/
def cap (j : ℕ) (h : j ≤ b) : Stack N b → Stack N (b + 2) :=
  append [(j, Sum.inl true)] ⟨h, rfl⟩

/-- The last two cups and caps can exchange heights. -/
theorem mk_comm_last (e e' : Bool) (hij : i ≤ j)
    (h : Rows N (w ++ [(i, Sum.inl e)] ++ [(j + (bif e then 2 else 0), Sum.inl e')]) b)
    (h' : Rows N (w ++ [(j + (bif e then 0 else 2), Sum.inl e')] ++ [(i, Sum.inl e)]) b) :
    mk _ h = mk _ h' := by
  rw [List.append_assoc] at h h'
  simp only [List.append_assoc]
  exact mk_comm w e e' hij h h'

/-- Lower points can be joined before or after another point is moved up. -/
theorem up_cup (h : j ≤ b) (x : Stack N (b + 3)) :
    (x.cup j (Nat.le_succ_of_le h)).up = x.up.cup j h :=
  Quot.inductionOn x fun _ => mk_comm_last false false h _ _

/-- A new curve at the lower edge can be drawn before or after another point is moved up. -/
theorem up_cap (h : j ≤ b) (x : Stack N (b + 1)) :
    (x.cap j (Nat.le_succ_of_le h)).up = x.up.cap j h :=
  Quot.inductionOn x fun _ => mk_comm_last true false h _ _

/-- The last new curve of the lower edge, moved up. -/
theorem up_up_cap (x : Stack N b) : (x.cap b le_rfl).up.up = x.add N le_rfl := by
  induction x using Quot.inductionOn with
  | _ w =>
    obtain ⟨w, hw⟩ := w
    have h₁ : Rows (N + 2) (w ++ [(b, Sum.inl false)]) b :=
      rows_append (rows_succ (rows_succ hw)) ⟨le_rfl, rfl⟩
    refine Eq.trans ?_ (mk_right hw false ⟨le_rfl, hw⟩ h₁).symm
    exact Quot.sound ⟨w, [(b, Sum.inl false)], [Slice.cap b, Slice.cup (b + 1)], [],
      by simp [Slice.cap, Slice.cup], by simp, Or.inl ⟨⟨b, Or.inl rfl⟩, rfl⟩⟩

variable {x₀ : Stack n 0}

variable (x₀) in
/-- A list of slices with its drawing becomes one that is made from `x₀` when the lower points are
moved to the upper edge. -/
def IsMade : ∀ (b : ℕ) {N : ℕ}, Stack N b → Drawing n → Prop
  | 0, N, x, X => ∃ (k : ℕ) (D : Diagram n N × ℕ),
    X = ⟨N, D⟩ ∧ (stackAction.drawn n).Made (radial x₀) k (x, D)
  | b + 1, _, x, X => IsMade b x.up X

namespace IsMade

variable {X : Drawing n}

/-- The number of outer points. -/
theorem size {x : Stack N b} (h : IsMade x₀ b x X) : X.1 = N + b := by
  induction b generalizing N with
  | zero =>
    obtain ⟨k, D, rfl, -⟩ := h
    rfl
  | succ b ih => exact (ih h).trans (by omega)

/-- Lists with the same drawing without circles that bound discs are equal. -/
theorem eq {x y : Stack N b} (hx : IsMade x₀ b x X) (hy : IsMade x₀ b y X) (h₀ : X.2.2 = 0) :
    x = y := by
  induction b generalizing N with
  | zero =>
    obtain ⟨k, D, rfl, hx⟩ := hx
    obtain ⟨k', D', h, hy⟩ := hy
    obtain rfl := mk_injective h
    exact congrArg Prod.fst (hx.eq_of_snd_eq hy rfl h₀)
  | succ b ih => rw [← down_up x, ih hx hy, down_up]

/-- A new curve at the upper edge. -/
theorem add {x : Stack N b} (hx : IsMade x₀ b x X) (h : i ≤ N) :
    IsMade x₀ b (x.add i h) (Drawing.add i X) := by
  induction b generalizing N with
  | zero =>
    obtain ⟨k, D, rfl, hx⟩ := hx
    exact ⟨k + 1, _, add_mk h D, hx.add' h⟩
  | succ b ih =>
    have e : (x.add i h).up = x.up.add i (by omega) := Quot.inductionOn x fun _ => rfl
    rw [IsMade, e]
    exact ih hx _

/-- Points of the upper edge joined. -/
theorem join {x : Stack (N + 2) b} (hx : IsMade x₀ b x X) (h : i ≤ N) :
    IsMade x₀ b (x.join i h) (Drawing.join i X) := by
  induction b generalizing N with
  | zero =>
    obtain ⟨k, D, rfl, hx⟩ := hx
    exact ⟨k + 1, _, join_mk h D, hx.join' h⟩
  | succ b ih =>
    have e : (x.join i h).up = Stack.join i (by omega) x.up := Quot.inductionOn x fun _ => rfl
    rw [IsMade, e]
    exact ih hx _

/-- A string on the left. -/
theorem shift {x : Stack N b} (hx : IsMade x₀ b x X) :
    IsMade x₀ (b + 1) x.shift (Drawing.wrap X) := by
  induction b generalizing N with
  | zero =>
    obtain ⟨k, D, rfl, hx⟩ := hx
    have e : stackAction.turn.symm (x.add 0 (Nat.zero_le N)) = x.shift.up :=
      (congrArg (Stack.join 0 (Nat.zero_le _)) (wrap_add (Nat.zero_le N) x)).trans
        (join_add_succ (by omega) _)
    refine ⟨k + 1, glue (Diagram.rotation _ (-1)) (glue (newPair N 0 (Nat.zero_le N)) D), ?_,
      e ▸ (hx.add' (Nat.zero_le N)).turn_symm⟩
    rw [Drawing.wrap, add_mk (Nat.zero_le N)]
    rfl
  | succ b ih =>
    have e : x.shift.up = x.up.shift := Quot.inductionOn x fun w =>
      congrArg (Quot.mk _) (Subtype.ext (by simp [Slice.shift, Nat.add_comm]))
    rw [IsMade, e]
    exact ih hx

/-- A cup at the lower edge. -/
theorem cup {x : Stack N (b + 2)} (hx : IsMade x₀ (b + 2) x X) (h : j ≤ b) :
    IsMade x₀ b (x.cup j h) (Drawing.join (N + b - j) X) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d generalizing N with
  | zero =>
    have e : x.cup j le_rfl = Stack.join N le_rfl x.up.up :=
      (congrArg _ (down_up x).symm).trans (Quot.inductionOn x fun _ => rfl)
    rw [show N + (j + 0) - j = N by omega]
    exact e ▸ IsMade.join hx le_rfl
  | succ d ih =>
    rw [show N + (j + (d + 1)) - j = N + 1 + (j + d) - j by omega]
    have h₁ := ih (x := x.up) hx (Nat.le_add_right j d)
    rw [← up_cup] at h₁
    exact h₁

/-- A cap at the lower edge. -/
theorem cap {x : Stack N b} (hx : IsMade x₀ b x X) (h : j ≤ b) :
    IsMade x₀ (b + 2) (x.cap j h) (Drawing.add (N + b - j) X) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d generalizing N with
  | zero =>
    rw [show N + (j + 0) - j = N by omega]
    have h₁ := IsMade.add hx le_rfl
    rw [← up_up_cap] at h₁
    exact h₁
  | succ d ih =>
    rw [show N + (j + (d + 1)) - j = N + 1 + (j + d) - j by omega]
    have h₁ := ih (x := x.up) hx (Nat.le_add_right j d)
    rw [← up_cap] at h₁
    exact h₁

/-- More cups and caps at the lower edge. -/
theorem below {x : Stack N b} (hx : IsMade x₀ b x X) (hw : holes w = []) (h : Rows b w c) :
    IsMade x₀ c (x.append w h) (Drawing.below w X) := by
  induction w generalizing b X with
  | nil =>
    have e : b = c := h
    subst e
    have e : x.append [] h = x := Quot.inductionOn x fun _ =>
      congrArg (Quot.mk _) (Subtype.ext (List.append_nil _))
    rwa [e]
  | cons g w ih =>
    rw [holes_cons, List.append_eq_nil_iff] at hw
    have hs := hx.size
    rcases g with ⟨q, (_ | _) | ⟨k, _ | y⟩⟩
    · obtain ⟨h₁, h₂⟩ := h
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ b from (Nat.le_add_left 2 q).trans h₁)
      have hq : q ≤ b := Nat.le_of_add_le_add_right h₁
      have h₃ := ih (hx.cup hq) hw.2 h₂
      rw [show N + b - q = X.1 - 2 - q by omega] at h₃
      have e : x.append ((q, Sum.inl false) :: w) ⟨h₁, h₂⟩ = (x.cup q hq).append w h₂ :=
        Quot.inductionOn x fun _ => congrArg (Quot.mk _)
          (Subtype.ext (List.append_assoc _ [_] _).symm)
      exact e ▸ h₃
    · obtain ⟨h₁, h₂⟩ := h
      have hq : q ≤ b := h₁
      have h₃ := ih (hx.cap hq) hw.2 h₂
      rw [← hs] at h₃
      have e : x.append ((q, Sum.inl true) :: w) ⟨h₁, h₂⟩ = (x.cap q hq).append w h₂ :=
        Quot.inductionOn x fun _ => congrArg (Quot.mk _)
          (Subtype.ext (List.append_assoc _ [_] _).symm)
      exact e ▸ h₃
    · exact absurd hw.1 (by simp [Slice.hole])
    · exact y.elim

/-- The hole with strings beside it. -/
theorem hole {a : ℕ} (hX : IsMade x₀ a (mk _ (rows_hole a 0 0)) X) (r i : ℕ) :
    IsMade x₀ (a + r + i) (mk _ (rows_hole a r i)) (Drawing.wrap^[i] (Drawing.beside a r X)) := by
  induction i with
  | zero =>
    induction r with
    | zero => exact hX
    | succ r ih =>
      have e : (mk _ (rows_hole a (r + 1) 0)).up =
          (mk _ (rows_hole a r 0)).add (a + r + 0) le_rfl :=
        Quot.sound ⟨[], [], [_, _], [_, _], rfl, rfl, Or.inr (Or.inl ⟨(0, Sum.inr ⟨a, none⟩),
          Sum.inl false, r, by simp [Slice.pos, Slice.bot], by simp [Slice.pos, Slice.top]⟩)⟩
      have h := ih.add le_rfl
      rw [← e] at h
      exact h
  | succ i ih =>
    have e : mk _ (rows_hole a r (i + 1)) = (mk _ (rows_hole a r i)).shift :=
      congrArg (Quot.mk _) (Subtype.ext (by simp [Slice.shift, Nat.add_comm]))
    rw [Function.iterate_succ_apply', e]
    exact ih.shift

/-- Every list of slices with one hole is made from this hole. -/
theorem around {a : ℕ} (hX : IsMade x₀ a (mk _ (rows_hole a 0 0)) X) (hw : holes w = [a])
    (h : Rows N w b) : IsMade x₀ b (mk w h) (Drawing.around X N w) := by
  induction w generalizing N with
  | nil => simp [holes] at hw
  | cons g w ih =>
    rw [holes_cons] at hw
    rcases g with ⟨q, (_ | _) | ⟨k, _ | y⟩⟩
    · obtain ⟨h₁, h₂⟩ := h
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ N from (Nat.le_add_left 2 q).trans h₁)
      exact (ih hw h₂).add (Nat.le_of_add_le_add_right h₁)
    · exact (ih hw h.2).join h.1
    · obtain ⟨rfl, hw'⟩ : k = a ∧ holes w = [] := by simpa [Slice.hole] using hw
      obtain ⟨h₁, h₂⟩ := h
      obtain ⟨r, rfl⟩ : ∃ r, N = k + r + q := ⟨N - k - q, by
        have h₁' : q + k ≤ N := h₁
        omega⟩
      have h₃ := (hX.hole r q).below hw'
        (rows_cast h₂ (show k + r + q - k + k = k + r + q by omega))
      show IsMade x₀ b _ (Drawing.below w (Drawing.wrap^[q]
        (Drawing.beside k (k + r + q - q - k) X)))
      rw [show k + r + q - q - k = r by omega]
      exact h₃
    · exact y.elim

end IsMade

/-- Every list of slices can be taken as the first one. -/
theorem exists_isMade (x : Stack N b) (hn : n = N + b) :
    ∃ x₀ : Stack n 0, IsMade x₀ b x ⟨n, Diagram.id n, 0⟩ := by
  induction b generalizing N with
  | zero =>
    subst hn
    exact ⟨x, 0, _, rfl, .start 0⟩
  | succ b ih => exact ih x.up (by omega)

end Stack

/-! ### Isotopic tangles -/

/-- Isotopy moves keep the holes. -/
theorem holes_perm {w w' : List HSlice} (h : Step (fun x => x.2.isSome) w w') :
    (holes w).Perm (holes w') := by
  obtain ⟨u, v, l, l', rfl, rfl, hl⟩ := h
  have h₁ : (holes l).Perm (holes l') := by
    rcases hl with ⟨⟨i, rfl | rfl⟩, rfl⟩ | ⟨g, t, d, rfl, rfl⟩ | ⟨i, k, x, hx, -⟩
    · exact .refl _
    · exact .refl _
    · have e : ∀ i j, Slice.hole ((i, t) : HSlice) = Slice.hole (j, t) := fun i j => by
        rcases t with e | ⟨k, _ | x⟩ <;> rfl
      rw [holes_cons, holes_cons, holes_cons, holes_cons, e _ 0, e (g.pos + g.top + d) 0,
        show holes ([] : List HSlice) = [] from rfl, List.append_nil, List.append_nil]
      exact List.perm_append_comm
    · rcases x with _ | x
      · exact absurd hx (by simp)
      · exact x.elim
  rw [holes_append, holes_append, holes_append, holes_append]
  exact (h₁.append_left _).append_right _

variable {a b : ShadedObj}

/-- Annular tangles are isotopic if their lists of slices are. -/
theorem isIsotopic_of_mk_eq {T T' : AnnularTLTangle a b}
    (h : Stack.mk _ (rows_word T) = Stack.mk _ (rows_word T')) : T.IsIsotopic T' := by
  suffices key : ∀ x y : { w : List HSlice // Rows b.weight w b.weight },
      Relation.EqvGen (fun w w' => Step (fun x => x.2.isSome) w.1 w'.1) x y →
        ((∃ U : AnnularTLTangle a b, U.word = x.1) ↔ ∃ V : AnnularTLTangle a b, V.word = y.1) ∧
          ∀ U V : AnnularTLTangle a b, U.word = x.1 → V.word = y.1 → U.IsIsotopic V from
    (key _ _ (Quot.eqvGen_exact h)).2 T T' rfl rfl
  intro x y h
  induction h with
  | rel x y h =>
    refine ⟨⟨?_, ?_⟩, fun U V hU hV => .rel _ _ ?_⟩
    · rintro ⟨U, hU⟩
      have h₁ : holes x.1 = [a.weight] := hU ▸ holes_word U
      have h₂ : holes y.1 = [a.weight] := List.perm_singleton.1 (h₁ ▸ (holes_perm h).symm)
      refine exists_word_eq y.2 h₂ (isShaded_diagram U) (k := circles U) ?_
      rw [← around_step (two_mul _) x.2 h₁ h, ← hU]
      exact drawing_eq U
    · rintro ⟨V, hV⟩
      have h₂ : holes y.1 = [a.weight] := hV ▸ holes_word V
      have h₁ : holes x.1 = [a.weight] := List.perm_singleton.1 (h₂ ▸ holes_perm h)
      refine exists_word_eq x.2 h₁ (isShaded_diagram V) (k := circles V) ?_
      rw [around_step (two_mul _) x.2 h₁ h, ← hV]
      exact drawing_eq V
    · show Step _ U.word V.word
      rwa [hU, hV]
  | refl x =>
    refine ⟨Iff.rfl, fun U V hU hV => ?_⟩
    obtain rfl := AnnularTLTangle.word_injective (hU.trans hV.symm)
    exact .refl _
  | symm x y _ ih => exact ⟨ih.1.symm, fun U V hU hV => .symm _ _ (ih.2 V U hV hU)⟩
  | trans x y z _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun U V hU hV => ?_⟩
    obtain ⟨W, hW⟩ := ih.1.1 ⟨U, hU⟩
    exact .trans _ _ _ (ih.2 U W hU hW) (ih'.2 W V hW hV)

/-- **Annular tangles with the same diagram and no circles that bound discs are isotopic.** -/
theorem isIsotopic_of_drawing_eq {T T' : AnnularTLTangle a b} (h : drawing T = drawing T')
    (h₀ : circles T = 0) : T.IsIsotopic T' := by
  obtain ⟨x₀, hX⟩ := Stack.exists_isMade (Stack.mk _ (rows_hole a.weight 0 0)) (two_mul a.weight)
  have h' : Stack.IsMade x₀ _ (Stack.mk _ (rows_word T')) (drawing T') :=
    hX.around (holes_word T') (rows_word T')
  rw [← h] at h'
  exact isIsotopic_of_mk_eq ((hX.around (holes_word T) (rows_word T)).eq h' h₀)

end FurtherNotions.AnnularLink
