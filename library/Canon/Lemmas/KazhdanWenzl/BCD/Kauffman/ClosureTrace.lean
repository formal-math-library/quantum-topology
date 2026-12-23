/-
Framed tangles may be moved around a closure.
-/
import Canon.Lemmas.BMW.SkeinAlgebra.Relations
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TangleClosure
import Canon.Lemmas.FurtherNotions.UndirectedTangle.Monoidal

/-!
# The closure of framed tangles is a trace

The closure of a composite of two framed tangles does not depend on their order, and vertical
strands beside a tangle may be closed first.

A diagram on the right legs of some minima inside one another may be turned by half a turn and drawn
on their left legs, and the same holds at maxima.  It suffices to see this for diagrams with one
piece.

## Main definitions

* `FurtherNotions.UndirectedTangle.Turns`: two diagrams differ by half a turn.

## Main results

* `FurtherNotions.UndirectedTangle.closure_comp_comm`: the closure of a composite.
* `FurtherNotions.UndirectedTangle.exists_closure_strands`: strands are closed first.
-/

open CategoryTheory MonoidalCategory Diagram Diagram.Sliced

noncomputable section

namespace FurtherNotions.UndirectedTangle

variable {m n m' n' : ℕ} {v w w' : List (List Elementary)}

/-! ### Diagrams beside one another -/

/-- Diagrams side by side may be drawn one on top of the other in either order. -/
theorem SameFramed.exchangeWords (h : IsSliced w m n) (h' : IsSliced w' m' n') :
    SameFramed (m + m') (n + n') (w'.map (pad n 0) ++ w.map (pad 0 m'))
      (w.map (pad 0 n') ++ w'.map (pad m 0)) := by
  obtain ⟨H, e⟩ := tensor_ofRows_ofRows h h'
  obtain ⟨H₁, e₁⟩ := tensor_ofRows_ofRows h (w' := []) (m' := n') (n' := n') rfl
  obtain ⟨H₂, e₂⟩ := strands_tensor_ofRows m h'
  simp only [List.map_nil, List.nil_append] at H₁ e₁
  refine sameFramed_of_ofRows_eq (h := H) (h' := isSliced_stack H₁ H₂) ?_
  rw [← e, ← comp_ofRows H₂ H₁, ← e₁, ← e₂, ofRows_nil]
  exact tensorHom_def' (C := UndirectedTangleCat) (X₁ := ⟨m⟩) (Y₁ := ⟨n⟩) (X₂ := ⟨m'⟩) (Y₂ := ⟨n'⟩)
    (ofRows w h) (ofRows w' h')

theorem map_pad_map_pad (a b c d : ℕ) (w : List (List Elementary)) :
    (w.map (pad c d)).map (pad a b) = w.map (pad (a + c) (d + b)) := by
  simp [pad_pad]

theorem isSliced_map_pad {a b : ℕ} (h : IsSliced w m n) (l r : ℕ) (ha : a = l + m + r := by omega)
    (hb : b = l + n + r := by omega) : IsSliced (w.map (pad l r)) a b :=
  ha ▸ hb ▸ isSliced_padded h l r

/-- The outer minima are drawn first. -/
theorem minRows_add (m n : ℕ) : minRows (m + n) = (minRows m).map (pad n n) ++ minRows n := by
  induction m with
  | zero => simp [minRows]
  | succ m ih =>
    rw [Nat.add_right_comm, minRows, ih]
    simp [minRows, pad_pad, Nat.add_comm]

/-- The outer maxima are drawn last. -/
theorem maxRows_add (m n : ℕ) : maxRows (m + n) = maxRows n ++ (maxRows m).map (pad n n) := by
  induction m with
  | zero => simp [maxRows]
  | succ m ih =>
    rw [Nat.add_right_comm, maxRows, ih]
    simp [maxRows, pad_pad, Nat.add_comm]

/-! ### Half a turn -/

/-- The diagram `w` on the right legs of minima inside one another is the diagram `w'` on their left
legs, and the diagram `w'` on the left legs of maxima is the diagram `w` on their right legs. -/
structure Turns (m n : ℕ) (w w' : List (List Elementary)) : Prop where
  left : IsSliced w m n
  right : IsSliced w' n m
  min : SameFramed 0 (m + n) (w.map (pad m 0) ++ minRows m) (w'.map (pad 0 n) ++ minRows n)
  max : SameFramed (n + m) 0 (maxRows m ++ w'.map (pad 0 m)) (maxRows n ++ w.map (pad n 0))

theorem turns_min : Turns 0 2 [[.min]] [[.max]] where
  left := by decide
  right := by decide
  min := SameFramed.zag.symm.inside [] [[.min]] 0 1
  max := SameFramed.zag.symm.inside [[.max]] [] 1 0

theorem turns_max : Turns 2 0 [[.max]] [[.min]] where
  left := by decide
  right := by decide
  min := SameFramed.zig.inside [] [[.min]] 1 0
  max := SameFramed.zig.inside [[.max]] [] 0 1

theorem turns_cross (p : Bool) : Turns 2 2 [[cross p]] [[cross p]] where
  left := by cases p <;> decide
  right := by cases p <;> decide
  min := .trans (w' := [[.id, cross !p, .id], [.id, .id, .min], [.min]])
      (by simpa using (SameFramed.turnMin !p).symm.inside [] [[.min]] 1 0) <|
    .trans (w' := [[.id, cross !p, .id], [.min, .id, .id], [.min]])
      ((SameFramed.exchange [.min] [.min]).symm.inside [[.id, cross !p, .id]] [] 0 0)
      ((SameFramed.turnMin p).symm.inside [] [[.min]] 0 1)
  max := .trans (w' := [[.max], [.max, .id, .id], [.id, cross !p, .id]])
      ((SameFramed.turnMax p).inside [[.max]] [] 0 1) <|
    .trans (w' := [[.max], [.id, .id, .max], [.id, cross !p, .id]])
      ((SameFramed.exchange [.max] [.max]).symm.inside [] [[.id, cross !p, .id]] 0 0)
      (by simpa using (SameFramed.turnMax !p).inside [[.max]] [] 1 0)

/-- Vertical strands beside a diagram change their sides. -/
theorem Turns.pad (h : Turns m n w w') (l r : ℕ) :
    Turns (l + m + r) (l + n + r) (w.map (Sliced.pad l r)) (w'.map (Sliced.pad r l)) where
  left := isSliced_padded h.left l r
  right := isSliced_map_pad h.right r l
  min := by
    have key (k : ℕ) {a : ℕ} (ha : a = r + (k + k) + r) :
        IsSliced ((minRows k).map (Sliced.pad r r) ++ minRows r) 0 a :=
      isSliced_stack (isSliced_map_pad (isSliced_minRows k) r r) (isSliced_minRows r)
    rw [minRows_add (l + m), minRows_add l, minRows_add (l + n), minRows_add l]
    refine .trans (w' := (minRows l).map (Sliced.pad (r + m) (n + r)) ++
        w.map (Sliced.pad (r + m) r) ++ (minRows m).map (Sliced.pad r r) ++ minRows r)
      ((SameFramed.exchangeWords (isSliced_minRows l) h.left).inside []
        ((minRows m).map (Sliced.pad r r) ++ minRows r) (r + m) r ?_ ?_ ?_ (key m (by omega))) <|
     .trans (w' := (minRows l).map (Sliced.pad (r + m) (n + r)) ++ w'.map (Sliced.pad r (n + r)) ++
        (minRows n).map (Sliced.pad r r) ++ minRows r)
      (h.min.inside ((minRows l).map (Sliced.pad (r + m) (n + r))) (minRows r) r r ?_ ?_
        (isSliced_map_pad (isSliced_minRows l) _ _) (isSliced_minRows r))
      ((SameFramed.exchangeWords h.right (isSliced_minRows l)).inside []
        ((minRows n).map (Sliced.pad r r) ++ minRows r) r (n + r) ?_ ?_ ?_ (key n (by omega)))
    all_goals simp only [map_pad_map_pad, List.map_append, List.append_assoc, IsSliced,
      List.nil_append, Nat.add_zero, Nat.add_comm, Nat.add_left_comm]
  max := by
    have key (k : ℕ) {a : ℕ} (ha : a = r + (k + k) + r) :
        IsSliced (maxRows r ++ (maxRows k).map (Sliced.pad r r)) a 0 :=
      isSliced_stack (isSliced_maxRows r) (isSliced_map_pad (isSliced_maxRows k) r r)
    rw [maxRows_add (l + m), maxRows_add l, maxRows_add (l + n), maxRows_add l]
    refine .trans (w' := maxRows r ++ (maxRows m).map (Sliced.pad r r) ++
        w'.map (Sliced.pad r (m + r)) ++ (maxRows l).map (Sliced.pad (r + n) (m + r)))
      ((SameFramed.exchangeWords h.right (isSliced_maxRows l)).inside
        (maxRows r ++ (maxRows m).map (Sliced.pad r r)) [] r (m + r) ?_ ?_ (key m (by omega)) ?_) <|
     .trans (w' := maxRows r ++ (maxRows n).map (Sliced.pad r r) ++
        w.map (Sliced.pad (r + n) r) ++ (maxRows l).map (Sliced.pad (r + n) (m + r)))
      (h.max.inside (maxRows r) ((maxRows l).map (Sliced.pad (r + n) (m + r))) r r ?_ ?_
        (isSliced_maxRows r) (isSliced_map_pad (isSliced_maxRows l) _ _))
      ((SameFramed.exchangeWords (isSliced_maxRows l) h.left).inside
        (maxRows r ++ (maxRows n).map (Sliced.pad r r)) [] (r + n) r ?_ ?_ (key n (by omega)) ?_)
    all_goals simp only [map_pad_map_pad, List.map_append, List.append_assoc, IsSliced,
      List.append_nil, Nat.add_zero, Nat.add_comm, Nat.add_left_comm]

/-- The row of a picture turns. -/
theorem exists_turns (x : ℕ × (Bool ⊕ Bool) × ℕ) : ∃ w', Turns (simpleEnds (pictureRow x) false)
    (simpleEnds (pictureRow x) true) [pictureRow x] w' := by
  obtain ⟨l, (_ | _) | _ | _, r⟩ := x <;> rw [pictureRow, ends_pad, ends_pad]
  exacts [⟨_, (turns_cross false).pad l r⟩, ⟨_, (turns_cross true).pad l r⟩, ⟨_, turns_max.pad l r⟩,
    ⟨_, turns_min.pad l r⟩]

/-! ### Closures -/

/-- The closure of a diagram. -/
theorem closure_ofRows (h : IsSliced w n n) : ∃ H, closure (ofRows w h) =
    ofRows (maxRows n ++ w.map (pad n 0) ++ minRows n) H := by
  obtain ⟨H, e⟩ := strands_tensor_ofRows n h
  exact ⟨_, by rw [closure, e, comp_ofRows, comp_ofRows]⟩

/-- A diagram that turns may be moved around a closure. -/
theorem Turns.closure_comp (h : Turns m n w w') (y : UndirectedTangle n m) :
    closure (comp (ofRows w h.left) y) = closure (comp y (ofRows w h.left)) := by
  obtain ⟨v, hv, rfl⟩ := exists_ofRows y
  rw [comp_ofRows, comp_ofRows]
  obtain ⟨H, e⟩ := closure_ofRows (isSliced_stack hv h.left)
  obtain ⟨H', e'⟩ := closure_ofRows (isSliced_stack h.left hv)
  rw [e, e']
  have hm := isSliced_map_pad hv m 0 (a := m + n) (b := m + m)
  have hn := isSliced_map_pad hv n 0 (a := n + n) (b := n + m)
  refine SameFramed.ofRows_eq (.trans
    (w' := maxRows m ++ v.map (Sliced.pad m 0) ++ w'.map (Sliced.pad 0 n) ++ minRows n)
    (h.min.inside (maxRows m ++ v.map (Sliced.pad m 0)) [] 0 0 ?_ ?_
      (isSliced_stack (isSliced_maxRows m) (by simpa using hm)) rfl) <| .trans
      (w' := maxRows m ++ w'.map (Sliced.pad 0 m) ++ v.map (Sliced.pad n 0) ++ minRows n)
      ((SameFramed.exchangeWords h.right hv).inside (maxRows m) (minRows n) 0 0 ?_ ?_
        (by simpa using isSliced_maxRows m) (by simpa using isSliced_minRows n))
      (h.max.inside [] (v.map (Sliced.pad n 0) ++ minRows n) 0 0 ?_ ?_ rfl
        (isSliced_stack (by simpa using hn) (isSliced_minRows n)))) H H'
  all_goals simp only [SameFramed.map_pad_zero, List.map_append, List.append_assoc, List.append_nil,
    List.nil_append]

/-- **Tangles may be moved around a closure.** -/
theorem closure_comp_comm (x : UndirectedTangle m n) (y : UndirectedTangle n m) :
    closure (comp x y) = closure (comp y x) := by
  obtain ⟨w, h, rfl⟩ := exists_ofRows x
  have hs := sameFramed_pictureRows h
  rw [hs.ofRows_eq h hs.2.1]
  generalize hs.2.1 = H
  clear hs h
  revert H
  rw [pictureRows, ← List.map_reverse]
  induction (pictures w).reverse generalizing n with
  | nil =>
    rintro (rfl : m = n)
    simp only [List.map_nil, ofRows_nil, comp_strands, strands_comp]
  | cons x P ih =>
    rintro ⟨rfl, h⟩
    obtain ⟨w', h'⟩ := exists_turns x
    have e := comp_ofRows h h'.left
    change closure (comp (ofRows ([pictureRow x] ++ P.map pictureRow) _) y) =
      closure (comp y (ofRows ([pictureRow x] ++ P.map pictureRow) _))
    rw [← e, comp_assoc, ih, comp_assoc, h'.closure_comp, comp_assoc]

/-- **Vertical strands beside a tangle are closed first**: the closure is that of a composite
without them. -/
theorem exists_closure_strands (l : ℕ) (y : UndirectedTangle (l + n) (l + m)) :
    ∃ y' : UndirectedTangle n m, ∀ x : UndirectedTangle m n,
      closure (comp (tensor (strands l) x) y) = closure (comp x y') := by
  obtain ⟨v, hv, rfl⟩ := exists_ofRows y
  have hv' := isSliced_map_pad hv l 0 (a := l + l + n) (b := l + l + m)
  refine ⟨ofRows ((maxRows l).map (pad 0 m) ++ v.map (pad l 0) ++ (minRows l).map (pad 0 n))
    (isSliced_stack (isSliced_stack (isSliced_map_pad (isSliced_maxRows l) 0 m) hv')
      (isSliced_map_pad (isSliced_minRows l) 0 n)), fun x => ?_⟩
  obtain ⟨w, h, rfl⟩ := exists_ofRows x
  obtain ⟨H, e⟩ := strands_tensor_ofRows l h
  rw [e, comp_ofRows, comp_ofRows]
  obtain ⟨H₁, e₁⟩ := closure_ofRows (isSliced_stack hv H)
  obtain ⟨H₂, e₂⟩ := closure_ofRows (isSliced_stack (isSliced_stack (isSliced_stack
    (isSliced_map_pad (isSliced_maxRows l) 0 m) hv') (isSliced_map_pad (isSliced_minRows l) 0 n)) h)
  rw [e₁, e₂]
  refine SameFramed.ofRows_eq ((SameFramed.exchangeWords (isSliced_minRows l) h).inside
    (maxRows m ++ (maxRows l).map (pad m m) ++ v.map (pad (m + l) 0)) (minRows m) m 0 ?_ ?_
    (isSliced_stack (isSliced_stack (isSliced_maxRows m) (isSliced_padded (isSliced_maxRows l) m m))
      (isSliced_map_pad hv (m + l) 0)) (by simpa using isSliced_minRows m)) H₁ H₂
  · rw [minRows_add, maxRows_add]
    simp only [map_pad_map_pad, List.map_append, List.append_assoc, Nat.add_comm, Nat.add_left_comm,
      Nat.add_zero]
  · simp only [map_pad_map_pad, List.map_append, List.append_assoc, Nat.add_zero]

end FurtherNotions.UndirectedTangle
