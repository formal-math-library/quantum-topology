/-
Isotopic lists of slices draw the same annular diagram.
-/
import Canon.Lemmas.FurtherNotions.AnnularLink.Slices

/-!
# Isotopy invariance of the annular diagram

An isotopy move of a list of slices with one hole does not change the annular diagram that it draws:
zigzags are pulled straight, and distant slices, the hole among them, exchange their heights.

## Main results

* `FurtherNotions.AnnularLink.Drawing.around_step`: invariance under isotopy moves.
* `FurtherNotions.AnnularLink.Drawing.around_circle`: a cap and the cup on it draw a circle.
-/

namespace FurtherNotions.AnnularLink.Drawing

open AnnularTL PlanarAlgebraB

variable {n m : ℕ} {X : Drawing n} {w : List HSlice} {N b t p a i : ℕ}

/-- An operation on drawings that commutes with everything drawn outside. -/
structure IsInner (f : Drawing m → Drawing n) : Prop where
  size : ∀ X, (f X).1 = X.1
  add : ∀ i X, add i (f X) = f (add i X)
  join : ∀ i X, join i (f X) = f (join i X)
  turn : ∀ c X, turn c (f X) = f (turn c X)

/-- The identity is an inner operation. -/
theorem isInner_id : IsInner (id : Drawing n → Drawing n) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- Diagrams glued outside a diagram with circles. -/
def after (Y : Diagram n m × ℕ) (E : Drawing m) : Drawing n :=
  ⟨E.1, (glue E.2.1 Y).1, (glue E.2.1 Y).2 + E.2.2⟩

/-- Gluing a diagram outside commutes with gluing diagrams inside. -/
theorem glue_after {s : ℕ} (F : Diagram p s) (E : Diagram m p) (k : ℕ) (Y : Diagram n m × ℕ) :
    glue F ((glue E Y).1, (glue E Y).2 + k) =
      ((glue (F.comp E) Y).1, (glue (F.comp E) Y).2 + (k + F.circles E)) := by
  have h := congrArg Prod.snd (glue_glue F E Y)
  refine Prod.ext (Diagram.comp_assoc F E Y.1).symm ?_
  simp only [glue] at h ⊢
  omega

/-- Gluing a diagram inside is an inner operation. -/
theorem isInner_after (Y : Diagram n m × ℕ) : IsInner (after Y) where
  size _ := rfl
  add i E := by
    by_cases h : i ≤ E.1
    · obtain ⟨s, E, k⟩ := E
      have h' : i ≤ s := h
      rw [add_mk h', after, add_mk h']
      exact congrArg (Sigma.mk _) (glue_after _ _ _ _)
    · rw [Drawing.add, Drawing.add, dif_neg h]
      exact dif_neg h
  join i E := by
    obtain ⟨_ | _ | s, E, k⟩ := E
    · rfl
    · rfl
    · by_cases h : i ≤ s
      · rw [join_mk h, after, join_mk h]
        exact congrArg (Sigma.mk _) (glue_after _ _ _ _)
      · rw [Drawing.join, dif_neg h]
        exact dif_neg h
  turn c E := congrArg (Sigma.mk _) (glue_after _ _ _ _)

/-- Adding a circle is an inner operation. -/
theorem isInner_circle : IsInner (circle : Drawing n → Drawing n) where
  size _ := rfl
  add i X := by
    by_cases h : i ≤ X.1
    · obtain ⟨m, X, k⟩ := X
      have h' : i ≤ m := h
      rw [add_mk h', circle, add_mk h']
      exact congrArg (Sigma.mk _) (Prod.ext rfl (Nat.add_right_comm _ _ _))
    · rw [Drawing.add, Drawing.add, dif_neg h]
      exact dif_neg h
  join i X := by
    obtain ⟨_ | _ | m, X, k⟩ := X
    · rfl
    · rfl
    · by_cases h : i ≤ m
      · rw [join_mk h, circle, join_mk h]
        exact congrArg (Sigma.mk _) (Prod.ext rfl (Nat.add_right_comm _ _ _))
      · rw [Drawing.join, dif_neg h]
        exact dif_neg h
  turn c X := congrArg (Sigma.mk _) (Prod.ext rfl (Nat.add_right_comm _ _ _))

namespace IsInner

variable {f : Drawing m → Drawing n} (hf : IsInner f)
include hf

/-- Inner operations commute with slices below the hole. -/
theorem below (w : List HSlice) (X : Drawing m) : below w (f X) = f (below w X) := by
  induction w generalizing X with
  | nil => rfl
  | cons g w ih =>
    rcases g with ⟨q, (_ | _) | x⟩
    · rw [Drawing.below, Drawing.below, hf.size, hf.join, ih]
    · rw [Drawing.below, Drawing.below, hf.size, hf.add, ih]
    · exact ih X

/-- Inner operations commute with curves beside the hole. -/
theorem beside (k r : ℕ) (X : Drawing m) : beside k r (f X) = f (beside k r X) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [Drawing.beside, Drawing.beside, ih, hf.add]

/-- Inner operations commute with curves across the cut. -/
theorem wrap_iterate (q : ℕ) (X : Drawing m) : wrap^[q] (f X) = f (wrap^[q] X) := by
  induction q generalizing X with
  | zero => rfl
  | succ q ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    exact congrArg _ ((congrArg (Drawing.turn (-1)) (hf.add 0 X)).trans (hf.turn (-1) _))

/-- Inner operations commute with the slices of a tangle. -/
theorem around (X : Drawing m) (N : ℕ) (w : List HSlice) :
    around (f X) N w = f (around X N w) := by
  induction w generalizing N with
  | nil => rfl
  | cons g w ih =>
    rcases g with ⟨q, (_ | _) | x⟩
    · exact (congrArg (Drawing.add q) (ih _)).trans (hf.add _ _)
    · exact (congrArg (Drawing.join q) (ih _)).trans (hf.join _ _)
    · rw [Drawing.around, Drawing.around, hf.beside, hf.wrap_iterate, hf.below]

end IsInner

/-- Two lists of slices below the hole. -/
theorem below_append (u v : List HSlice) (X : Drawing n) :
    below (u ++ v) X = below v (below u X) := by
  induction u generalizing X with
  | nil => rfl
  | cons g u ih => rcases g with ⟨q, (_ | _) | x⟩ <;> exact ih _

/-- Two lists of slices that draw the same up to an inner operation do so in every context. -/
theorem around_context {f : Drawing n → Drawing n} (hf : IsInner f) {l l' v : List HSlice}
    (htop : ∀ N, Rows N (l ++ v) b → holes (l ++ v) = [a] →
      around X N (l ++ v) = f (around X N (l' ++ v)))
    (hbelow : ∀ N t (Y : Drawing n), Rows N (l ++ v) b → holes (l ++ v) = [] → Y.1 = t + N →
      below (l ++ v) Y = f (below (l' ++ v) Y)) (hX : X.1 = a + a) :
    ∀ (u : List HSlice) (N : ℕ), Rows N (u ++ (l ++ v)) b → holes (u ++ (l ++ v)) = [a] →
      around X N (u ++ (l ++ v)) = f (around X N (u ++ (l' ++ v))) := by
  have key : ∀ (u : List HSlice) (N t : ℕ) (Y : Drawing n), Rows N (u ++ (l ++ v)) b →
      holes (u ++ (l ++ v)) = [] → Y.1 = t + N →
      below (u ++ (l ++ v)) Y = f (below (u ++ (l' ++ v)) Y) := by
    intro u
    induction u with
    | nil => exact hbelow
    | cons g u ih =>
      intro N t Y h hw hY
      rw [List.cons_append, holes_cons, List.append_eq_nil_iff] at hw
      obtain ⟨h₁, h₂⟩ := h
      rcases g with ⟨q, (_ | _) | ⟨k, _ | x⟩⟩
      · have h₁' : q + 2 ≤ N := h₁
        have := size_join (i := Y.1 - 2 - q) (X := Y) (by omega)
        exact ih _ t _ h₂ hw.2 (show _ = t + (N - 2 + 0) by omega)
      · have h₁' : q + 0 ≤ N := h₁
        have := size_add (i := Y.1 - q) (X := Y) (by omega)
        exact ih _ t _ h₂ hw.2 (show _ = t + (N - 0 + 2) by omega)
      · exact absurd hw.1 (by simp [Slice.hole])
      · exact x.elim
  intro u
  induction u with
  | nil => exact htop
  | cons g u ih =>
    intro N h hw
    rw [List.cons_append, holes_cons] at hw
    obtain ⟨h₁, h₂⟩ := h
    rcases g with ⟨q, (_ | _) | ⟨k, _ | x⟩⟩
    · exact (congrArg (add q) (ih _ h₂ (by simpa [Slice.hole] using hw))).trans (hf.add _ _)
    · exact (congrArg (join q) (ih _ h₂ (by simpa [Slice.hole] using hw))).trans (hf.join _ _)
    · obtain ⟨rfl, hw'⟩ : k = a ∧ holes (u ++ (l ++ v)) = [] := by simpa [Slice.hole] using hw
      have h₁' : q + k ≤ N := h₁
      refine key u _ N _ h₂ hw' ?_
      show (wrap^[q] (beside k (N - q - k) X)).1 = N + (N - k + k)
      rw [size_wrap_iterate, size_beside _ (by omega)]
      omega
    · exact x.elim

/-- Two cups and caps away from each other exchange their heights, below the hole. -/
theorem below_exchange {Y : Drawing n} {e e' : Bool} {d : ℕ} (v : List HSlice) (hY : N ≤ Y.1)
    (h : Rows N ([(i, Sum.inl e), (i + (bif e then 2 else 0) + d, Sum.inl e')] ++ v) b) :
    below ([(i, Sum.inl e), (i + (bif e then 2 else 0) + d, Sum.inl e')] ++ v) Y =
      below ([(i + (bif e then 0 else 2) + d, Sum.inl e'), (i, Sum.inl e)] ++ v) Y := by
  obtain ⟨h₁, h₂, -⟩ := h
  rcases e with _ | _ <;> rcases e' with _ | _ <;>
    simp only [Slice.pos, Slice.top, Slice.bot, cond_true, cond_false] at h₁ h₂
  · have s₁ := size_join (i := Y.1 - 2 - i) (X := Y) (by omega)
    have s₂ := size_join (i := Y.1 - 2 - (i + 2 + d)) (X := Y) (by omega)
    obtain ⟨j, hj⟩ : ∃ j, Y.1 - 2 - i = j + 2 := ⟨Y.1 - 4 - i, by omega⟩
    show below v (join ((join (Y.1 - 2 - i) Y).1 - 2 - (i + 0 + d)) (join (Y.1 - 2 - i) Y)) =
      below v (join ((join (Y.1 - 2 - (i + 2 + d)) Y).1 - 2 - i) (join (Y.1 - 2 - (i + 2 + d)) Y))
    rw [show (join (Y.1 - 2 - i) Y).1 - 2 - (i + 0 + d) = Y.1 - 2 - (i + 2 + d) by omega,
      show (join (Y.1 - 2 - (i + 2 + d)) Y).1 - 2 - i = j by omega, hj,
      join_join (by omega) (by omega)]
  · have s₁ := size_join (i := Y.1 - 2 - i) (X := Y) (by omega)
    have s₂ := size_add (i := Y.1 - (i + 2 + d)) (X := Y) (by omega)
    obtain ⟨j, hj⟩ : ∃ j, Y.1 - 2 - i = j := ⟨_, rfl⟩
    show below v (add ((join (Y.1 - 2 - i) Y).1 - (i + 0 + d)) (join (Y.1 - 2 - i) Y)) =
      below v (join ((add (Y.1 - (i + 2 + d)) Y).1 - 2 - i) (add (Y.1 - (i + 2 + d)) Y))
    rw [show (join (Y.1 - 2 - i) Y).1 - (i + 0 + d) = Y.1 - (i + 2 + d) by omega,
      show (add (Y.1 - (i + 2 + d)) Y).1 - 2 - i = j + 2 by omega, hj,
      join_add_of_le (by omega) (by omega)]
  · have s₁ := size_add (i := Y.1 - i) (X := Y) (by omega)
    have s₂ := size_join (i := Y.1 - 2 - (i + 0 + d)) (X := Y) (by omega)
    obtain ⟨j, hj⟩ : ∃ j, Y.1 - i = j + 2 := ⟨Y.1 - 2 - i, by omega⟩
    show below v (join ((add (Y.1 - i) Y).1 - 2 - (i + 2 + d)) (add (Y.1 - i) Y)) =
      below v (add ((join (Y.1 - 2 - (i + 0 + d)) Y).1 - i) (join (Y.1 - 2 - (i + 0 + d)) Y))
    rw [show (add (Y.1 - i) Y).1 - 2 - (i + 2 + d) = Y.1 - 2 - (i + 0 + d) by omega,
      show (join (Y.1 - 2 - (i + 0 + d)) Y).1 - i = j by omega, hj,
      join_add_of_ge (by omega) (by omega)]
  · have s₁ := size_add (i := Y.1 - i) (X := Y) (by omega)
    have s₂ := size_add (i := Y.1 - (i + 0 + d)) (X := Y) (by omega)
    obtain ⟨j, hj⟩ : ∃ j, Y.1 - i = j := ⟨_, rfl⟩
    show below v (add ((add (Y.1 - i) Y).1 - (i + 2 + d)) (add (Y.1 - i) Y)) =
      below v (add ((add (Y.1 - (i + 0 + d)) Y).1 - i) (add (Y.1 - (i + 0 + d)) Y))
    rw [show (add (Y.1 - i) Y).1 - (i + 2 + d) = Y.1 - (i + 0 + d) by omega,
      show (add (Y.1 - (i + 0 + d)) Y).1 - i = j + 2 by omega, hj,
      add_add (by omega) (by omega)]

/-- Two cups and caps away from each other exchange their heights, above the hole. -/
theorem around_exchange {e e' : Bool} {d : ℕ} {v : List HSlice} (hX : X.1 = a + a)
    (hv : holes v = [a])
    (h : Rows N ([(i, Sum.inl e), (i + (bif e then 2 else 0) + d, Sum.inl e')] ++ v) b) :
    around X N ([(i, Sum.inl e), (i + (bif e then 2 else 0) + d, Sum.inl e')] ++ v) =
      around X N ([(i + (bif e then 0 else 2) + d, Sum.inl e'), (i, Sum.inl e)] ++ v) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have hs := size_around hv h₃ hX
  rcases e with _ | _ <;> rcases e' with _ | _ <;>
    simp only [Slice.pos, Slice.top, Slice.bot, cond_true, cond_false] at h₁ h₂ hs
  · have s : (around X (N - 2 - 2) v).1 = N - 2 - 2 + b := hs
    show add i (add (i + d) (around X (N - 2 - 2) v)) =
      add (i + 2 + d) (add i (around X (N - 2 - 2) v))
    rw [Nat.add_right_comm i 2 d, add_add (by omega) (by omega)]
  · have s : (around X (N - 2 + 2) v).1 = N - 2 + 2 + b := hs
    show add i (join (i + d) (around X (N - 2 + 2) v)) =
      join (i + 2 + d) (add i (around X (N + 2 - 2) v))
    rw [Nat.add_right_comm i 2 d, show N + 2 - 2 = N - 2 + 2 by omega,
      join_add_of_le (by omega) (by omega)]
  · have s : (around X (N + 2 - 2) v).1 = N + 2 - 2 + b := hs
    show join i (add (i + 2 + d) (around X (N + 2 - 2) v)) =
      add (i + d) (join i (around X (N - 2 + 2) v))
    rw [Nat.add_right_comm i 2 d, show N - 2 + 2 = N + 2 - 2 by omega,
      join_add_of_ge (by omega) (by omega)]
  · have s : (around X (N + 2 + 2) v).1 = N + 2 + 2 + b := hs
    show join i (join (i + 2 + d) (around X (N + 2 + 2) v)) =
      join (i + d) (join i (around X (N + 2 + 2) v))
    rw [Nat.add_right_comm i 2 d, join_join (by omega) (by omega)]

/-! ### Slices beside the hole -/

/-- A new curve can be drawn before or after the curves across the cut. -/
theorem wrap_iterate_add (p : ℕ) (h : i ≤ X.1) :
    wrap^[p] (add i X) = add (i + p) (wrap^[p] X) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih, wrap_add (by rw [size_wrap_iterate]; omega),
      Function.iterate_succ_apply', Nat.add_assoc]

/-- Points can be joined before or after the curves across the cut are drawn. -/
theorem wrap_iterate_join (p : ℕ) (h : i + 2 ≤ X.1) :
    wrap^[p] (join i X) = join (i + p) (wrap^[p] X) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih, wrap_join (by rw [size_wrap_iterate]; omega),
      Function.iterate_succ_apply', Nat.add_assoc]

/-- A cap on the left of the hole can lie above or below it. -/
theorem join_wrap_iterate (i : ℕ) (X : Drawing n) :
    join i (wrap^[i + 2] X) = add (X.1 + i) (wrap^[i] X) := by
  rw [Function.iterate_add_apply]
  have := wrap_iterate_join (i := 0) i (X := wrap^[2] X) (by rw [size_wrap_iterate]; omega)
  rw [Nat.zero_add] at this
  rw [← this, ← wrap_iterate_add i le_rfl]
  exact congrArg _ (join_zero_wrap_wrap X)

/-- A cup on the left of the hole can lie above or below it. -/
theorem add_wrap_iterate (i : ℕ) (X : Drawing n) :
    add i (wrap^[i] X) = join (X.1 + 2 + i) (wrap^[i + 2] X) := by
  rw [Function.iterate_add_apply]
  have := wrap_iterate_add (i := 0) i (X := X) (Nat.zero_le _)
  rw [Nat.zero_add] at this
  rw [← this, ← wrap_iterate_join i (by rw [size_wrap_iterate])]
  exact congrArg _ (join_last_wrap_wrap X).symm

/-- A cap on the right of the hole can lie above or below it. -/
theorem join_beside {r d : ℕ} (hX : X.1 = a + a) (hd : d ≤ r) :
    join (a + d) (beside a (r + 2) X) = add (a + r + (a + r) - (a + d)) (beside a r X) := by
  induction r with
  | zero =>
    obtain rfl : d = 0 := by omega
    show join a (add (a + 1) (add a X)) = _
    rw [join_add_succ (by rw [size_add (by omega)]; omega)]
    congr 1
    omega
  | succ r ih =>
    have hs := size_beside (k := a) (r + 1) (show a ≤ X.1 by omega)
    have hs' := size_beside (k := a) (r + 2) (show a ≤ X.1 by omega)
    have hs'' := size_beside (k := a) r (show a ≤ X.1 by omega)
    show join (a + d) (add (a + (r + 2)) (beside a (r + 2) X)) = _
    rcases Nat.lt_or_ge r d with h | h
    · obtain rfl : d = r + 1 := by omega
      rw [show a + (r + 2) = a + (r + 1) + 1 from rfl, join_add_succ (by omega)]
      show add (a + (r + 1)) (beside a (r + 1) X) = _
      congr 1
      omega
    · rw [show a + (r + 2) = a + r + 2 from rfl, join_add_of_ge (by omega) (by omega), ih h,
        ← add_add (by omega) (by omega)]
      show _ = add _ (add (a + r) (beside a r X))
      congr 1
      omega

/-- A cup on the right of the hole can lie above or below it. -/
theorem add_beside {r d : ℕ} (hX : X.1 = a + a) (hd : d ≤ r) :
    add (a + d) (beside a r X) =
      join (a + (r + 2) + (a + (r + 2)) - 2 - (a + d)) (beside a (r + 2) X) := by
  induction r with
  | zero =>
    obtain rfl : d = 0 := by omega
    show add a X = join _ (add (a + 1) (add a X))
    rw [show a + (0 + 2) + (a + (0 + 2)) - 2 - (a + 0) = a + 1 + 1 by omega,
      join_succ_add (by rw [size_add (by omega)]; omega)]
  | succ r ih =>
    have hs := size_beside (k := a) (r + 1) (show a ≤ X.1 by omega)
    have hs' := size_beside (k := a) (r + 2) (show a ≤ X.1 by omega)
    have hs'' := size_beside (k := a) r (show a ≤ X.1 by omega)
    show _ = join _ (add (a + (r + 2)) (beside a (r + 2) X))
    rcases Nat.lt_or_ge r d with h | h
    · obtain rfl : d = r + 1 := by omega
      rw [show a + (r + 1 + 2) + (a + (r + 1 + 2)) - 2 - (a + (r + 1)) = a + (r + 2) + 1 by omega,
        join_succ_add (by omega)]
      rfl
    · show add (a + d) (add (a + r) (beside a r X)) = _
      rw [show a + (r + 1 + 2) + (a + (r + 1 + 2)) - 2 - (a + d) =
          a + (r + 2) + (a + (r + 2)) - 2 - (a + d) + 2 by omega,
        join_add_of_le (by omega) (by omega), ← ih h, ← add_add (by omega) (by omega)]
      congr 1

/-- A cup or cap on the left of the hole moves past it. -/
theorem around_hole_left {e : Bool} {d : ℕ} {v : List HSlice} (hX : X.1 = a + a)
    (hv : holes v = [])
    (h : Rows N ([(i, Sum.inl e), (i + (bif e then 2 else 0) + d, Sum.inr ⟨a, none⟩)] ++ v) b) :
    around X N ([(i, Sum.inl e), (i + (bif e then 2 else 0) + d, Sum.inr ⟨a, none⟩)] ++ v) =
      around X N ([(i + (bif e then 0 else 2) + d, Sum.inr ⟨a, none⟩), (i, Sum.inl e)] ++ v) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rcases e with _ | _ <;>
    simp only [Slice.pos, Slice.top, Slice.bot, cond_true, cond_false] at h₁ h₂
  · obtain ⟨r, hr⟩ : ∃ r, N - 2 - (i + d) - a = r := ⟨_, rfl⟩
    have hs := size_beside (k := a) r (show a ≤ X.1 by omega)
    have hs' := size_wrap_iterate d (beside a r X)
    show add i (below v (wrap^[i + d] (beside a (N - 2 - (i + d) - a) X))) =
      below v (join ((wrap^[i + 2 + d] (beside a (N - (i + 2 + d) - a) X)).1 - 2 - i)
        (wrap^[i + 2 + d] (beside a (N - (i + 2 + d) - a) X)))
    rw [show N - (i + 2 + d) - a = r by omega, hr, Function.iterate_add_apply wrap (i + 2) d,
      Function.iterate_add_apply wrap i d, size_wrap_iterate,
      add_below (t := N - 2) hv h₃ (by
        rw [size_wrap_iterate]
        simp only [Slice.top, Slice.bot]
        omega) (by omega), add_wrap_iterate]
    congr 2
    omega
  · obtain ⟨r, hr⟩ : ∃ r, N - (i + d) - a = r := ⟨_, rfl⟩
    have hs := size_beside (k := a) r (show a ≤ X.1 by omega)
    have hs' := size_wrap_iterate d (beside a r X)
    show join i (below v (wrap^[i + 2 + d] (beside a (N + 2 - (i + 2 + d) - a) X))) =
      below v (add ((wrap^[i + d] (beside a (N - (i + d) - a) X)).1 - i)
        (wrap^[i + d] (beside a (N - (i + d) - a) X)))
    rw [show N + 2 - (i + 2 + d) - a = r by omega, hr, Function.iterate_add_apply wrap (i + 2) d,
      Function.iterate_add_apply wrap i d, size_wrap_iterate,
      join_below (t := N + 2) hv h₃ (by
        rw [size_wrap_iterate]
        simp only [Slice.top, Slice.bot]
        omega) (by omega), join_wrap_iterate]
    congr 2
    omega

/-- A cup or cap on the right of the hole moves past it. -/
theorem around_hole_right {e : Bool} {d : ℕ} {v : List HSlice} (hX : X.1 = a + a)
    (hv : holes v = [])
    (h : Rows N ([(i, Sum.inr ⟨a, none⟩), (i + a + d, Sum.inl e)] ++ v) b) :
    around X N ([(i, Sum.inr ⟨a, none⟩), (i + a + d, Sum.inl e)] ++ v) =
      around X N ([(i + a + d, Sum.inl e), (i, Sum.inr ⟨a, none⟩)] ++ v) := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  rcases e with _ | _ <;> simp only [Slice.pos, Slice.top, Slice.bot] at h₁ h₂
  · obtain ⟨r, hr⟩ : ∃ r, N - 2 - i - a = r := ⟨_, rfl⟩
    have hs := size_beside (k := a) r (show a ≤ X.1 by omega)
    have hs' := size_beside (k := a) (r + 2) (show a ≤ X.1 by omega)
    show below v (join ((wrap^[i] (beside a (N - i - a) X)).1 - 2 - (i + a + d))
        (wrap^[i] (beside a (N - i - a) X))) =
      add (i + a + d) (below v (wrap^[i] (beside a (N - 2 - i - a) X)))
    have h₃' : Rows (N - a + a - 2 + 0) v b := h₃
    rw [show N - i - a = r + 2 by omega, hr, size_wrap_iterate,
      add_below (t := N - 2) hv h₃' (by rw [size_wrap_iterate]; omega) (by omega),
      show i + a + d = a + d + i by omega, ← wrap_iterate_add i (by omega),
      add_beside hX (by omega), wrap_iterate_join i (by omega)]
    congr 2
    omega
  · obtain ⟨r, hr⟩ : ∃ r, N - i - a = r := ⟨_, rfl⟩
    have hs := size_beside (k := a) r (show a ≤ X.1 by omega)
    have hs' := size_beside (k := a) (r + 2) (show a ≤ X.1 by omega)
    show below v (add ((wrap^[i] (beside a (N - i - a) X)).1 - (i + a + d))
        (wrap^[i] (beside a (N - i - a) X))) =
      join (i + a + d) (below v (wrap^[i] (beside a (N + 2 - i - a) X)))
    have h₃' : Rows (N - a + a - 0 + 2) v b := h₃
    rw [show N + 2 - i - a = r + 2 by omega, hr, size_wrap_iterate,
      join_below (t := N + 2) hv h₃' (by rw [size_wrap_iterate]; omega) (by omega),
      show i + a + d = a + d + i by omega, ← wrap_iterate_join i (by omega),
      join_beside hX (by omega), wrap_iterate_add i (by omega)]
    congr 2
    omega

/-- A zigzag can be removed. -/
theorem around_snake {l : List HSlice} (hl : Snake l) (u v : List HSlice) (hX : X.1 = a + a)
    (h : Rows N (u ++ (l ++ v)) b) (hw : holes (u ++ (l ++ v)) = [a]) :
    around X N (u ++ (l ++ v)) = around X N (u ++ v) := by
  refine around_context (l' := []) isInner_id (fun N h hw => ?_) (fun N t Y h hw hY => ?_) hX u N
    h hw
  · obtain ⟨i, rfl | rfl⟩ := hl
    all_goals
      obtain ⟨h₁, h₂, h₃⟩ := h
      have hs : (around X (N + 2 - 2) v).1 = N + 2 - 2 + b :=
        size_around (by simpa [holes, Slice.hole, Slice.cap, Slice.cup] using hw) h₃ hX
      simp only [Slice.pos, Slice.top, Slice.bot, Slice.cap, Slice.cup] at h₁ h₂
    · show join i (add (i + 1) (around X (N + 2 - 2) v)) = around X N v
      rw [join_add_succ (by omega), Nat.add_sub_cancel]
    · show join (i + 1) (add i (around X (N + 2 - 2) v)) = around X N v
      rw [join_succ_add (by omega), Nat.add_sub_cancel]
  · obtain ⟨i, rfl | rfl⟩ := hl
    all_goals
      obtain ⟨h₁, h₂, h₃⟩ := h
      simp only [Slice.pos, Slice.top, Slice.bot, Slice.cap, Slice.cup] at h₁ h₂
      refine congrArg (below v) (?_ : _ = Y)
    · have hs := size_add (i := Y.1 - i) (X := Y) (by omega)
      show join ((add (Y.1 - i) Y).1 - 2 - (i + 1)) (add (Y.1 - i) Y) = Y
      obtain ⟨j, hj⟩ : ∃ j, Y.1 - i = j + 1 := ⟨Y.1 - i - 1, by omega⟩
      rw [show (add (Y.1 - i) Y).1 - 2 - (i + 1) = j by omega, hj, join_add_succ (by omega)]
    · have hs := size_add (i := Y.1 - (i + 1)) (X := Y) (by omega)
      show join ((add (Y.1 - (i + 1)) Y).1 - 2 - i) (add (Y.1 - (i + 1)) Y) = Y
      obtain ⟨j, hj⟩ : ∃ j, Y.1 - (i + 1) = j := ⟨_, rfl⟩
      rw [show (add (Y.1 - (i + 1)) Y).1 - 2 - i = j + 1 by omega, hj, join_succ_add (by omega)]

/-- Removing a contractible circle lowers the number of circles by one. -/
theorem around_circle (i : ℕ) (u v : List HSlice) (hX : X.1 = a + a)
    (h : Rows N (u ++ ([Slice.cap i, Slice.cup i] ++ v)) b)
    (hw : holes (u ++ ([Slice.cap i, Slice.cup i] ++ v)) = [a]) :
    around X N (u ++ ([Slice.cap i, Slice.cup i] ++ v)) = circle (around X N (u ++ v)) := by
  refine around_context (l' := []) isInner_circle (fun N h hw => ?_) (fun N t Y h hw hY => ?_) hX u
    N h hw
  · obtain ⟨h₁, h₂, h₃⟩ := h
    have hs : (around X (N + 2 - 2) v).1 = N + 2 - 2 + b :=
      size_around (by simpa [holes, Slice.hole, Slice.cap, Slice.cup] using hw) h₃ hX
    simp only [Slice.pos, Slice.top, Slice.bot, Slice.cap, Slice.cup] at h₁ h₂
    show join i (add i (around X (N + 2 - 2) v)) = circle (around X N v)
    rw [join_add_self (by omega), Nat.add_sub_cancel]
  · obtain ⟨h₁, h₂, h₃⟩ := h
    simp only [Slice.pos, Slice.top, Slice.bot, Slice.cap, Slice.cup] at h₁ h₂
    have hs := size_add (i := Y.1 - i) (X := Y) (by omega)
    show below v (join ((add (Y.1 - i) Y).1 - 2 - i) (add (Y.1 - i) Y)) = circle (below v Y)
    rw [show (add (Y.1 - i) Y).1 - 2 - i = Y.1 - i by omega, join_add_self (by omega),
      isInner_circle.below]

/-- **Isotopic lists of slices draw the same diagram.** -/
theorem around_step {w w' : List HSlice} (hX : X.1 = a + a) (h : Rows N w b)
    (hw : holes w = [a]) (hs : Step (fun x => x.2.isSome) w w') : around X N w = around X N w' := by
  obtain ⟨u, v, l, l', rfl, rfl, hl⟩ := hs
  rw [List.append_assoc] at h hw ⊢
  rw [List.append_assoc]
  rcases hl with ⟨hl, rfl⟩ | ⟨g, τ, d, rfl, rfl⟩ | ⟨i, k, x, hx, -⟩
  · exact around_snake hl u v hX h hw
  · refine around_context isInner_id (fun N h hw => ?_) (fun N t Y h hw hY => ?_) hX u N h hw
    · rcases g with ⟨i, e | ⟨k, _ | x⟩⟩ <;> rcases τ with e' | ⟨k', _ | x'⟩
      all_goals first | exact x.elim | exact x'.elim | skip
      · have hv : holes v = [a] := by simpa [holes, Slice.hole] using hw
        rcases e with _ | _
        · exact around_exchange (e := false) hX hv h
        · exact around_exchange (e := true) hX hv h
      · obtain ⟨rfl, hv⟩ : k' = a ∧ holes v = [] := by simpa [holes, Slice.hole] using hw
        rcases e with _ | _
        · exact around_hole_left (e := false) hX hv h
        · exact around_hole_left (e := true) hX hv h
      · obtain ⟨rfl, hv⟩ : k = a ∧ holes v = [] := by simpa [holes, Slice.hole] using hw
        exact around_hole_right hX hv h
      · exact absurd hw (by simp [holes, Slice.hole])
    · rcases g with ⟨i, e | ⟨k, _ | x⟩⟩ <;> rcases τ with e' | ⟨k', _ | x'⟩
      all_goals first | exact x.elim | exact x'.elim | skip
      · rcases e with _ | _
        · exact below_exchange (e := false) v (by omega) h
        · exact below_exchange (e := true) v (by omega) h
      all_goals exact absurd hw (by simp [holes, Slice.hole])
  · rcases x with _ | x
    · exact absurd hx (by simp)
    · exact x.elim

end FurtherNotions.AnnularLink.Drawing
