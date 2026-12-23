/-
Turning an annular Temperley–Lieb tangle inside out reflects its diagram.
-/
import Canon.Lemmas.FurtherNotions.AnnularLink.Tangle

/-!
# The diagram of the adjoint tangle

An annular tangle turned inside out has the reflected diagram. A tangle drawn around `X` and another
diagram `Z` are compared by reflecting the first and gluing it around the second: what was drawn
last around `X` comes first around `Z`.

## Main results

* `FurtherNotions.AnnularLink.under_put`: the adjoint tangle draws the reflection.
* `FurtherNotions.AnnularLink.diagram_adjoint`: the diagram of the adjoint is the reflected diagram.
-/

namespace FurtherNotions.AnnularLink

open AnnularTL PlanarAlgebraB

variable {n p m : ℕ}

namespace Drawing

/-- The reflection of `X` glued around `Z`. -/
def under (X : Drawing n) (Z : Drawing p) : Drawing p :=
  if h : Z.1 = X.1 then after (h ▸ Z.2) ⟨n, X.2.1.adjoint, X.2.2⟩ else Z

/-- The reflection on a diagram with a known number of outer points. -/
theorem under_mk (X : Diagram n m × ℕ) (Z : Diagram p m × ℕ) :
    under ⟨m, X⟩ ⟨m, Z⟩ = after Z ⟨n, X.1.adjoint, X.2⟩ :=
  dif_pos rfl

/-- A diagram glued outside is reflected to the inside of the other one. -/
theorem under_glue {s : ℕ} (E : Diagram m s) (X : Diagram n m × ℕ) (Z : Diagram p s × ℕ) :
    under ⟨s, glue E X⟩ ⟨s, Z⟩ = under ⟨m, X⟩ ⟨m, glue E.adjoint Z⟩ := by
  rw [under_mk, under_mk]
  have h := congrArg Prod.snd (glue_glue X.1.adjoint E.adjoint Z)
  refine congrArg (Sigma.mk _) (Prod.ext ?_ ?_)
  · show (E.comp X.1).adjoint.comp Z.1 = X.1.adjoint.comp (E.adjoint.comp Z.1)
    rw [Diagram.adjoint_comp, Diagram.comp_assoc]
  · rw [Diagram.circles_adjoint] at h
    simp only [glue, Diagram.adjoint_comp] at h ⊢
    omega

variable {X : Drawing n} {Z : Drawing p} {i : ℕ}

/-- A new curve is reflected to joined points. -/
theorem under_add (hi : i ≤ X.1) (hZ : Z.1 = X.1 + 2) :
    under (add i X) Z = under X (join i Z) := by
  obtain ⟨m, X⟩ := X
  obtain ⟨_, Z⟩ := Z
  obtain rfl := hZ
  have hi' : i ≤ m := hi
  rw [add_mk hi', under_glue]
  exact congrArg _ (join_mk hi' Z).symm

/-- Joined points are reflected to a new curve. -/
theorem under_join (hi : i + 2 ≤ X.1) (hZ : Z.1 + 2 = X.1) :
    under (join i X) Z = under X (add i Z) := by
  obtain ⟨_, X⟩ := X
  obtain ⟨m, Z⟩ := Z
  obtain rfl := hZ
  have hi' : i ≤ m := by simpa using hi
  rw [add_mk hi']
  refine (congrArg (under · _) (join_mk hi' X)).trans ?_
  rw [under_glue, Diagram.adjoint_adjoint]

/-- A turned circle is reflected to one turned back. -/
theorem under_turn (c : ℤ) (hZ : Z.1 = X.1) : under (turn c X) Z = under X (turn (-c) Z) := by
  obtain ⟨_, X⟩ := X
  obtain ⟨m, Z⟩ := Z
  obtain rfl := hZ
  refine (under_glue _ _ _).trans ?_
  rw [adjoint_rotation]
  rfl

/-- The last outer point of each period joined to the first one of the next, across the cut. -/
def unwrap (X : Drawing n) : Drawing n :=
  join 0 (turn 1 X)

/-- The curve across the cut is reflected to points joined across the cut. -/
theorem under_wrap (hZ : Z.1 = X.1 + 2) : under (wrap X) Z = under X (unwrap Z) := by
  have hs := size_add (Nat.zero_le X.1)
  rw [wrap, under_turn (-1) (hZ.trans hs.symm), neg_neg]
  exact under_add (Z := turn 1 Z) (Nat.zero_le _) hZ

/-- Joining across the cut removes two outer points. -/
theorem size_unwrap {X : Drawing n} (h : 2 ≤ X.1) : (unwrap X).1 + 2 = X.1 :=
  size_join (i := 0) (X := turn 1 X) (show 0 + 2 ≤ X.1 by omega)

/-- A new curve can be drawn before or after points are joined across the cut. -/
theorem unwrap_add (hi : i + 2 ≤ X.1) : unwrap (add (i + 1) X) = add i (unwrap X) := by
  rw [unwrap, turn_add (by omega)]
  exact join_add_of_ge (X := turn 1 X) (Nat.zero_le i) hi

/-! ### Lists of cups and caps -/

/-- Cups and caps drawn around the upper edge. -/
def above : List (ℕ × Bool) → Drawing n → Drawing n
  | [], X => X
  | (i, false) :: w, X => add i (above w X)
  | (i, true) :: w, X => join i (above w X)

/-- Two lists of cups and caps at the upper edge. -/
theorem above_append (w w' : List (ℕ × Bool)) (X : Drawing n) :
    above (w ++ w') X = above w (above w' X) := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    rcases g with ⟨i, _ | _⟩
    · exact congrArg (add i) ih
    · exact congrArg (join i) ih

variable {N M b t u : ℕ} {w : List (ℕ × Bool)}

/-- The number of outer points after cups and caps at the upper edge. -/
theorem size_above (hw : PlainValid N w M) (hX : X.1 = M + u) : (above w X).1 = N + u := by
  induction w generalizing N with
  | nil => exact hX.trans (congrArg (· + u) (Eq.symm hw))
  | cons g w ih =>
    rcases g with ⟨i, _ | _⟩
    · have h₁ : i + 2 ≤ N := hw.1
      have ih' : (above w X).1 = N - 2 + u := ih hw.2
      rw [above, size_add (by omega)]
      omega
    · have h₁ : i ≤ N := hw.1
      have ih' : (above w X).1 = N + 2 + u := ih hw.2
      have := size_join (i := i) (X := above w X) (by omega)
      rw [above]
      omega

/-- The lists at the two edges can be drawn in either order. -/
theorem above_below (hw : PlainValid N w M) {q : List HSlice} (hq : holes q = [])
    (hq' : Rows u q b) (hX : X.1 = M + u) : above w (below q X) = below q (above w X) := by
  induction w generalizing N with
  | nil => rfl
  | cons g w ih =>
    rcases g with ⟨i, _ | _⟩
    · have h₁ : i + 2 ≤ N := hw.1
      have hs : (above w X).1 = N - 2 + u := size_above hw.2 hX
      exact (congrArg (add i) (ih hw.2)).trans (add_below hq hq' hs (by omega))
    · have h₁ : i ≤ N := hw.1
      have hs : (above w X).1 = N + 2 + u := size_above hw.2 hX
      exact (congrArg (join i) (ih hw.2)).trans (join_below hq hq' hs (by omega))

/-- A curve across the cut moves the cups and caps at the upper edge by one string. -/
theorem wrap_above (hw : PlainValid N w M) (hX : X.1 = M + u) :
    wrap (above w X) = above (plainShift 1 w) (wrap X) := by
  induction w generalizing N with
  | nil => rfl
  | cons g w ih =>
    rcases g with ⟨i, _ | _⟩
    · have h₁ : i + 2 ≤ N := hw.1
      have hs : (above w X).1 = N - 2 + u := size_above hw.2 hX
      show wrap (add i (above w X)) = add (1 + i) (above (plainShift 1 w) (wrap X))
      rw [wrap_add (by omega), ih hw.2, Nat.add_comm]
    · have h₁ : i ≤ N := hw.1
      have hs : (above w X).1 = N + 2 + u := size_above hw.2 hX
      show wrap (join i (above w X)) = join (1 + i) (above (plainShift 1 w) (wrap X))
      rw [wrap_join (by omega), ih hw.2, Nat.add_comm]

/-- A curve on the right leaves the cups and caps at the upper edge unchanged. -/
theorem add_above (hw : PlainValid N w M) (hX : X.1 = M + u) :
    add N (above w X) = above w (add M X) := by
  induction w generalizing N with
  | nil => rw [show N = M from hw]; rfl
  | cons g w ih =>
    rcases g with ⟨i, _ | _⟩
    · have h₁ : i + 2 ≤ N := hw.1
      have hs : (above w X).1 = N - 2 + u := size_above hw.2 hX
      have ih' : add (N - 2) (above w X) = above w (add M X) := ih hw.2
      obtain ⟨K, rfl⟩ : ∃ K, N = K + 2 := ⟨N - 2, by omega⟩
      rw [Nat.add_sub_cancel] at ih' hs
      rw [above, above, add_add (by omega) (by omega), ih']
    · have h₁ : i ≤ N := hw.1
      have hs : (above w X).1 = N + 2 + u := size_above hw.2 hX
      have ih' : add (N + 2) (above w X) = above w (add M X) := ih hw.2
      rw [above, above, ← join_add_of_ge h₁ (by omega), ih']

/-- Cups and caps at the upper edge are reflected to the reversed list. -/
theorem under_above (hw : PlainValid N w M) (hX : X.1 = M + u) (hZ : Z.1 = N + u) :
    under (above w X) Z = under X (above (plainStar w) Z) := by
  induction w generalizing N Z with
  | nil => rfl
  | cons g w ih =>
    have e : plainStar (g :: w) = plainStar w ++ [(g.1, !g.2)] := by simp [plainStar]
    rw [e, above_append]
    rcases g with ⟨i, _ | _⟩
    · have h₁ : i + 2 ≤ N := hw.1
      have hs : (above w X).1 = N - 2 + u := size_above hw.2 hX
      have hs' := size_join (i := i) (X := Z) (by omega)
      show under (add i (above w X)) Z = _
      rw [under_add (by omega) (by omega)]
      exact ih hw.2 (show _ = N - 2 + u by omega)
    · have h₁ : i ≤ N := hw.1
      have hs : (above w X).1 = N + 2 + u := size_above hw.2 hX
      have hs' := size_add (i := i) (X := Z) (by omega)
      show under (join i (above w X)) Z = _
      rw [under_join (by omega) (by omega)]
      exact ih hw.2 (show _ = N + 2 + u by omega)

/-- Cups and caps at the lower edge are reflected to the reversed list. -/
theorem under_below (hw : PlainValid N w b) (hX : X.1 = t + N) (hZ : Z.1 = t + b) :
    under (below (plainWord w) X) Z = under X (below (plainWord (plainStar w)) Z) := by
  induction w generalizing N X with
  | nil => rfl
  | cons g w ih =>
    have e : plainStar (g :: w) = plainStar w ++ [(g.1, !g.2)] := by simp [plainStar]
    rw [e, plainWord_append, below_append]
    rcases g with ⟨i, _ | _⟩
    · have h₁ : i + 2 ≤ N := hw.1
      have h₂ : PlainValid (N - 2) w b := hw.2
      have hV : (below (plainWord (plainStar w)) Z).1 = t + (N - 2) :=
        size_below (holes_plainWord _) (rows_plainWord h₂.star) hZ
      have hs := size_join (i := X.1 - 2 - i) (X := X) (by omega)
      show under (below (plainWord w) (join (X.1 - 2 - i) X)) Z =
        under X (add ((below (plainWord (plainStar w)) Z).1 - i) _)
      rw [ih h₂ (by omega), under_join (by omega) (by omega), hV]
      congr 2
      omega
    · have h₁ : i ≤ N := hw.1
      have h₂ : PlainValid (N + 2) w b := hw.2
      have hV : (below (plainWord (plainStar w)) Z).1 = t + (N + 2) :=
        size_below (holes_plainWord _) (rows_plainWord h₂.star) hZ
      have hs := size_add (i := X.1 - i) (X := X) (by omega)
      show under (below (plainWord w) (add (X.1 - i) X)) Z =
        under X (join ((below (plainWord (plainStar w)) Z).1 - 2 - i) _)
      rw [ih h₂ (by omega), under_add (by omega) (by omega), hV]
      congr 2
      omega

/-! ### Strings beside the hole -/

variable {j L R : ℕ}

/-- The curves beside the hole, the innermost first. -/
theorem beside_succ' (j r : ℕ) (X : Drawing n) :
    beside j (r + 1) X = beside (j + 1) r (add j X) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [beside, ih, beside, Nat.add_right_comm, Nat.add_assoc j r 1]

/-- Points before the curves beside the hole can be joined first. -/
theorem join_beside_of_le (hij : i ≤ j) (hj : j + 2 ≤ X.1) (r : ℕ) :
    join i (beside (j + 2) r X) = beside j r (join i X) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hs := size_beside r hj
    rw [beside, beside, ← ih, Nat.add_right_comm, join_add_of_ge (by omega) (by omega)]

/-- Points after the curves beside the hole can be joined first. -/
theorem join_beside_of_ge (hj : j + 2 ≤ X.1) (r : ℕ) :
    join (j + 2 * r) (beside j r X) = beside j r (join j X) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hs := size_beside r (show j ≤ X.1 by omega)
    rw [beside, beside, ← ih, show j + 2 * (r + 1) = j + 2 * r + 2 by omega,
      join_add_of_le (by omega) (by omega)]

/-- The slices at the lower edge can be drawn before the curves beside the hole. -/
theorem below_beside {q : List HSlice} (hq : holes q = []) (hq' : Rows N q b) (hX : X.1 = t + N)
    (r : ℕ) : below q (beside t r X) = beside t r (below q X) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hs := size_beside r (show t ≤ X.1 by omega)
    rw [beside, beside, ← ih, add_below (t := t + 2 * r) hq hq' (by omega) (by omega)]

/-- Cups and caps at the upper edge can be drawn before the curves beside the hole. -/
theorem above_beside (hw : PlainValid N w M) (hX : X.1 = M + u) (r : ℕ) :
    above w (beside M r X) = beside N r (above w X) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hs := size_beside r (show M ≤ X.1 by omega)
    have hw' : PlainValid (N + r) w (M + r) := by
      have := hw.shift 0 r
      rw [Nat.zero_add, Nat.zero_add] at this
      simpa [plainShift] using this
    rw [beside, beside, ← ih, add_above hw' (u := u + r) (by omega)]

/-- Cups and caps moved twice. -/
theorem plainShift_plainShift (i j : ℕ) (w : List (ℕ × Bool)) :
    plainShift j (plainShift i w) = plainShift (i + j) w := by
  refine List.map_map.trans (List.map_congr_left fun g _ => Prod.ext ?_ rfl)
  show j + (i + g.1) = i + j + g.1
  omega

/-- Curves across the cut move the cups and caps at the upper edge. -/
theorem wrap_iterate_above (hw : PlainValid N w M) (hX : X.1 = M + u) (L : ℕ) :
    wrap^[L] (above w X) = above (plainShift L w) (wrap^[L] X) := by
  induction L with
  | zero => simp [plainShift]
  | succ L ih =>
    have hs := size_wrap_iterate L X
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      wrap_above (u := u + L) (hw.shift L 0) (by omega), plainShift_plainShift]

/-- Curves across the cut move the slices at the lower edge. -/
theorem wrap_iterate_below {q : List HSlice} (hq : holes q = []) (hq' : Rows N q b)
    (hX : N ≤ X.1) (L : ℕ) :
    wrap^[L] (below q X) = below (q.map (Slice.shift L)) (wrap^[L] X) := by
  induction L with
  | zero => rw [map_shift_zero]; rfl
  | succ L ih =>
    have hs := size_wrap_iterate L X
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      wrap_below ((holes_map_shift q L).trans hq) (rows_shift hq' L 0) (by omega),
      map_shift_shift]

/-- The curves beside the hole can be drawn after points are joined across the cut. -/
theorem unwrap_beside (hj : j + 2 ≤ X.1) (r : ℕ) :
    unwrap (beside (j + 1) r X) = beside j r (unwrap X) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have hs := size_beside r (show j + 1 ≤ X.1 by omega)
    rw [beside, beside, ← ih, Nat.add_right_comm, unwrap_add (by omega)]

/-- The curves beside the hole can be drawn after all points are joined across the cut. -/
theorem unwrap_iterate_beside (L : ℕ) (hj : L + j + L ≤ X.1) (r : ℕ) :
    unwrap^[L] (beside (L + j) r X) = beside j r (unwrap^[L] X) := by
  induction L generalizing X with
  | zero => rw [Nat.zero_add]; rfl
  | succ L ih =>
    have hs := size_unwrap (X := X) (by omega)
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih (by omega),
      ← unwrap_beside (by omega), Nat.add_right_comm]

/-- The strings on the left of the hole of the adjoint tangle. -/
theorem above_caps_left (L c : ℕ) (hX : X.1 = L + c + (L + c)) :
    above (plainCaps 0 L) (below (plainWord (plainCups 0 L)) (wrap^[L] X)) = unwrap^[L] X := by
  induction L generalizing c with
  | zero => rfl
  | succ L ih =>
    have ih' := ih (c + 1) (by omega)
    have e₁ : plainCaps 0 (L + 1) = (0, true) :: plainShift 1 (plainCaps 0 L) := by
      simp [plainCaps, plainShift, List.range_succ_eq_map, Nat.add_comm]
    have e₂ : plainCups 0 (L + 1) = plainShift 1 (plainCups 0 L) ++ [(0, false)] := by
      simp [plainCups, plainShift, List.range_succ_eq_map, Nat.add_comm]
    have hs := size_wrap_iterate L X
    have h₁ := PlainValid.caps (Nat.zero_le (c + 1)) L
    have h₂ := PlainValid.cups (Nat.zero_le (c + 1)) L
    have hs₁ : (below (plainWord (plainCups 0 L)) (wrap^[L] X)).1 = c + 1 + (L + L) + (c + 1) :=
      size_below (holes_plainWord _) (rows_plainWord h₂) (by omega)
    have hs₂ := size_above h₁ hs₁
    rw [e₁, e₂, plainWord_append, below_append, Function.iterate_succ_apply',
      plainWord_plainShift, ← wrap_below (holes_plainWord _) (rows_plainWord h₂) (by omega)]
    have h₃ : Rows (c + 2) (plainWord [(0, false)]) c :=
      ⟨by simp [plainSlice, Slice.pos, Slice.top], rfl⟩
    show join 0 _ = _
    rw [above_below (h₁.shift 1 0) (holes_plainWord _) h₃ (by rw [size_wrap]; omega),
      ← wrap_above h₁ hs₁, ih']
    rw [ih'] at hs₂
    have e₃ : ∀ Y : Drawing n, below (plainWord [(0, false)]) Y = join (Y.1 - 2) Y := fun _ => rfl
    rw [e₃, size_wrap, Nat.add_sub_cancel, join_last_wrap (by omega)]
    exact (Function.iterate_succ_apply' unwrap L X).symm

/-- Strings joined beside the outer point numbered `k`, each inside the one before. -/
def unbeside (k : ℕ) : ℕ → Drawing n → Drawing n
  | 0, X => X
  | r + 1, X => unbeside k r (join (k + r) X)

/-- The curves beside the hole are reflected to joined points. -/
theorem under_beside {k : ℕ} (r : ℕ) (hX : k ≤ X.1) (hZ : Z.1 = X.1 + 2 * r) :
    under (beside k r X) Z = under X (unbeside k r Z) := by
  induction r generalizing Z with
  | zero => rfl
  | succ r ih =>
    have hs := size_beside r hX
    have hs' := size_join (i := k + r) (X := Z) (by omega)
    rw [beside, under_add (by omega) (by omega), ih (by omega), unbeside]

/-- The curves across the cut are reflected to points joined across the cut. -/
theorem under_wrap_iterate (L : ℕ) (hZ : Z.1 = X.1 + 2 * L) :
    under (wrap^[L] X) Z = under X (unwrap^[L] Z) := by
  induction L generalizing Z with
  | zero => rfl
  | succ L ih =>
    have hs := size_wrap_iterate L X
    have hs' := size_unwrap (X := Z) (by omega)
    rw [Function.iterate_succ_apply', under_wrap (by omega), ih (by omega),
      Function.iterate_succ_apply]

/-- The strings on the right of the hole of the adjoint tangle. -/
theorem above_caps_right (k R : ℕ) (hX : X.1 = k + R + (k + R)) :
    above (plainCaps k R) (below (plainWord (plainCups k R)) (beside (k + R) R X)) =
      unbeside k R X := by
  induction R generalizing X with
  | zero => rfl
  | succ R ih =>
    have e₁ : plainCaps k (R + 1) = plainCaps k R ++ [(k + R, true)] := by
      simp [plainCaps, List.range_succ]
    have e₂ : plainCups k (R + 1) = (k + R, false) :: plainCups k R := by
      simp [plainCups, List.range_succ]
    have h₂ := PlainValid.cups (Nat.le_refl k) R
    have hs := size_join (i := k + R) (X := X) (by omega)
    have hs₁ := size_add (i := k + R + 1) (X := X) (by omega)
    have hs₂ := size_beside (X := add (k + R + 1) X) (k := k + R + 2) R (by omega)
    have hs₃ := size_beside (X := X) (k := k + R + 2) R (by omega)
    have e : join (k + R + 2 + 2 * R) (beside (k + R + 2) R (add (k + R + 1) X)) =
        beside (k + R + 2) R X := by
      rw [join_beside_of_ge (by omega), join_succ_add (by omega)]
    rw [e₁, e₂, above_append, ← Nat.add_assoc, beside_succ']
    show above _ (join (k + R) (below (plainWord (plainCups k R))
      (join ((beside (k + R + 2) R (add (k + R + 1) X)).1 - 2 - (k + R)) _))) = _
    rw [hs₂, show (add (k + R + 1) X).1 + 2 * R - 2 - (k + R) = k + R + 2 + 2 * R by omega, e,
      join_below (t := k + R + R + 2) (holes_plainWord _) (rows_plainWord h₂) (by omega) (by omega),
      join_beside_of_le le_rfl (by omega), ih (by omega)]
    rfl

/-- The slices of a tangle begin with cups and caps at the upper edge. -/
theorem around_plainWord (X : Drawing n) (hw : PlainValid N w M) (q : List HSlice) :
    around X N (plainWord w ++ q) = above w (around X M q) := by
  induction w generalizing N with
  | nil => exact congrArg (around X · q) hw
  | cons g w ih =>
    rcases g with ⟨i, _ | _⟩
    · exact congrArg (add i) (ih hw.2)
    · exact congrArg (join i) (ih hw.2)

variable {k B : ℕ} {U V : List (ℕ × Bool)}

/-- Each joining across the cut removes two outer points. -/
theorem size_unwrap_iterate (h : 2 * L ≤ X.1) : (unwrap^[L] X).1 + 2 * L = X.1 := by
  induction L generalizing X with
  | zero => rfl
  | succ L ih =>
    have hs := size_unwrap (X := X) (by omega)
    have := ih (X := unwrap X) (by omega)
    rw [Function.iterate_succ_apply]
    omega

/-- The reflection of the slices of a tangle. -/
theorem under_above_below (hU : PlainValid B U (L + k + R)) (hV : PlainValid (L + k + R) V B)
    (hX : X.1 = k + k) (hZ : Z.1 = B + B) :
    under (above U (below (plainWord V) (wrap^[L] (beside k R X)))) Z =
      under X (unbeside k R (unwrap^[L] (below (plainWord (plainStar V))
        (above (plainStar U) Z)))) := by
  have h₁ := size_beside R (show k ≤ X.1 by omega)
  have h₂ := size_wrap_iterate L (beside k R X)
  have h₃ := size_below (t := L + k + R) (holes_plainWord V) (rows_plainWord hV)
    (show (wrap^[L] (beside k R X)).1 = _ by omega)
  have h₄ := size_above hU.star hZ
  have h₅ := size_below (holes_plainWord _) (rows_plainWord hV.star) h₄
  have h₆ := size_unwrap_iterate (L := L)
    (X := below (plainWord (plainStar V)) (above (plainStar U) Z)) (by omega)
  rw [under_above hU h₃ hZ, under_below hV (by omega) h₄, under_wrap_iterate L (by omega),
    under_beside R (by omega) (by omega)]

/-- The slices of the adjoint tangle draw the reflection of those of the tangle. -/
theorem above_below_adjoint (hU : PlainValid B U (L + k + R)) (hV : PlainValid (L + k + R) V B)
    (hZ : Z.1 = B + B) :
    above (plainCaps k R ++ (plainCaps 0 L ++ plainShift L (plainStar U)))
      (below (plainWord (plainShift L (plainStar V) ++ (plainCups 0 L ++ plainCups k R)))
        (wrap^[L] (beside B R Z))) =
      unbeside k R (unwrap^[L] (below (plainWord (plainStar V)) (above (plainStar U) Z))) := by
  have q₁ := PlainValid.caps (Nat.zero_le (k + R + R)) L
  have q₂ := rows_plainWord (PlainValid.cups (Nat.zero_le (k + R + R)) L)
  have q₃ := rows_plainWord
    ((PlainValid.cups (Nat.le_refl k) R).cast (a' := k + R + R) (by omega) rfl)
  have h₁ := size_beside R (show B ≤ Z.1 by omega)
  have h₂ := size_below (holes_plainWord _) (rows_plainWord hV.star) hZ
  have h₃ := size_beside R (show B ≤ (below (plainWord (plainStar V)) Z).1 by omega)
  have h₄ := size_wrap_iterate L (beside B R (below (plainWord (plainStar V)) Z))
  rw [above_append, above_append, plainWord_append, plainWord_append, below_append, below_append,
    plainWord_plainShift, ← wrap_iterate_below (holes_plainWord _) (rows_plainWord hV.star)
      (by omega), below_beside (holes_plainWord _) (rows_plainWord hV.star) hZ]
  have h₅ := size_below (t := L + B + R) (holes_plainWord _) q₂
    (show (wrap^[L] (beside B R (below (plainWord (plainStar V)) Z))).1 = _ by omega)
  have h₆ := size_above hU.star h₂
  have h₇ := size_beside R (show L + k + R ≤
    (above (plainStar U) (below (plainWord (plainStar V)) Z)).1 by omega)
  have h₈ := size_unwrap_iterate (L := L)
    (X := above (plainStar U) (below (plainWord (plainStar V)) Z)) (by omega)
  have h₉ := size_wrap_iterate L
    (beside (L + k + R) R (above (plainStar U) (below (plainWord (plainStar V)) Z)))
  have h₁₀ := size_below (t := k + R + R + (L + L)) (holes_plainWord _) q₂
    (show (wrap^[L] (beside (L + k + R) R
      (above (plainStar U) (below (plainWord (plainStar V)) Z)))).1 = _ by omega)
  rw [above_below (hU.star.shift L R) (holes_plainWord _) q₃ h₅,
    above_below (hU.star.shift L R) (holes_plainWord _) q₂ (by omega),
    ← wrap_iterate_above hU.star (u := L + k + R + 2 * R) (by omega),
    above_beside hU.star h₂, above_below q₁ (holes_plainWord _) q₃ h₁₀,
    above_caps_left L (k + R + R) (by omega), Nat.add_assoc L k R,
    unwrap_iterate_beside L (by omega), above_caps_right k R (by omega),
    above_below hU.star (holes_plainWord _) (rows_plainWord hV.star) hZ]

end Drawing

open Drawing

variable {a b : ShadedObj}

/-- The parts of the drawing of a tangle. -/
theorem put_eq_above (T : AnnularTLTangle a b) (X : Drawing n) :
    put T X = above T.above
      (below (plainWord T.below) (wrap^[T.left] (beside a.weight T.right X))) := by
  refine (around_plainWord X T.above_valid _).trans (congrArg (above _) ?_)
  have e : T.left + a.weight + T.right - T.left - a.weight = T.right := by omega
  exact congrArg (fun r => below _ (wrap^[T.left] (beside a.weight r X))) e

/-- A tangle around one diagram pairs with another as its adjoint around the other does. -/
theorem under_put (T : AnnularTLTangle a b) {X : Drawing n} {Z : Drawing p}
    (hX : X.1 = a.size) (hZ : Z.1 = b.size) :
    under (put T X) Z = under X (put T.adjoint Z) := by
  rw [put_eq_above, put_eq_above,
    under_above_below T.above_valid T.below_valid (hX.trans (two_mul _)) (hZ.trans (two_mul _))]
  exact congrArg (under X)
    (above_below_adjoint T.above_valid T.below_valid (hZ.trans (two_mul _))).symm

/-- **Turning an annular tangle inside out reflects its diagram.** -/
theorem diagram_adjoint (T : AnnularTLTangle a b) :
    diagram T.adjoint = (diagram T).adjoint ∧ circles T.adjoint = circles T := by
  have h : under (drawing T) ⟨b.size, Diagram.id b.size, 0⟩ =
      under ⟨a.size, Diagram.id a.size, 0⟩ (drawing T.adjoint) := under_put T rfl rfl
  rw [drawing_eq, drawing_eq, under_mk, under_mk] at h
  have h' := eq_of_heq (Sigma.mk.inj h).2
  rw [Diagram.adjoint_id, glue_id] at h'
  have h₁ : (diagram T).adjoint.comp (Diagram.id b.size) = diagram T.adjoint := congrArg Prod.fst h'
  have h₂ : 0 + (diagram T).adjoint.circles (Diagram.id b.size) + circles T =
      circles T.adjoint + 0 := congrArg Prod.snd h'
  rw [Diagram.comp_id] at h₁
  rw [Diagram.circles_id_right] at h₂
  exact ⟨h₁.symm, by omega⟩

end FurtherNotions.AnnularLink
