/-
Isotopies between the words of products and adjoints of boxes.
-/
import Canon.Lemmas.GJS.Zigzag

/-!
# Isotopies for the algebra of boxes

The isotopies of lists of slices behind the rules of the algebra of boxes: the two ways of
bracketing a triple product have the same terms, the adjoint of a term of the product is a term
of the product with the adjoint box once the trace is rotated, and the trace of the top term of
a product is symmetric.
-/

namespace PlanarAlgebraB.GJS

universe u

variable {L : ℕ → Type u}

/-! ### Lists of cups and caps -/

/-- A valid list of slices is valid between equal numbers of points. -/
private theorem valid_cast {s : Bool} {a b a' b' : ℕ} {w : List (Slice L)} (h : Valid s a w b)
    (ha : a = a') (hb : b = b') : Valid s a' w b' := by
  subst ha hb
  exact h

/-- Isotopic lists of slices are isotopic between equal numbers of points. -/
private theorem isotopic_cast {s : Bool} {a b a' b' : ℕ} {w w' : List (Slice L)}
    (h : IsotopicB s a b w w') (ha : a = a') (hb : b = b') : IsotopicB s a' b' w w' := by
  subst ha hb
  exact h

/-- Two moves to the right of a list of slices compose. -/
private theorem map_shift_map_shift (p i : ℕ) (w : List (Slice L)) :
    (w.map (Slice.shift i)).map (Slice.shift p) = w.map (Slice.shift (p + i)) := by
  rw [List.map_map]
  refine List.map_congr_left fun g _ => ?_
  rcases g with ⟨n, t⟩
  show (p + (i + n), t) = (p + i + n, t)
  rw [Nat.add_assoc]

/-- Reflection commutes with the move to the right, for any adjoints of the labels. -/
private theorem starWord_shift [∀ k, Star (L k)] (d : ℕ) (w : List (Slice L)) :
    starWord (w.map (Slice.shift d)) = (starWord w).map (Slice.shift d) := by
  have h : ∀ g : Slice L, (g.shift d).star = g.star.shift d := by
    rintro ⟨i, c | x⟩ <;> rfl
  rw [starWord, starWord, List.map_map, List.map_reverse, List.map_map]
  congr 2
  funext g
  exact h g

/-- Nested cups moved to the right. -/
private theorem map_shift_cupsN (d p m : ℕ) :
    (cupsN p m : List (Slice L)).map (Slice.shift d) = cupsN (d + p) m := by
  rw [cupsN, cupsN, List.map_map]
  refine List.map_congr_left fun j _ => ?_
  show Slice.cup (d + (p + j)) = Slice.cup (d + p + j)
  rw [Nat.add_assoc]

/-- The cups around a place moved to the right. -/
private theorem map_shift_cupsDown (d : ℕ) {s i : ℕ} (hi : i ≤ s) :
    (cupsDown s i : List (Slice L)).map (Slice.shift d) = cupsDown (d + s) i := by
  rw [cupsDown, cupsDown, List.map_map]
  refine List.map_congr_left fun j hj => ?_
  have hj' : j < i := List.mem_range.1 hj
  show Slice.cup (d + (s - 1 - j)) = Slice.cup (d + s - 1 - j)
  congr 1
  omega

/-- The cups around a place: the inner ones, then the outer ones. -/
private theorem cupsDown_add (s m n : ℕ) :
    (cupsDown s (m + n) : List (Slice L)) = cupsDown s m ++ cupsDown (s - m) n := by
  rw [cupsDown, cupsDown, cupsDown, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  show Slice.cup (s - 1 - (m + j)) = Slice.cup (s - m - 1 - j)
  congr 1
  omega

/-- The cups that join all the points on the left of a place are nested cups. -/
theorem cupsDown_self (m : ℕ) : (cupsDown m m : List (Slice L)) = cupsN 0 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [cupsN_succ, ← ih, Nat.zero_add, show (cupsDown (m + 1) (m + 1) : List (Slice L)) =
      cupsDown (m + 1) (1 + m) by rw [Nat.add_comm 1 m], cupsDown_add]
    rfl

/-! ### Reflections -/

/-- The reflection of the cups that join the points on either side of a place is nested
caps. -/
theorem starWord_cupsDown [∀ k, Star (L k)] {d i : ℕ} (hi : i ≤ d) :
    starWord (cupsDown d i : List (Slice L)) = capsN (d - i) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cupsDown_add, starWord_append, ih (by omega), capsN_succ,
      show d - (i + 1) + 1 = d - i by omega]
    rfl

/-- The reflection of a term of the product of two boxes. -/
theorem starWord_mulW [∀ k, Star (L k)] {i : ℕ} {x u : List (Slice L)} (hi : i ≤ deg x) :
    starWord (mulW i x u) =
      capsN (deg x - i) i ++ (starWord u).map (Slice.shift (deg x)) ++ starWord x := by
  rw [mulW, starWord_append, starWord_append, starWord_cupsDown hi, starWord_shift,
    List.append_assoc]

/-! ### Associativity -/

/-- The exchange behind associativity.  Below a list of slices `u` moved `c` strings to the
right, the `j` cups around the place `c` and the `i` cups around a place `a` on the left of
them may be drawn in the other order: first the cups around `a`, then `u` and its cups, which
have moved `2 i` strings to the left. -/
private theorem isotopic_cups_exchange {K n c e a i j b : ℕ} {u : List (Slice L)}
    (hu : Valid false K u (n + K)) (hc : Even c) (hi : i ≤ a) (hj : j ≤ n)
    (ha : a + i + j ≤ c) (he : e + 2 * i = c) (hb : b + 2 * j = e + n + K) :
    IsotopicB false (c + K) b
      (u.map (Slice.shift c) ++ cupsDown c j ++ cupsDown a i)
      (cupsDown a i ++ u.map (Slice.shift e) ++ cupsDown e j) := by
  obtain ⟨p, rfl⟩ : ∃ p, a = i + p := ⟨a - i, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q, e = p + (j + q) := ⟨e - p - j, by omega⟩
  subst he
  have hee : Even (p + (j + q)) := by
    rw [Nat.even_iff] at hc ⊢
    omega
  have ht : Valid (L := L) false (i + p + i) (cupsDown (i + p) i) p :=
    valid_cast (valid_cupsDown false (Nat.le_add_right i p) (Nat.le_refl _)) rfl (by omega)
  -- the cups around `c` pass the cups around `a`
  have hr₁ : Valid (L := L) (shade false p) (j + q + n + K) (cupsDown (j + q) j)
      (j + q + n + K - 2 * j) :=
    valid_cupsDown _ (Nat.le_add_right j q) (by omega)
  have h₁ := isotopic_shift_comm ht hr₁
  rw [map_shift_cupsDown p (Nat.le_add_right j q),
    map_shift_cupsDown (i + p + i) (Nat.le_add_right j q),
    show i + p + i + (j + q) = p + (j + q) + 2 * i by omega] at h₁
  have hu' : Valid false (p + (j + q) + 2 * i + K) (u.map (Slice.shift (p + (j + q) + 2 * i)))
      (p + (j + q) + 2 * i + (n + K)) := valid_shift_even hc hu
  have h₁' := IsotopicB.append_left hu' (isotopic_cast h₁ (by omega) (show _ = b by omega))
  -- the list `u` passes the cups around `a`
  have hr₂ : Valid (shade false p) (j + q + K + 0) (u.map (Slice.shift (j + q)))
      (j + q + (n + K) + 0) := by
    refine Valid.shift ?_ 0
    rw [← shade_add, shade_of_even false hee]
    exact hu
  have h₂ := isotopic_shift_comm ht hr₂
  rw [map_shift_map_shift, map_shift_map_shift,
    show i + p + i + (j + q) = p + (j + q) + 2 * i by omega] at h₂
  have hcu : Valid (L := L) false (p + (j + q + (n + K) + 0)) (cupsDown (p + (j + q)) j) b :=
    valid_cast (valid_cupsDown false (by omega) (by omega)) rfl (by omega)
  have h₂' := isotopic_cast (IsotopicB.append_right h₂ hcu)
    (show i + p + i + (j + q + K + 0) = p + (j + q) + 2 * i + K by omega) rfl
  rw [← List.append_assoc, ← List.append_assoc] at h₁'
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₁')
    (Relation.EqvGen.symm _ _ h₂')

/-- The first two boxes of a triple product, side by side. -/
private theorem valid_append_shift {K : ℕ} {x y : List (Slice L)} (hx : IsAt K x)
    (hy : IsAt K y) :
    Valid false K (x ++ y.map (Slice.shift (deg x))) (deg x + deg y + K) :=
  Valid.append hx (valid_cast (valid_shift_even (even_deg x) hy) rfl
    (Nat.add_assoc _ _ _).symm)

/-- The term of `x (y u)` in which `u` is joined to `y` first: the boxes side by side, then the
cups between `y` and `u`, then the cups on the right of `x`. -/
private theorem mulW_mulW_right (i : ℕ) {j : ℕ} {x y u : List (Slice L)} (hj : j ≤ deg y) :
    mulW i x (mulW j y u) = x ++ y.map (Slice.shift (deg x)) ++
      (u.map (Slice.shift (deg x + deg y)) ++ cupsDown (deg x + deg y) j ++
        cupsDown (deg x) i) := by
  rw [mulW, mulW, List.map_append, List.map_append, map_shift_map_shift,
    map_shift_cupsDown (deg x) hj]
  simp only [List.append_assoc]

/-- The term of `(x y) u` in which `y` is joined to `x` first: the boxes side by side, then
the cups on the right of `x`, then `u` and the cups on its left. -/
private theorem mulW_mulW_left {K i : ℕ} (j : ℕ) {x y : List (Slice L)} (u : List (Slice L))
    (hx : IsAt K x) (hy : IsAt K y) (hix : i ≤ deg x) (hiy : i ≤ deg y) :
    mulW j (mulW i x y) u = x ++ y.map (Slice.shift (deg x)) ++
      (cupsDown (deg x) i ++ u.map (Slice.shift (deg x + deg y - 2 * i)) ++
        cupsDown (deg x + deg y - 2 * i) j) := by
  rw [mulW, deg_mulW hx hy hix hiy, mulW]
  simp only [List.append_assoc]

/-- **Associativity, first case.** If the `i` points that `x` joins and the `j` points that
`u` joins fit side by side on the top of `y`, the terms of the two bracketings are isotopic. -/
theorem isotopic_assoc_of_le {K i j : ℕ} {x y u : List (Slice L)} (hx : IsAt K x)
    (hy : IsAt K y) (hu : IsAt K u) (hi : i ≤ deg x) (hj : j ≤ deg u) (hij : i + j ≤ deg y) :
    IsotopicB false K (deg x + deg y + deg u - 2 * i - 2 * j + K) (mulW i x (mulW j y u))
      (mulW j (mulW i x y) u) := by
  rw [mulW_mulW_right i (by omega), mulW_mulW_left j u hx hy hi (by omega)]
  exact IsotopicB.append_left (valid_append_shift hx hy)
    (isotopic_cups_exchange hu ((even_deg x).add (even_deg y)) hi hj (by omega) (by omega)
      (by omega))

/-- **Associativity, second case.** If the `i` points that `x` joins and the `j` points that
`u` joins do not fit side by side on the top of `y`, then `x` is joined to all the free points
of `y` and to points of `u`: the term is isotopic to a term of the other bracketing with
different indices. -/
theorem isotopic_assoc_of_lt {K i j : ℕ} {x y u : List (Slice L)} (hx : IsAt K x)
    (hy : IsAt K y) (hu : IsAt K u) (hi : i ≤ deg x) (hj : j ≤ deg u) (hjy : j ≤ deg y)
    (hiu : i + 2 * j ≤ deg y + deg u) (hij : deg y < i + j) :
    IsotopicB false K (deg x + deg y + deg u - 2 * i - 2 * j + K) (mulW i x (mulW j y u))
      (mulW (i + 2 * j - deg y) (mulW (deg y - j) x y) u) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, deg y = i₀ + j := ⟨deg y - j, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, i = i₀ + m := ⟨i - i₀, by omega⟩
  rw [show deg y - j = i₀ by omega, show i₀ + m + 2 * j - deg y = j + m by omega,
    mulW_mulW_right (i₀ + m) hjy, mulW_mulW_left (j + m) u hx hy (by omega) (by omega),
    cupsDown_add (deg x) i₀ m, cupsDown_add (deg x + deg y - 2 * i₀) j m,
    show deg x + deg y - 2 * i₀ - j = deg x - i₀ by omega]
  have h := IsotopicB.append_left (valid_append_shift hx hy) (IsotopicB.append_right
    (isotopic_cups_exchange (i := i₀) (j := j) (a := deg x) (e := deg x + deg y - 2 * i₀)
      (b := deg x + deg u + K - i₀ - j) hu ((even_deg x).add (even_deg y)) (by omega) hj
      (by omega) (by omega) (by omega))
    (valid_cast (valid_cupsDown false (d := deg x - i₀) (i := m) (by omega) (by omega)) rfl
      (show _ = deg x + deg y + deg u - 2 * (i₀ + m) - 2 * j + K by omega)))
  simpa only [List.append_assoc] using h

/-! ### The adjoint and the trace -/

/-- Cups that join the `p` points on either side of the place `p + i` above a list of slices:
the list may instead be drawn `2 (p + i)` strings to the right, below `i` nested caps on the
right of the place `p + i + p`, and then all the points on the left of the place `p + i` are
joined by nested cups. -/
private theorem isotopic_cupsDown_append {s : Bool} {a b : ℕ} (p : ℕ) {i : ℕ}
    {t : List (Slice L)} (ht : Valid s a t b) (hi : i ≤ a) :
    IsotopicB s (2 * p + a) b (cupsDown (p + i) p ++ t)
      (capsN (p + i + p) i ++ t.map (Slice.shift (2 * (p + i))) ++ cupsN 0 (p + i)) := by
  obtain ⟨a', rfl⟩ := Nat.exists_eq_add_of_le hi
  have hc : Valid (L := L) s (2 * p + (i + a')) (cupsDown (p + i) p) (i + a') :=
    valid_cast (valid_cupsDown s (Nat.le_add_right p i) (by omega)) rfl (by omega)
  have h₁ := IsotopicB.append_left hc (isotopic_zigzag_right ht hi)
  have ht₀ : Valid (L := L) s (p + i + p) (cupsDown (p + i) p) i :=
    valid_cast (valid_cupsDown s (Nat.le_add_right p i) (Nat.le_refl _)) rfl (by omega)
  have hr : Valid (shade s i) a' (capsN 0 i ++ t.map (Slice.shift i)) (i + b) := by
    refine Valid.append (b := i + (i + a')) (valid_cast (valid_capsN _ 0 i a') (by omega)
      (by omega)) (valid_cast (Valid.shift (s := shade s i) (i := i) ?_ 0) rfl rfl)
    rw [shade_shade]
    exact ht
  have h₂ := isotopic_shift_comm ht₀ hr
  rw [List.map_append, List.map_append, map_shift_capsN, map_shift_capsN, map_shift_map_shift,
    map_shift_map_shift] at h₂
  have hcu : Valid (L := L) s (i + (i + b)) (cupsN 0 i) b :=
    valid_cast (valid_cupsN s 0 i b) (by omega) (by omega)
  have h₃ := isotopic_cast (IsotopicB.append_right h₂ hcu)
    (show p + i + p + a' = 2 * p + (i + a') by omega) rfl
  have e : (cupsN 0 (p + i) : List (Slice L)) = cupsDown (p + i) p ++ cupsN 0 i := by
    rw [← cupsDown_self (p + i), ← cupsDown_self i, cupsDown_add, Nat.add_sub_cancel_left]
  rw [e, show 2 * (p + i) = p + i + p + i by omega]
  rw [show i + 0 = i by omega, show i + i = 2 * i by omega,
    show p + i + p + 0 = p + i + p by omega] at h₃
  have h₄ : IsotopicB s (2 * p + (i + a')) b
      (cupsDown (p + i) p ++ (capsN i i ++ t.map (Slice.shift (2 * i)) ++ cupsN 0 i))
      (capsN (p + i + p) i ++ t.map (Slice.shift (p + i + p + i)) ++
        (cupsDown (p + i) p ++ cupsN 0 i)) := by
    simpa only [List.append_assoc] using h₃
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h₁) h₄

/-- The isotopy of the adjoint of a term of the product, for a box `x` with `d` top points
and with the adjoint of `x` written out. -/
private theorem isotopic_adjoint_aux [∀ k, Star (L k)] {K i d : ℕ} {x u v : List (Slice L)}
    (hx : Valid false K x (d + K)) (hu : IsAt K u) (hv : IsAt K v) (hd : Even d) (hi : i ≤ d)
    (hiu : i ≤ deg u) (hdv : deg v + 2 * i = d + deg u) :
    IsotopicB false K K
      (capsN 0 d ++ (starWord x).map (Slice.shift d) ++ v.map (Slice.shift d) ++
        cupsDown d (d - i) ++ starWord u)
      (capsN 0 d ++
        (starWord x ++ v ++ capsN (d - i) i ++
          (starWord u).map (Slice.shift d)).map (Slice.shift d) ++
        cupsN 0 d) := by
  obtain ⟨p, rfl⟩ : ∃ p, d = p + i := ⟨d - i, by omega⟩
  have hQ : Valid false K
      (capsN 0 (p + i) ++ (starWord x).map (Slice.shift (p + i)) ++ v.map (Slice.shift (p + i)))
      (2 * p + (deg u + K)) :=
    ((valid_cast (valid_capsN false 0 (p + i) K) (Nat.zero_add K) (by omega)).append
      (valid_shift_even hd hx.star)).append
      (valid_cast (valid_shift_even hd hv) rfl (by omega))
  have h := IsotopicB.append_left hQ
    (isotopic_cupsDown_append p hu.star (show i ≤ deg u + K by omega))
  rw [Nat.add_sub_cancel, List.map_append, List.map_append, List.map_append, map_shift_capsN,
    map_shift_map_shift, show p + i + (p + i) = 2 * (p + i) by omega]
  simpa only [List.append_assoc] using h

/-- **The adjoint of a term of the product.** For boxes `x`, `u`, `v` of level `K` with
`deg v + 2 i = deg x + deg u`, the tangle of `v` above the reflection of the `i`-th term of
`x u`, rotated so that the reflection of `x` comes first and with its first `deg x` strings
closed around the left, is isotopic to the `(deg x - i)`-th term of the product of the adjoint
of `x` with `v` above the reflection of `u`. -/
theorem isotopic_adjoint [∀ k, Star (L k)] {K i : ℕ} {x u v : List (Slice L)} (hx : IsAt K x)
    (hu : IsAt K u) (hv : IsAt K v) (hi : i ≤ deg x) (hiu : i ≤ deg u)
    (hd : deg v + 2 * i = deg x + deg u) :
    IsotopicB false K K (mulW (deg x - i) (starW x) v ++ starWord u)
      (capsN 0 (deg x) ++
        (starWord x ++ v ++ capsN (deg x - i) i ++
          (starWord u).map (Slice.shift (deg x))).map (Slice.shift (deg x)) ++
        cupsN 0 (deg x)) := by
  rw [mulW, deg_starW hx]
  exact isotopic_adjoint_aux hx hu hv (even_deg x) hi hiu hd

/-- **The trace property.** For boxes `x`, `y` of level `K` with `d` top points each, the top
term of the product `x y` is isotopic to the tangle `x` moved `d` to the right, then cups, then
`y`, with its first `d` strings closed around the left. -/
theorem isotopic_trace {K d : ℕ} {x y : List (Slice L)} (hx : IsAt K x) (hy : IsAt K y)
    (hdx : deg x = d) (hdy : deg y = d) :
    IsotopicB false K K
      (capsN 0 d ++ (x.map (Slice.shift d) ++ cupsN 0 d ++ y).map (Slice.shift d) ++ cupsN 0 d)
      (mulW d x y) := by
  subst hdx
  have hv : Valid false (deg x + K) (y.map (Slice.shift (deg x)) ++ cupsN 0 (deg x)) K :=
    (valid_shift_even (even_deg x) hy).append
      (valid_cast (valid_cupsN false 0 (deg x) K) (by omega) (Nat.zero_add K))
  have h := IsotopicB.append_right (isotopic_zigzag_left hx (Nat.le_add_right (deg x) K)) hv
  rw [mulW, cupsDown_self, List.map_append, List.map_append, map_shift_map_shift,
    map_shift_cupsN, show deg x + deg x = 2 * deg x by omega, Nat.add_zero]
  simpa only [List.append_assoc] using h

end PlanarAlgebraB.GJS
