/-
Basic rules for formal combinations of lists of slices.
-/
import Canon.Lemmas.GJS.Words

/-!
# Formal combinations of lists of slices: basic rules

Validity of the lists of nested caps and cups, of the terms of the product and of the adjoint of
boxes; the typed pieces `Hom p q` are stable under products, adjoints and moves to the right.
-/

open scoped ComplexConjugate

namespace PlanarAlgebraB.GJS

universe u

variable {L : ℕ → Type u}

/-! ### Lists of slices -/

/-- Nested caps lead from `p + r` points to `p + r + 2 m` points. -/
theorem valid_capsN (s : Bool) (p m r : ℕ) :
    Valid (L := L) s (p + r) (capsN p m) (p + r + 2 * m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [capsN, List.range_succ, List.map_append]
    refine Valid.append ih ⟨?_, ?_⟩
    · show p + m ≤ p + r + 2 * m
      omega
    · show p + r + 2 * m - 0 + 2 = p + r + 2 * (m + 1)
      omega

/-- Nested cups lead from `p + r + 2 m` points to `p + r` points. -/
theorem valid_cupsN (s : Bool) (p m r : ℕ) :
    Valid (L := L) s (p + r + 2 * m) (cupsN p m) (p + r) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [cupsN, List.range_succ, List.reverse_append, List.map_append]
    refine Valid.append (b := p + r + 2 * m) ⟨?_, ?_⟩ ih
    · show p + m + 2 ≤ p + r + 2 * (m + 1)
      omega
    · show p + r + 2 * (m + 1) - 2 + 0 = p + r + 2 * m
      omega

/-- The cups joining `i` points on either side of the place `d` lead from `c` points to
`c - 2 i` points, if there are `i` points on the left and on the right of the place. -/
theorem valid_cupsDown (s : Bool) {d i c : ℕ} (hi : i ≤ d) (hc : d + i ≤ c) :
    Valid (L := L) s c (cupsDown d i) (c - 2 * i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [cupsDown, List.range_succ, List.map_append]
    refine Valid.append (ih (by omega) (by omega)) ⟨?_, ?_⟩
    · show d - 1 - i + 2 ≤ c - 2 * i
      omega
    · show c - 2 * i - 2 + 0 = c - 2 * (i + 1)
      omega

/-- The reflection of nested caps is nested cups. -/
theorem starWord_capsN [∀ k, Star (L k)] (p m : ℕ) :
    starWord (capsN p m : List (Slice L)) = cupsN p m :=
  starWord_map_cap (fun j => p + j) (List.range m)

/-- Along a list of slices between `p` and `q` points, the points below and the points above
balance. -/
theorem valid_sum_eq {s : Bool} {p q : ℕ} {w : List (Slice L)} (h : Valid s p w q) :
    q + (w.map Slice.top).sum = p + (w.map Slice.bot).sum := by
  induction w generalizing p with
  | nil =>
    have h' : p = q := h
    simp [h']
  | cons g w ih =>
    obtain ⟨hg, hw⟩ := h
    have htop := hg.pos_add_top_le
    have := ih hw
    simp only [List.map_cons, List.sum_cons]
    omega

/-- A list of slices between `p` and `q` points with `q ≥ p` adds `q - p` points. -/
theorem deg_of_valid {s : Bool} {p q : ℕ} {w : List (Slice L)} (h : Valid s p w q) :
    deg w = q - p := by
  have := valid_sum_eq h
  rw [deg]
  omega

/-- A list of slices between `p` and `q` points with `p ≤ q` is a box of level `p`. -/
theorem isAt_of_valid {p q : ℕ} {w : List (Slice L)} (h : Valid false p w q) (hpq : p ≤ q) :
    IsAt p w := by
  rw [IsAt, deg_of_valid h, Nat.sub_add_cancel hpq]
  exact h

/-- A box of level `k` is a box of every higher level. -/
theorem IsAt.mono {k k' : ℕ} {w : List (Slice L)} (h : IsAt k w) (hk : k ≤ k') : IsAt k' w := by
  have := Valid.add_right h (k' - k)
  rw [Nat.add_sub_cancel' hk, Nat.add_assoc, Nat.add_sub_cancel' hk] at this
  exact this

/-- The points above and the points below every list of slices have the same parity. -/
theorem even_sum_bot_add_sum_top (w : List (Slice L)) :
    Even ((w.map Slice.bot).sum + (w.map Slice.top).sum) := by
  induction w with
  | nil => exact ⟨0, rfl⟩
  | cons g w ih =>
    have hg : Even (g.bot + g.top) := by
      rcases g with ⟨i, (_ | _) | x⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨x.1, rfl⟩
    simp only [List.map_cons, List.sum_cons]
    have := hg.add ih
    rwa [Nat.add_add_add_comm] at this

/-- The number of points that a list of slices adds is even. -/
theorem even_deg (w : List (Slice L)) : Even (deg w) := by
  have h := even_sum_bot_add_sum_top w
  rw [deg]
  rcases h with ⟨r, hr⟩
  rw [Nat.even_iff]
  omega

/-- The number of top points of a box is even. -/
theorem IsGJS.even_deg {w : List (Slice L)} (_h : IsGJS w) : Even (deg w) :=
  GJS.even_deg w

/-- The empty list is the box of level `0` without top points. -/
theorem isAt_nil (k : ℕ) : IsAt k ([] : List (Slice L)) := by
  show k = 0 + k
  omega


/-- The shading is the same across an even number of strings. -/
theorem shade_of_even (s : Bool) {d : ℕ} (hd : Even d) : shade s d = s := by
  obtain ⟨r, rfl⟩ := hd
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [show r + 1 + (r + 1) = r + r + 2 by omega, shade_add_two]
    exact ih

/-- A list of slices moved an even number of strings to the right is valid with the same
shading. -/
theorem valid_shift_even {s : Bool} {d p q : ℕ} (hd : Even d) {w : List (Slice L)}
    (h : Valid s p w q) : Valid s (d + p) (w.map (Slice.shift d)) (d + q) := by
  have := h.shift_left d
  rw [shade_of_even s hd, Nat.add_comm p d, Nat.add_comm q d] at this
  exact this

/-- A term of the product of two boxes of level `k` leads from `k` points to the top points
that are not joined and `k` more points. -/
theorem valid_mulW {k i : ℕ} {x y : List (Slice L)} (hx : IsAt k x) (hy : IsAt k y)
    (hix : i ≤ deg x) (hiy : i ≤ deg y) :
    Valid false k (mulW i x y) (deg x + deg y - 2 * i + k) := by
  have hsh : Valid false (deg x + k) (y.map (Slice.shift (deg x))) (deg x + (deg y + k)) := by
    have := valid_shift_even (even_deg x) hy
    rwa [Nat.add_comm (deg x) k] at this ⊢
  have hc : Valid (L := L) false (deg x + (deg y + k)) (cupsDown (deg x) i)
      (deg x + (deg y + k) - 2 * i) := valid_cupsDown false hix (by omega)
  have := (Valid.append hx hsh).append hc
  rwa [show deg x + (deg y + k) - 2 * i = deg x + deg y - 2 * i + k by omega] at this

/-- The terms of the product of two boxes of level `k` are boxes of level `k`. -/
theorem isAt_mulW {k i : ℕ} {x y : List (Slice L)} (hx : IsAt k x) (hy : IsAt k y)
    (hix : i ≤ deg x) (hiy : i ≤ deg y) : IsAt k (mulW i x y) :=
  isAt_of_valid (valid_mulW hx hy hix hiy) (Nat.le_add_left _ _)

/-- The number of top points of a term of the product. -/
theorem deg_mulW {k i : ℕ} {x y : List (Slice L)} (hx : IsAt k x) (hy : IsAt k y)
    (hix : i ≤ deg x) (hiy : i ≤ deg y) : deg (mulW i x y) = deg x + deg y - 2 * i := by
  rw [deg_of_valid (valid_mulW hx hy hix hiy), Nat.add_sub_cancel]

/-- The adjoint of a box of level `k` leads from `k` points to the top points of the box and
`k` more points. -/
theorem valid_starW [∀ k, Star (L k)] {k : ℕ} {x : List (Slice L)} (hx : IsAt k x) :
    Valid false k (starW x) (deg x + k) := by
  have hc := valid_capsN (L := L) false 0 (deg x) k
  have hs := valid_shift_even (even_deg x) hx.star
  rw [Nat.zero_add] at hc
  refine Valid.append hc ?_
  rwa [show k + 2 * deg x = deg x + (deg x + k) by omega]

/-- The adjoint of a box of level `k` is a box of level `k`. -/
theorem isAt_starW [∀ k, Star (L k)] {k : ℕ} {x : List (Slice L)} (hx : IsAt k x) :
    IsAt k (starW x) :=
  isAt_of_valid (valid_starW hx) (Nat.le_add_left _ _)

/-- The adjoint of a box has as many top points as the box. -/
theorem deg_starW [∀ k, Star (L k)] {k : ℕ} {x : List (Slice L)} (hx : IsAt k x) :
    deg (starW x) = deg x := by
  rw [deg_of_valid (valid_starW hx), Nat.add_sub_cancel]

/-- The closure of the last string of a box of level `k + 1` leads from `k` points to the top
points of the box and `k` more points. -/
theorem valid_closeW {k : ℕ} {x : List (Slice L)} (hx : IsAt (k + 1) x) :
    Valid false k (closeW k x) (deg x + k) := by
  have hx' : Valid false (k + 2) x (deg x + k + 2) := Valid.add_right hx 1
  refine ⟨Nat.le_refl k, Valid.append hx' ⟨?_, ?_⟩⟩
  · show deg x + k + 2 ≤ deg x + k + 2
    exact Nat.le_refl _
  · show deg x + k + 2 - 2 + 0 = deg x + k
    omega

/-- Closing the last string of a box of level `k + 1` gives a box of level `k` with as many
top points. -/
theorem isAt_closeW {k : ℕ} {x : List (Slice L)} (hx : IsAt (k + 1) x) :
    IsAt k (closeW k x) ∧ deg (closeW k x) = deg x :=
  ⟨isAt_of_valid (valid_closeW hx) (Nat.le_add_left _ _),
    by rw [deg_of_valid (valid_closeW hx), Nat.add_sub_cancel]⟩


/-! ### Typed combinations -/

/-- A list of slices between `p` and `q` points lies in `Hom p q`. -/
theorem wd_mem_hom {p q : ℕ} {w : List (Slice L)} (h : Valid false p w q) :
    (WordCalc.wd w : V L) ∈ Hom p q :=
  Submodule.subset_span ⟨w, h, rfl⟩

/-- The unit lies in `Hom p p`. -/
theorem one_mem_hom (p : ℕ) : (1 : V L) ∈ Hom p p :=
  wd_mem_hom (w := []) rfl

/-- Products of typed combinations are typed. -/
theorem mul_mem_hom {p q r : ℕ} {a b : V L} (ha : a ∈ Hom p q) (hb : b ∈ Hom q r) :
    a * b ∈ Hom p r := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨v, hv, rfl⟩ := hy
      rw [← WordCalc.wd_append]
      exact wd_mem_hom (hu.append hv)
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ hx

/-- A typed combination stays typed with one more string on the right. -/
theorem hom_le_succ (p q : ℕ) : Hom (L := L) p q ≤ Hom (p + 1) (q + 1) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  exact wd_mem_hom (hw.add_right 1)

/-- A typed combination stays typed with more strings on the right. -/
theorem hom_le_add (p q r : ℕ) : Hom (L := L) p q ≤ Hom (p + r) (q + r) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, hw, rfl⟩
  exact wd_mem_hom (hw.add_right r)

/-- The move to the right on a list of slices. -/
theorem shiftL_wd (d : ℕ) (w : List (Slice L)) :
    shiftL d (WordCalc.wd w : V L) = WordCalc.wd (w.map (Slice.shift d)) :=
  ofWords_wd _ _

/-- The move to the right is multiplicative. -/
theorem shiftL_mul (d : ℕ) (a b : V L) : shiftL d (a * b) = shiftL d a * shiftL d b := by
  have h₁ : ∀ u : List (Slice L), (shiftL d).comp (LinearMap.mulLeft ℂ (WordCalc.wd u : V L)) =
      (LinearMap.mulLeft ℂ (shiftL d (WordCalc.wd u : V L))).comp (shiftL d) := by
    intro u
    refine WordCalc.ext_wd fun v => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [← WordCalc.wd_append, shiftL_wd, shiftL_wd, shiftL_wd, List.map_append,
      WordCalc.wd_append]
  have h₂ : (shiftL d).comp (LinearMap.mulRight ℂ b) =
      (LinearMap.mulRight ℂ (shiftL d b)).comp (shiftL d) := by
    refine WordCalc.ext_wd fun u => ?_
    simpa only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using
      LinearMap.congr_fun (h₁ u) b
  simpa only [LinearMap.comp_apply, LinearMap.mulRight_apply] using LinearMap.congr_fun h₂ a

/-- Two moves to the right compose. -/
theorem shiftL_shiftL (d d' : ℕ) (a : V L) : shiftL d (shiftL d' a) = shiftL (d + d') a := by
  have h : (shiftL (L := L) d).comp (shiftL d') = shiftL (d + d') := by
    refine WordCalc.ext_wd fun w => ?_
    rw [LinearMap.comp_apply, shiftL_wd, shiftL_wd, shiftL_wd, List.map_map]
    congr 2
    funext g
    rcases g with ⟨i, t⟩
    show (d + (d' + i), t) = (d + d' + i, t)
    rw [Nat.add_assoc]
  exact LinearMap.congr_fun h a

/-- The move by no string is the identity. -/
theorem shiftL_zero (a : V L) : shiftL 0 a = a := by
  have h : shiftL (L := L) 0 = LinearMap.id := by
    refine WordCalc.ext_wd fun w => ?_
    rw [shiftL_wd, LinearMap.id_apply]
    congr 1
    have e : (Slice.shift 0 : Slice L → Slice L) = id := by
      funext g
      rcases g with ⟨i, t⟩
      show (0 + i, t) = (i, t)
      rw [Nat.zero_add]
    rw [e, List.map_id]
  exact LinearMap.congr_fun h a

/-- A typed combination moved an even number of strings to the right is typed. -/
theorem shiftL_mem_hom {d p q : ℕ} (hd : Even d) {a : V L} (ha : a ∈ Hom p q) :
    shiftL d a ∈ Hom (d + p) (d + q) := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [shiftL_wd]
    exact wd_mem_hom (valid_shift_even hd hw)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx


section Star

variable [∀ k, InvolutiveStar (L k)]

/-- The adjoint of a list of slices. -/
theorem starL_wd (w : List (Slice L)) :
    starL (WordCalc.wd w : V L) = WordCalc.wd (starWord w) := by
  rw [starL, WordCalc.wd, MonoidAlgebra.map_single]
  have e : (starRingEnd ℂ : ℂ →+ ℂ) 1 = 1 := map_one (starRingEnd ℂ)
  rw [e]
  exact ofWords_wd _ w

/-- The adjoint is additive. -/
theorem starL_add (a b : V L) : starL (a + b) = starL a + starL b := by
  rw [starL, MonoidAlgebra.map_add, map_add]
  rfl

/-- The adjoint of a multiple of a list of slices. -/
theorem starL_smul_wd (c : ℂ) (w : List (Slice L)) :
    starL (c • (WordCalc.wd w : V L)) = conj c • WordCalc.wd (starWord w) := by
  rw [starL, WordCalc.wd, MonoidAlgebra.smul_single, MonoidAlgebra.map_single, smul_eq_mul,
    mul_one]
  have e : (MonoidAlgebra.single (FreeMonoid.ofList w) ((starRingEnd ℂ : ℂ →+ ℂ) c) : V L) =
      conj c • WordCalc.wd w := by
    rw [WordCalc.wd, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rfl
  rw [e, map_smul, ofWords_wd]

/-- The adjoint is conjugate linear. -/
theorem starL_smul (c : ℂ) (a : V L) : starL (c • a) = conj c • starL a := by
  have h0 : starL (0 : V L) = 0 := by rw [starL, MonoidAlgebra.map_zero, map_zero]
  induction a using WordCalc.induction_wd with
  | zero => rw [smul_zero, h0, smul_zero]
  | add f g hf hg => rw [smul_add, starL_add, hf, hg, starL_add, smul_add]
  | smul_wd c' w => rw [smul_smul, starL_smul_wd, starL_smul_wd, map_mul, smul_smul]

/-- The adjoint of a difference. -/
theorem starL_sub (a b : V L) : starL (a - b) = starL a - starL b := by
  have h : starL (-b) = -starL b := by
    have := starL_smul (-1) b
    rwa [map_neg, map_one, neg_one_smul, neg_one_smul] at this
  rw [sub_eq_add_neg, starL_add, h, sub_eq_add_neg]

/-- The adjoint of zero. -/
theorem starL_zero : starL (0 : V L) = 0 := by
  have h := starL_smul 0 (0 : V L)
  rwa [zero_smul, map_zero, zero_smul] at h

/-- The adjoint reverses products. -/
theorem starL_mul (a b : V L) : starL (a * b) = starL b * starL a := by
  induction a using WordCalc.induction_wd with
  | zero => rw [zero_mul, starL_zero, mul_zero]
  | add f g hf hg => rw [add_mul, starL_add, hf, hg, starL_add, mul_add]
  | smul_wd c u =>
    induction b using WordCalc.induction_wd with
    | zero => rw [mul_zero, starL_zero, zero_mul]
    | add f g hf hg => rw [mul_add, starL_add, hf, hg, starL_add, add_mul]
    | smul_wd c' v =>
      rw [smul_mul_smul_comm, ← WordCalc.wd_append, starL_smul_wd, starL_smul_wd,
        starL_smul_wd, smul_mul_smul_comm, ← WordCalc.wd_append, starWord_append, map_mul,
        mul_comm]

/-- The adjoint of the unit. -/
theorem starL_one : starL (1 : V L) = 1 :=
  starL_wd []

/-- Reflecting a list of slices twice gives the list back. -/
theorem starWord_starWord_eq (w : List (Slice L)) : starWord (starWord w) = w := by
  have h : ∀ g : Slice L, g.star.star = g := by
    rintro ⟨i, c | x⟩
    · show (i, Sum.inl (!!c)) = (i, Sum.inl c)
      rw [Bool.not_not]
    · show (i, Sum.inr ⟨x.1, star (star x.2)⟩) = (i, Sum.inr x)
      rw [star_star]
  induction w with
  | nil => rfl
  | cons g w ih =>
    rw [starWord_cons, starWord_append, ih]
    show [g.star.star] ++ w = g :: w
    rw [h]
    rfl

/-- The adjoint is an involution. -/
theorem starL_starL (a : V L) : starL (starL a) = a := by
  induction a using WordCalc.induction_wd with
  | zero => rw [starL_zero, starL_zero]
  | add f g hf hg => rw [starL_add, starL_add, hf, hg]
  | smul_wd c w =>
    rw [starL_smul_wd, starL_smul_wd, starWord_starWord_eq, Complex.conj_conj]

/-- The adjoint of a typed combination is typed the other way. -/
theorem starL_mem_hom {p q : ℕ} {a : V L} (ha : a ∈ Hom p q) : starL a ∈ Hom q p := by
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [starL_wd]
    exact wd_mem_hom hw.star
  | zero => rw [starL_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [starL_add]; exact add_mem hx hy
  | smul c x _ hx => rw [starL_smul]; exact Submodule.smul_mem _ _ hx

/-- Reflection commutes with the move to the right. -/
theorem starWord_map_shift (d : ℕ) (w : List (Slice L)) :
    starWord (w.map (Slice.shift d)) = (starWord w).map (Slice.shift d) := by
  have h : ∀ g : Slice L, (g.shift d).star = g.star.shift d := by
    rintro ⟨i, c | x⟩ <;> rfl
  rw [starWord, starWord, List.map_map, List.map_reverse, List.map_map]
  congr 2
  funext g
  exact h g

/-- The adjoint commutes with the move to the right. -/
theorem starL_shiftL (d : ℕ) (a : V L) : starL (shiftL d a) = shiftL d (starL a) := by
  induction a using WordCalc.induction_wd with
  | zero => rw [map_zero, starL_zero, map_zero]
  | add f g hf hg => rw [map_add, starL_add, hf, hg, starL_add, map_add]
  | smul_wd c w =>
    rw [map_smul, shiftL_wd, starL_smul_wd, starL_smul_wd, map_smul, shiftL_wd,
      starWord_map_shift]

end Star


/-! ### The cut and the terms of the product -/

open Classical in
/-- The cut on a list of slices. -/
theorem cut_wd (i : ℕ) (w : List (Slice L)) :
    cut i (WordCalc.wd w : V L) = if IsGJS w ∧ i ≤ deg w then WordCalc.wd w else 0 :=
  ofWords_wd _ _

/-- The term of the left multiplication on a box with enough top points. -/
theorem lmulTerm_wd {i : ℕ} (x : List (Slice L)) {w : List (Slice L)} (hw : IsGJS w)
    (hi : i ≤ deg w) : lmulTerm i x (WordCalc.wd w : V L) = WordCalc.wd (mulW i x w) := by
  rw [lmulTerm, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, cut_wd,
    if_pos ⟨hw, hi⟩, shiftL_wd, LinearMap.mulRight_apply, LinearMap.mulLeft_apply, mulW,
    WordCalc.wd_append, WordCalc.wd_append, mul_assoc]

/-- The term of the left multiplication kills the lists that are not boxes with enough top
points. -/
theorem lmulTerm_wd_of_not {i : ℕ} (x : List (Slice L)) {w : List (Slice L)}
    (hw : ¬ (IsGJS w ∧ i ≤ deg w)) : lmulTerm i x (WordCalc.wd w : V L) = 0 := by
  rw [lmulTerm, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, cut_wd,
    if_neg hw, map_zero, map_zero, map_zero]

/-- The left multiplication by a box on a box: the sum of the terms of the product. -/
theorem lmul_wd (x : List (Slice L)) {w : List (Slice L)} (hw : IsGJS w) :
    lmul x (WordCalc.wd w : V L) =
      ∑ i ∈ Finset.range (min (deg x) (deg w) + 1), WordCalc.wd (mulW i x w) := by
  rw [lmul, LinearMap.sum_apply]
  have hsub : Finset.range (min (deg x) (deg w) + 1) ⊆ Finset.range (deg x + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact lmulTerm_wd x hw (by omega)
  · intro i hi hi'
    rw [Finset.mem_range] at hi hi'
    exact lmulTerm_wd_of_not x fun h => hi' (by have := h.2; omega)

end PlanarAlgebraB.GJS
