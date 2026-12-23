import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Prod.Lex
import Mathlib.Tactic.Group

/-!
# Frames of an interval

A *frame* is what the retraction of the interval complex onto the dual Salvetti complex needs from
the geometry of an affine Coxeter element `w`: the length, an integer index on the vertical atoms
that the conjugation by `w` shifts by the size of the window, and the unique increasing
factorisation below `w` for the order that puts the positive indices first, then the other atoms,
then the indices at most zero.

* `GarsideBaxter.Retraction.Frame`: frames.
* `GarsideBaxter.Retraction.Frame.Le`: the prefix order of the length.
* `GarsideBaxter.Retraction.Frame.factors`: the increasing factorisation.
* `GarsideBaxter.Retraction.Frame.Near`: the elements above an atom of the window.
* `GarsideBaxter.Retraction.Frame.Late`: the elements above an atom of index at most zero.
-/

namespace GarsideBaxter.Retraction

variable {W : Type*}

/-- The key of an atom with index `i` and tie breaker `t`: positive indices come first, then no
index, then the indices at most zero. -/
def atomKey (index : W → Option ℤ) (tie : W → ℤ) (r : W) : ℤ ×ₗ ℤ :=
  toLex <| match index r with
    | some n => (if 0 < n then 0 else 2, n)
    | none => (1, tie r)

/-- A factorisation of `x` in `len x` atoms. -/
def IsFactorisation [Monoid W] (len : W → ℕ) (x : W) (l : List W) : Prop :=
  l.prod = x ∧ (∀ r ∈ l, len r = 1) ∧ l.length = len x

/-- A length, an indexed set of vertical atoms and an element whose interval has increasing
factorisations. -/
structure Frame (W : Type*) [Group W] where
  /-- The top of the interval. -/
  w : W
  /-- The length. -/
  len : W → ℕ
  /-- The size of the window. -/
  window : ℕ
  /-- The index of a vertical atom. -/
  index : W → Option ℤ
  /-- The tie breaker among the atoms without index. -/
  tie : W → ℤ
  window_pos : 0 < window
  len_one : len 1 = 0
  eq_one_of_len : ∀ x, len x = 0 → x = 1
  len_mul_le : ∀ x y, len (x * y) ≤ len x + len y
  len_conj : ∀ a x, len (a * x * a⁻¹) = len x
  key_injective : ∀ r r', len r = 1 → len r' = 1 → len r + len (r⁻¹ * w) = len w →
    len r' + len (r'⁻¹ * w) = len w → atomKey index tie r = atomKey index tie r' → r = r'
  index_conj : ∀ r, len r = 1 → len r + len (r⁻¹ * w) = len w →
    index (w⁻¹ * r * w) = (index r).map (· - (window : ℤ))
  exists_increasing : ∀ x, len x + len (x⁻¹ * w) = len w → ∃ l, IsFactorisation len x l ∧
    l.Pairwise fun a b => atomKey index tie a < atomKey index tie b
  increasing_unique : ∀ x l l', len x + len (x⁻¹ * w) = len w → IsFactorisation len x l →
    IsFactorisation len x l' → (l.Pairwise fun a b => atomKey index tie a < atomKey index tie b) →
    (l'.Pairwise fun a b => atomKey index tie a < atomKey index tie b) → l = l'
  head_le : ∀ x g l r, len x + len (x⁻¹ * w) = len w → IsFactorisation len x (g :: l) →
    ((g :: l).Pairwise fun a b => atomKey index tie a < atomKey index tie b) → len r = 1 →
    len r + len (r⁻¹ * x) = len x → atomKey index tie g ≤ atomKey index tie r
  le_last : ∀ x g l r, len x + len (x⁻¹ * w) = len w → IsFactorisation len x (l ++ [g]) →
    ((l ++ [g]).Pairwise fun a b => atomKey index tie a < atomKey index tie b) → len r = 1 →
    len r + len (r⁻¹ * x) = len x → atomKey index tie r ≤ atomKey index tie g
  exists_index : ∀ l, IsFactorisation len w l → ∃ r ∈ l, (index r).isSome

namespace Frame

variable [Group W] (F : Frame W)

/-- The key of an atom. -/
def key (r : W) : ℤ ×ₗ ℤ := atomKey F.index F.tie r

/-- The prefix order of the length. -/
def Le (x y : W) : Prop := F.len x + F.len (x⁻¹ * y) = F.len y

/-- The right conjugation by the top. -/
def shift : W ≃* W := MulAut.conj F.w⁻¹

/-- The shift is the right conjugation. -/
theorem shift_apply (x : W) : F.shift x = F.w⁻¹ * x * F.w := by simp [shift]

/-- The inverse shift is the left conjugation. -/
theorem shift_symm_apply (x : W) : F.shift.symm x = F.w * x * F.w⁻¹ := by simp [shift]

/-- The shift keeps the length. -/
theorem len_shift (x : W) : F.len (F.shift x) = F.len x := by
  simpa [shift_apply] using F.len_conj F.w⁻¹ x

/-- The length of a product is at most the sum of the lengths. -/
theorem len_prod_le (l : List W) : F.len l.prod ≤ (l.map F.len).sum := by
  induction l with
  | nil => simp [F.len_one]
  | cons a l ih =>
    refine (F.len_mul_le a l.prod).trans ?_
    simpa using ih

/-- The inverse shift keeps the length. -/
theorem len_shift_symm (x : W) : F.len (F.shift.symm x) = F.len x := by
  simpa [shift_symm_apply] using F.len_conj F.w x

/-- The top is fixed by the shift. -/
theorem shift_w : F.shift F.w = F.w := by simp [shift_apply]

/-- Everything is above one. -/
theorem one_le (x : W) : F.Le 1 x := by simp [Le, F.len_one]

/-- The prefix order is reflexive. -/
theorem le_refl (x : W) : F.Le x x := by simp [Le, F.len_one]

/-- The prefix order is transitive. -/
theorem Le.trans {F : Frame W} {x y z : W} (h : F.Le x y) (h' : F.Le y z) : F.Le x z := by
  have h1 := F.len_mul_le x (x⁻¹ * z)
  have h2 := F.len_mul_le (x⁻¹ * y) (y⁻¹ * z)
  rw [mul_inv_cancel_left] at h1
  rw [mul_assoc, mul_inv_cancel_left] at h2
  unfold Le at *
  omega

/-- A prefix of the same element from the right. -/
theorem le_iff_right {x y : W} : F.Le x y ↔ F.len (y * x⁻¹) + F.len x = F.len y := by
  have h : F.len (y * x⁻¹) = F.len (x⁻¹ * y) := by
    rw [← F.len_conj x (x⁻¹ * y), mul_inv_cancel_left]
  rw [Le, h, add_comm]

/-- The shift keeps the order. -/
theorem le_shift_iff {x y : W} : F.Le (F.shift x) (F.shift y) ↔ F.Le x y := by
  simp only [Le, ← map_inv, ← map_mul, len_shift]

/-- The interval below the top is closed under the shift. -/
theorem shift_le_w_iff {x : W} : F.Le (F.shift x) F.w ↔ F.Le x F.w := by
  conv_lhs => rw [← F.shift_w]
  exact F.le_shift_iff

/-- The interval below the top is closed under the inverse shift. -/
theorem shift_symm_le_w {x : W} (h : F.Le x F.w) : F.Le (F.shift.symm x) F.w := by
  rwa [← shift_le_w_iff, MulEquiv.apply_symm_apply]

open Classical in
/-- The increasing factorisation of an element of the interval. -/
noncomputable def factors (x : W) : List W :=
  if h : F.Le x F.w then (F.exists_increasing x h).choose else []

/-- The first atom of the increasing factorisation. -/
noncomputable def first (x : W) : W := (F.factors x).headD 1

section Factors

variable {x y : W}

/-- The increasing factorisation is one. -/
theorem factors_spec (hx : F.Le x F.w) : IsFactorisation F.len x (F.factors x) ∧
    (F.factors x).Pairwise fun a b => F.key a < F.key b := by
  rw [factors, dif_pos hx]
  exact (F.exists_increasing x hx).choose_spec

/-- An increasing factorisation is the increasing factorisation. -/
theorem factors_eq (hx : F.Le x F.w) {l : List W} (hl : IsFactorisation F.len x l)
    (hs : l.Pairwise fun a b => F.key a < F.key b) : F.factors x = l :=
  F.increasing_unique x _ l hx (F.factors_spec hx).1 hl (F.factors_spec hx).2 hs

/-- The increasing factorisation of an atom. -/
theorem factors_atom (hx : F.Le x F.w) (h : F.len x = 1) : F.factors x = [x] :=
  F.factors_eq hx ⟨by simp, by simp [h], by simp [h]⟩ (List.pairwise_singleton _ _)

/-- Other elements have a nonempty increasing factorisation. -/
theorem factors_ne_nil (hx : F.Le x F.w) (h : x ≠ 1) : F.factors x ≠ [] := fun h' => by
  have := (F.factors_spec hx).1.1
  rw [h'] at this
  exact h this.symm

/-- The increasing factorisation starts with its first atom. -/
theorem factors_eq_cons (hx : F.Le x F.w) (h : x ≠ 1) :
    ∃ l, F.factors x = F.first x :: l := by
  obtain ⟨g, l, e⟩ := List.exists_cons_of_ne_nil (F.factors_ne_nil hx h)
  exact ⟨l, by simp [first, e]⟩

/-- The first atom is one of the smallest. -/
theorem key_first_le (hx : F.Le x F.w) {r : W} (hr : F.len r = 1) (hrx : F.Le r x) :
    F.key (F.first x) ≤ F.key r := by
  have h : x ≠ 1 := by
    rintro rfl
    simp [Le, F.len_one, hr] at hrx
  obtain ⟨l, e⟩ := F.factors_eq_cons hx h
  obtain ⟨hl, hs⟩ := e ▸ F.factors_spec hx
  exact F.head_le x _ l r hx hl hs hr hrx

/-- The first atom is an atom below the element. -/
theorem first_spec (hx : F.Le x F.w) (h : x ≠ 1) :
    F.len (F.first x) = 1 ∧ F.Le (F.first x) x := by
  obtain ⟨l, e⟩ := F.factors_eq_cons hx h
  obtain ⟨⟨hp, ha, hn⟩, -⟩ := e ▸ F.factors_spec hx
  refine ⟨ha _ (by simp), ?_⟩
  have hle := F.len_prod_le l
  rw [List.map_congr_left (g := fun _ => 1) fun r hr => ha r (List.mem_cons_of_mem _ hr)] at hle
  simp at hle
  have h1 := F.len_mul_le (F.first x) ((F.first x)⁻¹ * x)
  rw [mul_inv_cancel_left] at h1
  have h2 : (F.first x)⁻¹ * x = l.prod := by
    rw [inv_mul_eq_iff_eq_mul, ← List.prod_cons]
    exact hp.symm
  simp only [List.length_cons] at hn
  have := ha (F.first x) (by simp)
  unfold Le
  rw [h2] at h1 ⊢
  omega

/-- The atoms below an element lie below some atom of its increasing factorisation. -/
theorem exists_key_le (hx : F.Le x F.w) {r : W} (hr : F.len r = 1) (hrx : F.Le r x) :
    ∃ g ∈ F.factors x, F.key r ≤ F.key g := by
  have h : x ≠ 1 := by
    rintro rfl
    simp [Le, F.len_one, hr] at hrx
  obtain ⟨l, g, e⟩ : ∃ l g, F.factors x = l ++ [g] :=
    ⟨_, _, (List.dropLast_concat_getLast (F.factors_ne_nil hx h)).symm⟩
  obtain ⟨hl, hs⟩ := e ▸ F.factors_spec hx
  exact ⟨g, by simp [e], F.le_last x g l r hx hl hs hr hrx⟩

end Factors

/-- Some atom of index `n` lies below the element. -/
def HasIndex (x : W) (n : ℤ) : Prop := ∃ r, F.len r = 1 ∧ F.Le r x ∧ F.index r = some n

/-- Some atom of the window lies below the element. -/
def Near (x : W) : Prop := ∃ n, F.HasIndex x n ∧ 0 < n ∧ n ≤ (F.window : ℤ)

/-- Some atom of index at most zero lies below the element. -/
def Late (x : W) : Prop := ∃ n, F.HasIndex x n ∧ n ≤ 0

/-- A larger element has more indices. -/
theorem HasIndex.mono {F : Frame W} {x y : W} {n : ℤ} (h : F.HasIndex x n) (hxy : F.Le x y) :
    F.HasIndex y n :=
  let ⟨r, h1, h2, h3⟩ := h; ⟨r, h1, h2.trans hxy, h3⟩

/-- The shift lowers the indices by the size of the window. -/
theorem hasIndex_shift {x : W} (hx : F.Le x F.w) {n : ℤ} :
    F.HasIndex (F.shift x) n ↔ F.HasIndex x (n + F.window) := by
  constructor
  · rintro ⟨r, hr, hle, hn⟩
    have hle' : F.Le (F.shift.symm r) x := by
      rwa [← le_shift_iff, MulEquiv.apply_symm_apply]
    refine ⟨F.shift.symm r, by rw [len_shift_symm, hr], hle', ?_⟩
    have h := F.index_conj _ (by rw [len_shift_symm, hr]) (hle'.trans hx)
    rw [← shift_apply, MulEquiv.apply_symm_apply, hn] at h
    obtain ⟨m, hm, hm'⟩ := Option.map_eq_some_iff.1 h.symm
    rw [hm]
    congr 1
    omega
  · rintro ⟨r, hr, hle, hn⟩
    refine ⟨F.shift r, by rw [len_shift, hr], F.le_shift_iff.2 hle, ?_⟩
    rw [shift_apply, F.index_conj r hr (hle.trans hx), hn]
    simp

/-- The inverse shift raises the indices by the size of the window. -/
theorem hasIndex_shift_symm {x : W} (hx : F.Le x F.w) {n : ℤ} :
    F.HasIndex (F.shift.symm x) n ↔ F.HasIndex x (n - F.window) := by
  have h := F.hasIndex_shift (F.shift_symm_le_w hx) (n := n - F.window)
  rw [MulEquiv.apply_symm_apply, sub_add_cancel] at h
  exact h.symm

/-- The key of an atom with an index. -/
theorem key_of_index {r : W} {n : ℤ} (h : F.index r = some n) :
    F.key r = toLex (if 0 < n then 0 else 2, n) := by simp [key, atomKey, h]

/-- The key of an atom without index. -/
theorem key_of_index_none {r : W} (h : F.index r = none) :
    F.key r = toLex (1, F.tie r) := by simp [key, atomKey, h]

/-- The keys of the window. -/
theorem key_le_window_iff {r : W} : F.key r ≤ toLex (0, (F.window : ℤ)) ↔
    ∃ n, F.index r = some n ∧ 0 < n ∧ n ≤ (F.window : ℤ) := by
  rcases hi : F.index r with _ | n
  · simp [F.key_of_index_none hi, Prod.Lex.toLex_le_toLex]
  · by_cases h0 : 0 < n <;> simp [F.key_of_index hi, h0, Prod.Lex.toLex_le_toLex]

/-- Being near is a bound on the key of the first atom. -/
theorem near_iff {x : W} (hx : F.Le x F.w) (h : x ≠ 1) :
    F.Near x ↔ F.key (F.first x) ≤ toLex (0, (F.window : ℤ)) := by
  constructor
  · rintro ⟨n, ⟨r, hr, hle, hn⟩, h0, hN⟩
    refine (F.key_first_le hx hr hle).trans ?_
    rw [F.key_of_index hn, if_pos h0, Prod.Lex.toLex_le_toLex]
    exact Or.inr ⟨rfl, hN⟩
  · intro hk
    obtain ⟨h1, h2⟩ := F.first_spec hx h
    obtain ⟨n, hi, hn⟩ := F.key_le_window_iff.1 hk
    exact ⟨n, ⟨_, h1, h2, hi⟩, hn⟩

/-- An atom has index at most zero exactly when its key is in the last class. -/
theorem two_le_key_iff {r : W} :
    2 ≤ (ofLex (F.key r)).1 ↔ ∃ n, F.index r = some n ∧ n ≤ 0 := by
  rcases hi : F.index r with _ | n
  · simp [F.key_of_index_none hi]
  · rw [F.key_of_index hi]
    by_cases h0 : 0 < n <;> simp [h0, not_lt.1]

/-- Classes grow with keys. -/
theorem class_mono {r r' : W} (h : F.key r ≤ F.key r') :
    (ofLex (F.key r)).1 ≤ (ofLex (F.key r')).1 :=
  (Prod.Lex.le_iff.1 h).elim le_of_lt fun h => h.1.le

/-- Nothing is near the identity. -/
theorem not_near_one : ¬F.Near 1 := by
  rintro ⟨n, ⟨r, hr, hle, -⟩, -⟩
  simp [Le, F.len_one, hr] at hle

end Frame

end GarsideBaxter.Retraction
