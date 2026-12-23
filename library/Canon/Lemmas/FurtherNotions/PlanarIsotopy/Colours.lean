/-
Colourings of the gaps and of the strands of a list of slices.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.SliceMoves

/-!
# Colourings of a list of slices

A list of slices cuts the plane into regions and contains strings. A colouring of the regions gives
a colour to every gap between neighbouring strands, at every level between two slices, and to every
boundary interval of every disc; a colouring of the strings does the same for the strands and for
the marked points. Both are treated at once: the places are the gaps for `ε = 0` and the strands for
`ε = 1`.

## Main definitions

* `FurtherNotions.PlanarIsotopy.SliceCol`: the colours below and above one slice fit together.
* `FurtherNotions.PlanarIsotopy.Col`: the colours below and above a list of slices fit together.
-/

open ShadedPlanar

namespace FurtherNotions.PlanarIsotopy

variable {ι : Type} {X : ι → Colour} {C C' : Type*} {ε : ℕ}

/-- The condition on the colours `x` below and `y` above a slice, counted from its position. -/
def inner (ε : ℕ) (X : ι → Colour) (d : ι → ℕ → C) : Slice ι → (ℕ → C) → (ℕ → C) → Prop
  | .min _, _, y => y 0 = y (2 - ε)
  | .max _, x, _ => x 0 = x (2 - ε)
  | .disc _ i, _, y => ∀ k, k + ε ≤ 2 * (X i).2 → y k = d i (k % (2 * (X i).2))

/-- The condition on the colours does not depend on the position of the slice. -/
@[simp]
theorem inner_setPos (d : ι → ℕ → C) (g : Slice ι) (q : ℕ) :
    inner ε X d (g.setPos q) = inner ε X d g := by
  cases g <;> rfl

/-- The condition on the colours is the same for a shifted slice. -/
@[simp]
theorem inner_shift (d : ι → ℕ → C) (g : Slice ι) (p : ℕ) :
    inner ε X d (g.shift p) = inner ε X d g :=
  inner_setPos _ _ _

/-- The condition at a slice only depends on the colours of its own places. -/
theorem inner_congr (hε : ε ≤ 1) {d : ι → ℕ → C} {g : Slice ι} {x x' y y' : ℕ → C}
    (hx : ∀ k, k + ε ≤ g.inp → x' k = x k) (hy : ∀ k, k + ε ≤ g.out X → y' k = y k)
    (h : inner ε X d g x y) : inner ε X d g x' y' := by
  cases g with
  | min p =>
    have h' : y 0 = y (2 - ε) := h
    have h₀ : 0 + ε ≤ 2 := by omega
    have h₂ : 2 - ε + ε ≤ 2 := by omega
    exact (hy 0 h₀).trans (h'.trans (hy _ h₂).symm)
  | max p =>
    have h' : x 0 = x (2 - ε) := h
    have h₀ : 0 + ε ≤ 2 := by omega
    have h₂ : 2 - ε + ε ≤ 2 := by omega
    exact (hx 0 h₀).trans (h'.trans (hx _ h₂).symm)
  | disc p i => exact fun k hk => (hy k hk).trans (h k hk)

/-- The colours `c` of the places below the slice `g` and `c'` of the places above it fit together,
when the boundary intervals, or the marked points, of the disc `i` have the colours `d i`. -/
def SliceCol (ε : ℕ) (X : ι → Colour) (d : ι → ℕ → C) (g : Slice ι) (c c' : ℕ → C) : Prop :=
  (∀ t, t + ε ≤ g.pos → c' t = c t) ∧ (∀ t, g.pos ≤ t → c' (t + g.out X) = c (t + g.inp)) ∧
    inner ε X d g (fun k => c (g.pos + k)) fun k => c' (g.pos + k)

/-- The colours `c` of the places below the list `w` of slices and `c'` of the places above it
belong to a colouring of all levels. -/
def Col (ε : ℕ) (X : ι → Colour) (d : ι → ℕ → C) : List (Slice ι) → (ℕ → C) → (ℕ → C) → Prop
  | [], c, c' => c = c'
  | g :: w, c, c' => ∃ c₁, SliceCol ε X d g c c₁ ∧ Col ε X d w c₁ c'

/-- The colours below and above a composite list fit together exactly when both parts admit common
colours in between. -/
theorem col_append {d : ι → ℕ → C} {u v : List (Slice ι)} {c c' : ℕ → C} :
    Col ε X d (u ++ v) c c' ↔ ∃ c₁, Col ε X d u c c₁ ∧ Col ε X d v c₁ c' := by
  induction u generalizing c with
  | nil => exact ⟨fun h => ⟨c, rfl, h⟩, fun ⟨_, h, h'⟩ => h ▸ h'⟩
  | cons g u ih =>
    simp only [List.cons_append, Col, ih]
    exact ⟨fun ⟨c₁, h, c₂, h₁, h₂⟩ => ⟨c₂, ⟨c₁, h, h₁⟩, h₂⟩,
      fun ⟨c₂, ⟨c₁, h, h₁⟩, h₂⟩ => ⟨c₁, h, c₂, h₁, h₂⟩⟩

/-- For a list with a single slice the condition is that of the slice. -/
theorem col_singleton {d : ι → ℕ → C} {g : Slice ι} {c c' : ℕ → C} :
    Col ε X d [g] c c' ↔ SliceCol ε X d g c c' :=
  ⟨fun ⟨_, h, h'⟩ => h' ▸ h, fun h => ⟨c', h, rfl⟩⟩

/-- Colourings may be combined place by place. -/
theorem SliceCol.comp {K : Type*} (F : (K → C) → C') {d : K → ι → ℕ → C} {g : Slice ι}
    {c c' : K → ℕ → C} (h : ∀ k, SliceCol ε X (d k) g (c k) (c' k)) :
    SliceCol ε X (fun i m => F fun k => d k i m) g (fun t => F fun k => c k t)
      fun t => F fun k => c' k t := by
  refine ⟨fun t ht => congrArg F (funext fun k => (h k).1 t ht),
    fun t ht => congrArg F (funext fun k => (h k).2.1 t ht), ?_⟩
  have h' := fun k => (h k).2.2
  cases g with
  | min p => exact congrArg F (funext fun k => h' k)
  | max p => exact congrArg F (funext fun k => h' k)
  | disc p i => exact fun m hm => congrArg F (funext fun k => h' k m hm)

/-- Colourings may be combined place by place. -/
theorem Col.comp {K : Type*} (F : (K → C) → C') {d : K → ι → ℕ → C} {w : List (Slice ι)}
    {c c' : K → ℕ → C} (h : ∀ k, Col ε X (d k) w (c k) (c' k)) :
    Col ε X (fun i m => F fun k => d k i m) w (fun t => F fun k => c k t)
      fun t => F fun k => c' k t := by
  induction w generalizing c with
  | nil => exact funext fun t => congrArg F (funext fun k => congrFun (h k) t)
  | cons g w ih =>
    choose c₁ h₁ h₂ using h
    exact ⟨_, SliceCol.comp F h₁, ih h₂⟩

/-- The colours at a slice moved `p` strands to the right. -/
theorem sliceCol_shift (hε : ε ≤ 1) {d : ι → ℕ → C} {g : Slice ι} {p : ℕ} {c c' : ℕ → C} :
    SliceCol ε X d (g.shift p) c c' ↔ (∀ t, t + ε ≤ p → c' t = c t) ∧
      SliceCol ε X d g (fun k => c (p + k)) fun k => c' (p + k) := by
  simp only [SliceCol, pos_shift, inp_shift, out_shift, inner_shift, Nat.add_assoc]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨fun t ht => h₁ t (by omega), fun t ht => h₁ _ (by omega),
      fun t ht => by simpa only [Nat.add_assoc] using h₂ (p + t) (by omega), h₃⟩
  · rintro ⟨h₀, h₁, h₂, h₃⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_, h₃⟩
    · by_cases h : t < p
      · exact h₀ t (by omega)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
        exact h₁ k (by omega)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show p ≤ t by omega)
      simpa only [Nat.add_assoc] using h₂ k (by omega)

/-- The colours at a list of slices moved `p` strands to the right. -/
theorem col_sh (hε : ε ≤ 1) {d : ι → ℕ → C} {w : List (Slice ι)} {p : ℕ} {c c' : ℕ → C} :
    Col ε X d (sh p w) c c' ↔ (∀ t, t + ε ≤ p → c' t = c t) ∧
      Col ε X d w (fun k => c (p + k)) fun k => c' (p + k) := by
  induction w generalizing c with
  | nil =>
    refine ⟨fun h => ?_, fun ⟨h₁, h₂⟩ => funext fun t => ?_⟩
    · cases (h : c = c')
      exact ⟨fun _ _ => rfl, rfl⟩
    · by_cases h : t < p
      · exact (h₁ t (by omega)).symm
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 h)
        exact congrFun h₂ k
  | cons g w ih =>
    constructor
    · rintro ⟨c₁, h₁, h₂⟩
      obtain ⟨h₃, h₄⟩ := (sliceCol_shift hε).1 h₁
      obtain ⟨h₅, h₆⟩ := ih.1 h₂
      exact ⟨fun t ht => (h₅ t ht).trans (h₃ t ht), _, h₄, h₆⟩
    · rintro ⟨h₀, x, h₁, h₂⟩
      have e : (fun k => if p + k < p then c (p + k) else x (p + k - p)) = x :=
        funext fun k => by rw [if_neg (by omega), Nat.add_sub_cancel_left]
      have e' : ∀ t, t + ε ≤ p → (if t < p then c t else x (t - p)) = c t := fun t ht => by
        by_cases h : t < p
        · exact if_pos h
        · obtain rfl : t = p := by omega
          rw [if_neg h, Nat.sub_self]
          exact h₁.1 0 (by omega)
      refine ⟨fun t => if t < p then c t else x (t - p), (sliceCol_shift hε).2 ⟨e', ?_⟩,
        ih.2 ⟨fun t ht => (h₀ t ht).trans (e' t ht).symm, ?_⟩⟩
      · rwa [e]
      · rwa [e]

/-- On the right of a list of slices the colours are carried along. -/
theorem Col.right {d : ι → ℕ → C} {w : List (Slice ι)} {a b : ℕ} (hw : Runs X a w b)
    {c c' : ℕ → C} (h : Col ε X d w c c') (t : ℕ) : c' (b + t) = c (a + t) := by
  induction w generalizing a c with
  | nil => cases hw; cases (h : c = c'); rfl
  | cons g w ih =>
    obtain ⟨h₁, h₂⟩ := hw
    obtain ⟨c₁, h₃, h₄⟩ := h
    have := h₃.2.1 (a - g.inp + t) (by omega)
    rw [ih h₂ h₄, show a - g.inp + g.out X + t = a - g.inp + t + g.out X by omega, this,
      show a - g.inp + t + g.inp = a + t by omega]

/-- Exchanging the heights of two slices does not change which colours fit together. -/
theorem col_exchange (hε : ε ≤ 1) {d : ι → ℕ → C} {l l' : List (Slice ι)} (h : Exchange X l l')
    {c c' : ℕ → C} : Col ε X d l c c' ↔ Col ε X d l' c c' := by
  obtain ⟨g, k, δ, rfl, rfl⟩ := h
  simp only [Col, exists_eq_right]
  simp only [SliceCol, pos_setPos, inp_setPos, out_setPos, inner_setPos]
  generalize hq : g.pos + g.out X + δ = q
  generalize hq' : g.pos + g.inp + δ = q'
  constructor
  · rintro ⟨c₁, ⟨g₁, g₂, g₃⟩, k₁, k₂, k₃⟩
    have e₁ : ∀ j, c₁ (q + j) = c (q' + j) := fun j => by
      rw [show q + j = g.pos + δ + j + g.out X by omega,
        show q' + j = g.pos + δ + j + g.inp by omega]
      exact g₂ _ (by omega)
    obtain ⟨c₂, h₁, h₂⟩ : ∃ c₂ : ℕ → C, (∀ t, t < q' → c₂ t = c t) ∧
        ∀ j, c₂ (q' + j) = c' (q + j) :=
      ⟨fun t => if t < q' then c t else c' (q + (t - q')), fun t ht => if_pos ht, fun j => by
        simp⟩
    have e₂ : ∀ t, t + ε ≤ q' → c₂ t = c t := fun t ht => by
      rcases Nat.lt_or_ge t q' with h | h
      · exact h₁ t h
      · obtain rfl : t = q' := by omega
        exact (h₂ 0).trans ((k₁ _ (by omega)).trans (e₁ 0))
    refine ⟨c₂, ⟨e₂, fun t ht => ?_, ?_⟩, fun t ht => ?_, fun t ht => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [Nat.add_assoc, h₂, ← Nat.add_assoc, k₂ _ (by omega), Nat.add_assoc, e₁, Nat.add_assoc]
    · simp only [h₂, ← e₁]
      exact k₃
    · rw [k₁ t (by omega), g₁ t ht, e₂ t (by omega)]
    · by_cases h : t + g.inp + ε ≤ q'
      · rw [e₂ _ h, k₁ _ (by omega), g₂ t ht]
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show q' ≤ t + g.inp by omega)
        rw [hj, h₂, show t + g.out X = q + j by omega]
    · exact inner_congr hε (fun k hk => e₂ _ (by omega)) (fun k hk => k₁ _ (by omega)) g₃
  · rintro ⟨c₂, ⟨k₁, k₂, k₃⟩, g₁, g₂, g₃⟩
    have e₁ : ∀ j, c' (q + j) = c₂ (q' + j) := fun j => by
      rw [show q + j = g.pos + δ + j + g.out X by omega,
        show q' + j = g.pos + δ + j + g.inp by omega]
      exact g₂ _ (by omega)
    obtain ⟨c₁, h₁, h₂⟩ : ∃ c₁ : ℕ → C, (∀ t, t < q → c₁ t = c' t) ∧ ∀ j, c₁ (q + j) = c (q' + j) :=
      ⟨fun t => if t < q then c' t else c (q' + (t - q)), fun t ht => if_pos ht, fun j => by
        simp⟩
    have e₂ : ∀ t, t + ε ≤ q → c₁ t = c' t := fun t ht => by
      rcases Nat.lt_or_ge t q with h | h
      · exact h₁ t h
      · obtain rfl : t = q := by omega
        exact (h₂ 0).trans ((k₁ _ (by omega)).symm.trans (e₁ 0).symm)
    refine ⟨c₁, ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩, fun t ht => (e₂ t ht).symm,
      fun t ht => ?_, ?_⟩
    · rw [e₂ t (by omega), g₁ t ht, k₁ t (by omega)]
    · by_cases h : t + g.out X + ε ≤ q
      · rw [e₂ _ h, g₂ t ht, k₁ _ (by omega)]
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show q ≤ t + g.out X by omega)
        rw [hj, h₂, show t + g.inp = q' + j by omega]
    · exact inner_congr hε (fun k hk => (k₁ _ (by omega)).symm) (fun k hk => e₂ _ (by omega)) g₃
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [Nat.add_assoc, e₁, ← Nat.add_assoc, k₂ _ (by omega), Nat.add_assoc, Nat.add_assoc, h₂]
    · simp only [h₂, e₁]
      exact k₃

/-- Exchanges of heights do not change which colours fit together. -/
theorem Swap.col (hε : ε ≤ 1) {w w' : List (Slice ι)} (h : Swap X w w') (d : ι → ℕ → C)
    (c c' : ℕ → C) : Col ε X d w c c' ↔ Col ε X d w' c c' := by
  induction h generalizing c c' with
  | rel x y h =>
    obtain ⟨u, v, l, l', rfl, rfl, h⟩ := h
    simp only [col_append, col_exchange hε h]
  | refl x => rfl
  | symm x y _ ih => exact (ih c c').symm
  | trans x y z _ _ ih₁ ih₂ => exact (ih₁ c c').trans (ih₂ c c')

/-- A zigzag carries the colours along. -/
theorem col_zigzag (hε : ε ≤ 1) {d : ι → ℕ → C} {l : List (Slice ι)} (h : Zigzag l)
    {c c' : ℕ → C} : Col ε X d l c c' ↔ c = c' := by
  obtain ⟨p, rfl | rfl⟩ := h
  all_goals
    simp only [Col, exists_eq_right]
    constructor
    · rintro ⟨c₁, ⟨g₁, g₂, g₃⟩, k₁, k₂, k₃⟩
      simp only [Slice.pos, Slice.inp, Slice.out, inner, Nat.add_zero] at g₁ g₂ g₃ k₁ k₂ k₃
      funext t
      by_cases h₁ : t + ε ≤ p
      · rw [k₁ t (by omega), g₁ t (by omega)]
      by_cases h₂ : p + 1 ≤ t
      · rw [k₂ t (by omega), g₂ t (by omega)]
      obtain rfl : t = p := by omega
      obtain rfl : ε = 1 := by omega
      first
        | rw [k₁ t (by omega), g₃, k₃, ← g₂ t (by omega)]
        | rw [k₂ t (by omega), ← g₃, ← k₃, g₁ t (by omega)]
    · rintro rfl
      obtain ⟨c₁, h₁, h₂, h₃⟩ : ∃ c₁ : ℕ → C, (∀ t ≤ p, c₁ t = c t) ∧ c₁ (p + 1) = c (p + 1 - ε) ∧
          ∀ t, p ≤ t → c₁ (t + 2) = c t :=
        ⟨fun t => if t ≤ p then c t else if t = p + 1 then c (p + 1 - ε) else c (t - 2),
          fun t ht => if_pos ht, by simp, fun t ht => by
            simp only [if_neg (show ¬ t + 2 ≤ p by omega), if_neg (show ¬ t + 2 = p + 1 by omega),
              Nat.add_sub_cancel]⟩
      have h₄ : ∀ t, t + ε ≤ p + 1 → c₁ t = c t := fun t ht => by
        by_cases h : t ≤ p
        · exact h₁ t h
        · obtain rfl : t = p + 1 := by omega
          rw [h₂, show p + 1 - ε = p + 1 by omega]
      have h₅ : c₁ p = c₁ (p + (2 - ε)) ∧ c₁ (p + 1) = c₁ (p + 1 + (2 - ε)) := by
        obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
        · exact ⟨(h₁ p le_rfl).trans (h₃ p le_rfl).symm, h₂.trans (h₃ (p + 1) (by omega)).symm⟩
        · exact ⟨(h₁ p le_rfl).trans h₂.symm, h₂.trans (h₃ p le_rfl).symm⟩
      first
        | exact ⟨c₁, ⟨fun t ht => h₁ t (Nat.le_of_add_right_le ht), h₃, h₅.1⟩,
            fun t ht => (h₄ t ht).symm, fun t ht => (h₃ t (Nat.le_of_succ_le ht)).symm, h₅.2⟩
        | exact ⟨c₁, ⟨h₄, fun t ht => h₃ t (Nat.le_of_succ_le ht), h₅.2⟩,
            fun t ht => (h₁ t (Nat.le_of_add_right_le ht)).symm, fun t ht => (h₃ t ht).symm, h₅.1⟩

/-- The condition for a maximum is the condition for a minimum, read downwards. -/
theorem sliceCol_max {d : ι → ℕ → C} {p : ℕ} {c c' : ℕ → C} :
    SliceCol ε X d (.max p) c c' ↔ SliceCol ε X d (.min p) c' c :=
  ⟨fun ⟨h₁, h₂, h₃⟩ => ⟨fun t ht => (h₁ t ht).symm, fun t ht => (h₂ t ht).symm, h₃⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨fun t ht => (h₁ t ht).symm, fun t ht => (h₂ t ht).symm, h₃⟩⟩

/-- Nested maxima are nested minima read downwards. -/
theorem col_maxes {d : ι → ℕ → C} {p n : ℕ} {c c' : ℕ → C} :
    Col ε X d (maxes p n) c c' ↔ Col ε X d (mins p n) c' c := by
  induction n generalizing c with
  | zero => exact eq_comm
  | succ n ih =>
    rw [maxes_succ, mins_succ, col_append]
    simp only [Col, ih, sliceCol_max, exists_eq_right]
    exact exists_congr fun _ => and_comm

/-- The colours at nested minima. -/
theorem col_mins (hε : ε ≤ 1) {d : ι → ℕ → C} {p n : ℕ} {c c' : ℕ → C} :
    Col ε X d (mins p n) c c' ↔ (∀ t, t + ε ≤ p → c' t = c t) ∧
      (∀ t, p ≤ t → c' (t + 2 * n) = c t) ∧
      ∀ k, k + ε ≤ 2 * n → c' (p + k) = c' (p + (2 * n - ε - k)) := by
  induction n generalizing c' with
  | zero =>
    simp only [mins_zero, Col, Nat.mul_zero, Nat.add_zero]
    constructor
    · rintro rfl
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun k hk => by simp [show k = 0 by omega]⟩
    · rintro ⟨h₁, h₂, -⟩
      funext t
      by_cases h : p ≤ t
      · exact (h₂ t h).symm
      · exact (h₁ t (by omega)).symm
  | succ n ih =>
    rw [mins_succ, col_append]
    simp only [col_singleton, ih, SliceCol, Slice.pos, Slice.inp, Slice.out, inner, Nat.add_zero]
    constructor
    · rintro ⟨c₁, ⟨h₁, h₂, h₃⟩, k₁, k₂, k₃⟩
      have key : ∀ k, k + ε ≤ n → c' (p + k) = c' (p + (2 * (n + 1) - ε - k)) := fun k hk => by
        rw [k₁ _ (by omega), h₃ k (by omega), ← k₂ _ (by omega)]
        exact congrArg c' (by omega)
      refine ⟨fun t ht => (k₁ t (by omega)).trans (h₁ t ht), fun t ht => ?_, fun k hk => ?_⟩
      · exact (k₂ (t + 2 * n) (by omega)).trans (h₂ t ht)
      · by_cases h : k + ε ≤ n
        · exact key k h
        · by_cases h' : n + 2 ≤ k
          · rw [key (2 * (n + 1) - ε - k) (by omega)]
            exact congrArg c' (by omega)
          · obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
            · exact congrArg c' (by omega)
            · obtain rfl | rfl : k = n ∨ k = n + 1 := by omega
              · exact k₃.trans (congrArg c' (by omega))
              · exact k₃.symm.trans (congrArg c' (by omega))
    · rintro ⟨f₁, f₂, f₃⟩
      obtain ⟨c₁, g₁, g₂⟩ : ∃ c₁ : ℕ → C, (∀ t, t + ε ≤ p + n → c₁ t = c' t) ∧
          ∀ t, ¬ t + ε ≤ p + n → c₁ t = c' (t + 2) :=
        ⟨fun t => if t + ε ≤ p + n then c' t else c' (t + 2), fun t ht => if_pos ht,
          fun t ht => if_neg ht⟩
      refine ⟨c₁, ⟨fun t ht => (g₁ t (by omega)).trans (f₁ t ht), fun t ht => ?_, fun k hk => ?_⟩,
        fun t ht => (g₁ t ht).symm, fun t ht => ?_, ?_⟩
      · by_cases h : t + 2 * n + ε ≤ p + n
        · rw [g₁ _ h, show t + 2 * n = t by omega, f₁ t (by omega)]
        · exact (g₂ _ h).trans (f₂ t ht)
      · by_cases h : k + ε ≤ n
        · rw [g₁ _ (by omega)]
          by_cases h' : n ≤ k
          · rw [g₁ _ (by omega)]
            exact congrArg c' (by omega)
          · rw [g₂ _ (by omega), f₃ k (by omega)]
            exact congrArg c' (by omega)
        · rw [g₂ _ (by omega), g₁ _ (by omega), Nat.add_assoc, f₃ (k + 2) (by omega)]
          exact congrArg c' (by omega)
      · by_cases h : t + ε ≤ p + n
        · obtain rfl : t = p + n := by omega
          rw [g₁ _ h, Nat.add_assoc, f₃ _ (by omega)]
          exact congrArg c' (by omega)
        · exact (g₂ t h).symm
      · rw [f₃ n (by omega)]
        exact congrArg c' (by omega)

/-- The disc `i` with its first `m` marked points led below it to its right side. -/
def turned (m : ℕ) (i : ι) : List (Slice ι) :=
  mins 0 m ++ .disc m i :: maxes 0 m

/-- The colours at a disc whose first `m` marked points are led to its right side. -/
theorem col_turned (hε : ε ≤ 1) {d : ι → ℕ → C} {p m : ℕ} {i : ι} (hm : m ≤ 2 * (X i).2)
    {c c' : ℕ → C} :
    Col ε X d (sh p (turned m i)) c c' ↔ (∀ t, t + ε ≤ p → c' t = c t) ∧
      (∀ t, p ≤ t → c' (t + 2 * (X i).2) = c t) ∧
      ∀ k, k + ε ≤ 2 * (X i).2 → c' (p + k) = d i ((m + k) % (2 * (X i).2)) := by
  have e : sh p (turned m i) = mins p m ++ .disc (p + m) i :: maxes p m := by
    rw [turned, sh_append, sh_cons, sh_mins, sh_maxes]
    rfl
  obtain ⟨F, hF⟩ : ∃ F : ℕ → C, ∀ k, d i (k % (2 * (X i).2)) = F k := ⟨_, fun _ => rfl⟩
  have hF' : ∀ k, F (k + 2 * (X i).2) = F k := fun k => by rw [← hF, ← hF, Nat.add_mod_right]
  simp only [e, col_append, Col, col_maxes, col_mins hε, SliceCol, Slice.pos, Slice.inp, Slice.out,
    inner, Nat.add_zero, hF]
  generalize 2 * (X i).2 = n at *
  constructor
  · rintro ⟨c₁, ⟨a₁, a₂, a₃⟩, c₂, ⟨b₁, b₂, b₃⟩, e₁, e₂, e₃⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun k hk => ?_⟩
    · rw [← e₁ t ht, b₁ t (by omega), a₁ t ht]
    · rw [← e₂ _ (by omega), ← a₂ t ht, ← b₂ _ (by omega)]
      exact congrArg c₂ (by omega)
    · rw [← e₂ _ (by omega)]
      by_cases h : m + k + ε ≤ n
      · rw [← b₃ _ h]
        exact congrArg c₂ (by omega)
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show n ≤ m + k by omega)
        rw [show p + k + 2 * m = p + m + j + n by omega, b₂ _ (by omega), Nat.add_assoc,
          a₃ _ (by omega), ← b₁ _ (by omega), e₃ _ (by omega), hj, Nat.add_comm n, hF',
          ← b₃ j (by omega)]
        exact congrArg c₂ (by omega)
  · rintro ⟨g₁, g₂, g₃⟩
    obtain ⟨c₂, s₁, s₂, s₃, s₄⟩ : ∃ c₂ : ℕ → C, (∀ t, t + ε ≤ p → c₂ t = c' t) ∧
        (∀ k, k + ε ≤ m → c₂ (p + k) = F (m - ε - k)) ∧
        (∀ k, k + ε ≤ m → c₂ (p + m + k) = F k) ∧ ∀ k, c₂ (p + 2 * m + k) = c' (p + k) := by
      refine ⟨fun t => if t < p then c' t else if t < p + m then F (m - ε - (t - p)) else
        if t < p + 2 * m then F (t - p - m) else c' (t - 2 * m), fun t ht => ?_, fun k hk => ?_,
        fun k hk => ?_, fun k => ?_⟩
      · rcases Nat.lt_or_ge t p with h | h
        · exact if_pos h
        · obtain rfl : t = p := by omega
          obtain rfl : ε = 0 := by omega
          simp only
          rw [if_neg (by omega)]
          split_ifs
          · simpa using (g₃ 0 (by omega)).symm
          · omega
          · exact congrArg c' (by omega)
      · simp only
        rw [if_neg (by omega)]
        split_ifs
        · exact congrArg F (by omega)
        · exact congrArg F (by omega)
        · obtain ⟨rfl, rfl⟩ : k = 0 ∧ m = 0 := by omega
          simpa using g₃ 0 (by omega)
      · simp only
        rw [if_neg (by omega), if_neg (by omega)]
        split_ifs
        · exact congrArg F (by omega)
        · obtain rfl : k = m := by omega
          have := g₃ 0 (by omega)
          rw [show p + k + k - 2 * k = p + 0 by omega, this, Nat.add_zero]
      · simp only
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact congrArg c' (by omega)
    obtain ⟨c₁, u₁, u₂⟩ : ∃ c₁ : ℕ → C, (∀ t, t + ε ≤ p + m → c₁ t = c₂ t) ∧
        ∀ t, p + m ≤ t → c₁ t = c₂ (t + n) := by
      refine ⟨fun t => if t < p + m then c₂ t else c₂ (t + n), fun t ht => ?_,
        fun t ht => if_neg (by omega)⟩
      by_cases h : t < p + m
      · exact if_pos h
      · obtain rfl : t = p + m := by omega
        have h₁ := s₃ 0 (by omega)
        have h₂ := s₄ (n - m)
        rw [g₃ _ (by omega), show m + (n - m) = 0 + n by omega, hF', ← h₁] at h₂
        simp only
        rw [if_neg h, show p + m + n = p + 2 * m + (n - m) by omega, h₂, Nat.add_zero]
    have key : ∀ k, k + ε ≤ m → c₁ (p + k) = c₁ (p + (2 * m - ε - k)) := fun k hk => by
      rw [u₁ _ (by omega), s₂ k hk, u₂ _ (by omega),
        show p + (2 * m - ε - k) + n = p + 2 * m + (n - ε - k) by omega, s₄, g₃ _ (by omega), ← hF']
      exact congrArg F (by omega)
    have key' : ∀ k, k + ε ≤ m → c₂ (p + k) = c₂ (p + (2 * m - ε - k)) := fun k hk => by
      rw [s₂ k hk, ← s₃ _ (by omega)]
      exact congrArg c₂ (by omega)
    refine ⟨c₁, ⟨fun t ht => ?_, fun t ht => ?_, fun k hk => ?_⟩, c₂,
      ⟨fun t ht => (u₁ t ht).symm, fun t ht => (u₂ t ht).symm, fun k hk => ?_⟩, s₁, fun t ht => ?_,
      fun k hk => ?_⟩
    · rw [u₁ t (by omega), s₁ t ht, g₁ t ht]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [u₂ _ (by omega), ← g₂ _ ht, show p + j + 2 * m + n = p + 2 * m + (j + n) by omega, s₄,
        Nat.add_assoc]
    · by_cases h : k + ε ≤ m
      · exact key k h
      · rw [key (2 * m - ε - k) (by omega)]
        exact congrArg c₁ (by omega)
    · by_cases h : k + ε ≤ m
      · exact s₃ k h
      · rw [show p + m + k = p + 2 * m + (k - m) by omega, s₄, g₃ _ (by omega)]
        exact congrArg F (by omega)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [show p + j + 2 * m = p + 2 * m + j by omega, s₄]
    · by_cases h : k + ε ≤ m
      · exact key' k h
      · rw [key' (2 * m - ε - k) (by omega)]
        exact congrArg c₂ (by omega)

/-- A full turn of a disc does not change which colours fit together. -/
theorem col_turn (hε : ε ≤ 1) {d : ι → ℕ → C} {l l' : List (Slice ι)} (h : Turn X l l')
    {c c' : ℕ → C} : Col ε X d l c c' ↔ Col ε X d l' c c' := by
  obtain ⟨p, i, rfl, h⟩ := h
  have h₀ : Col ε X d [.disc p i] c c' ↔ (∀ t, t + ε ≤ p → c' t = c t) ∧
      (∀ t, p ≤ t → c' (t + 2 * (X i).2) = c t) ∧
      ∀ k, k + ε ≤ 2 * (X i).2 → c' (p + k) = d i (k % (2 * (X i).2)) :=
    col_singleton
  rw [h₀]
  obtain rfl | rfl := h
  · obtain ⟨F, hF⟩ : ∃ F : ℕ → C, ∀ k, d i (k % (2 * (X i).2)) = F k := ⟨_, fun _ => rfl⟩
    have hF' : F (2 * (X i).2) = F 0 := by rw [← hF, ← hF, Nat.mod_self, Nat.zero_mod]
    simp only [col_append, Col, col_maxes, col_mins hε, SliceCol, Slice.pos, Slice.inp, Slice.out,
      inner, Nat.add_zero, hF]
    generalize 2 * (X i).2 = n at *
    constructor
    · rintro ⟨g₁, g₂, g₃⟩
      obtain ⟨c₂, s₁, s₂, s₃, s₄⟩ : ∃ c₂ : ℕ → C, (∀ t, t + ε ≤ p + n → c₂ t = c' t) ∧
          (∀ k, k + ε ≤ n → c₂ (p + n + k) = F k) ∧
          (∀ k, k + ε ≤ n → c₂ (p + 2 * n + k) = F (n - ε - k)) ∧
          ∀ t, p + n ≤ t → c₂ (t + 2 * n) = c' t := by
        refine ⟨fun t => if t < p + n then c' t else if t < p + 2 * n then F (t - p - n) else
          if t < p + 3 * n then F (n - ε - (t - p - 2 * n)) else c' (t - 2 * n), fun t ht => ?_,
          fun k hk => ?_, fun k hk => ?_, fun t ht => ?_⟩
        · rcases Nat.lt_or_ge t (p + n) with h | h
          · exact if_pos h
          · obtain ⟨rfl, rfl⟩ : t = p + n ∧ ε = 0 := by omega
            simp only
            rw [if_neg (by omega), g₃ n (by omega), hF']
            split_ifs
            · exact congrArg F (by omega)
            · omega
            · rw [show p + n - 2 * n = p + 0 by omega, g₃ 0 (by omega)]
        · simp only
          rw [if_neg (by omega)]
          split_ifs
          · exact congrArg F (by omega)
          · exact congrArg F (by omega)
          · rw [show p + n + k - 2 * n = p + k by omega, g₃ k hk]
        · simp only
          rw [if_neg (by omega), if_neg (by omega)]
          split_ifs
          · exact congrArg F (by omega)
          · obtain ⟨rfl, rfl⟩ : k = n ∧ ε = 0 := by omega
            rw [show p + 2 * k + k - 2 * k = p + k by omega, g₃ k hk, hF']
            exact congrArg F (by omega)
        · simp only
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
      obtain ⟨c₁, u₁, u₂⟩ : ∃ c₁ : ℕ → C, (∀ t, t + ε ≤ p + n → c₁ t = c₂ t) ∧
          ∀ t, p + n ≤ t → c₁ t = c₂ (t + n) := by
        refine ⟨fun t => if t < p + n then c₂ t else c₂ (t + n), fun t ht => ?_,
          fun t ht => if_neg (by omega)⟩
        rcases Nat.lt_or_ge t (p + n) with h | h
        · exact if_pos h
        · obtain ⟨rfl, rfl⟩ : t = p + n ∧ ε = 0 := by omega
          have h₁ := s₂ 0 (by omega)
          rw [← hF', ← s₂ n (by omega)] at h₁
          exact (if_neg (lt_irrefl _)).trans h₁.symm
      have key : ∀ k, k + ε ≤ n → c₁ (p + k) = c₁ (p + (2 * n - ε - k)) := fun k hk => by
        rw [u₁ _ (by omega), s₁ _ (by omega), g₃ k hk, u₂ _ (by omega),
          show p + (2 * n - ε - k) + n = p + 2 * n + (n - ε - k) by omega, s₃ _ (by omega)]
        exact congrArg F (by omega)
      have key' : ∀ k, k + ε ≤ n → c₂ (p + n + k) = c₂ (p + n + (2 * n - ε - k)) := fun k hk => by
        rw [s₂ k hk, show p + n + (2 * n - ε - k) = p + 2 * n + (n - ε - k) by omega,
          s₃ _ (by omega)]
        exact congrArg F (by omega)
      refine ⟨c₁, ⟨fun t ht => ?_, fun t ht => ?_, fun k hk => ?_⟩, c₂,
        ⟨fun t ht => (u₁ t ht).symm, fun t ht => (u₂ t ht).symm, s₂⟩, s₁, s₄, fun k hk => ?_⟩
      · rw [u₁ t (by omega), s₁ t (by omega), g₁ t ht]
      · rw [u₂ _ (by omega), ← g₂ t ht, show t + 2 * n + n = t + n + 2 * n by omega,
          s₄ _ (by omega)]
      · by_cases h : k + ε ≤ n
        · exact key k h
        · rw [key (2 * n - ε - k) (by omega)]
          exact congrArg c₁ (by omega)
      · by_cases h : k + ε ≤ n
        · exact key' k h
        · rw [key' (2 * n - ε - k) (by omega)]
          exact congrArg c₂ (by omega)
    · rintro ⟨c₁, ⟨a₁, a₂, a₃⟩, c₂, ⟨b₁, b₂, b₃⟩, e₁, e₂, e₃⟩
      refine ⟨fun t ht => ?_, fun t ht => ?_, fun k hk => ?_⟩
      · rw [← e₁ t (by omega), b₁ t (by omega), a₁ t ht]
      · rw [← e₂ _ (by omega), ← a₂ t ht, ← b₂ _ (by omega)]
        exact congrArg c₂ (by omega)
      · rw [← e₁ _ (by omega), b₁ _ (by omega), a₃ _ (by omega), ← b₂ _ (by omega), ← b₃ k hk,
          e₃ k (by omega)]
        exact congrArg c₂ (by omega)
  · have e : sh p (turned (2 * (X i).2) i) =
        mins p (2 * (X i).2) ++ .disc (p + 2 * (X i).2) i :: maxes p (2 * (X i).2) := by
      rw [turned, sh_append, sh_cons, sh_mins, sh_maxes]
      rfl
    rw [← e, col_turned hε le_rfl]
    simp only [Nat.add_mod_left]

/-- Isotopic lists of slices have the same colourings. -/
theorem IsoIn.col (hε : ε ≤ 1) {a b : ℕ} {w w' : List (Slice ι)} (h : IsoIn X a b w w')
    (d : ι → ℕ → C) (c c' : ℕ → C) : Col ε X d w c c' ↔ Col ε X d w' c c' := by
  induction h with
  | rel w w' h =>
    obtain ⟨-, -, u, v, l, l', rfl, rfl, h⟩ := h
    have key : ∀ c c' : ℕ → C, Col ε X d l c c' ↔ Col ε X d l' c c' := fun c c' => by
      rcases h with ⟨h, rfl⟩ | h | h
      · exact col_zigzag hε h
      · exact col_exchange hε h
      · exact col_turn hε h
    simp only [col_append, key]
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The disc `i` closing off as many strands as it has marked points. The disc lies on the right of
the strands and its boundary interval number `m` faces upwards. -/
def plug (X : ι → Colour) (m : ℕ) (i : ι) : List (Slice ι) :=
  sh (2 * (X i).2) (turned m i) ++ maxes 0 (2 * (X i).2)

/-- The colours at a disc that closes off strands. -/
theorem col_plug (hε : ε ≤ 1) {d : ι → ℕ → C} {p m : ℕ} {i : ι} (hm : m ≤ 2 * (X i).2)
    {c c' : ℕ → C} :
    Col ε X d (sh p (plug X m i)) c c' ↔ (∀ t, t + ε ≤ p → c' t = c t) ∧
      (∀ t, p ≤ t → c' t = c (t + 2 * (X i).2)) ∧
      ∀ k, k + ε ≤ 2 * (X i).2 → c (p + k) = d i ((m + (2 * (X i).2 - ε - k)) % (2 * (X i).2)) := by
  simp only [plug, sh_append, sh_sh, sh_maxes, col_append, col_turned hε hm, col_maxes,
    col_mins hε, Nat.add_zero]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → C, ∀ k, d i (k % (2 * (X i).2)) = F k := ⟨_, fun _ => rfl⟩
  have hF' : ∀ k, F (k + 2 * (X i).2) = F k := fun k => by rw [← hF, ← hF, Nat.add_mod_right]
  simp only [hF]
  generalize 2 * (X i).2 = n at *
  constructor
  · rintro ⟨c₂, ⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩
    refine ⟨fun t ht => ?_, fun t ht => ?_, fun k hk => ?_⟩
    · rw [← b₁ t ht, a₁ t (by omega)]
    · rw [← b₂ t ht, ← a₂ _ (by omega)]
      exact congrArg c₂ (by omega)
    · rw [← a₁ _ (by omega), b₃ k (by omega), ← a₃ _ (by omega)]
      exact congrArg c₂ (by omega)
  · rintro ⟨g₁, g₂, g₃⟩
    obtain ⟨c₂, s₁, s₂, s₃⟩ : ∃ c₂ : ℕ → C, (∀ t, t + ε ≤ p + n → c₂ t = c t) ∧
        (∀ k, k + ε ≤ n → c₂ (p + n + k) = F (m + k)) ∧ ∀ t, p + n ≤ t → c₂ (t + n) = c t := by
      refine ⟨fun t => if t < p + n then c t else if t < p + 2 * n then F (m + (t - p - n)) else
        c (t - n), fun t ht => ?_, fun k hk => ?_, fun t ht => ?_⟩
      · rcases Nat.lt_or_ge t (p + n) with h | h
        · exact if_pos h
        · obtain rfl : t = p + n := by omega
          obtain rfl : ε = 0 := by omega
          simp only
          rw [if_neg (by omega)]
          split_ifs
          · rw [g₃ n (by omega)]
            exact congrArg F (by omega)
          · exact congrArg c (by omega)
      · simp only
        rw [if_neg (by omega)]
        split_ifs
        · exact congrArg F (by omega)
        · obtain rfl : k = n := by omega
          have := g₃ k (by omega)
          rw [show p + k + k - k = p + k by omega, this, hF']
          exact congrArg F (by omega)
      · simp only
        rw [if_neg (by omega)]
        split_ifs
        · omega
        · exact congrArg c (by omega)
    have key : ∀ k, k + ε ≤ n → c₂ (p + k) = c₂ (p + (2 * n - ε - k)) := fun k hk => by
      rw [s₁ _ (by omega), g₃ k hk, ← s₂ _ (by omega)]
      exact congrArg c₂ (by omega)
    refine ⟨c₂, ⟨s₁, s₃, s₂⟩, fun t ht => ?_, fun t ht => ?_, fun k hk => ?_⟩
    · rw [s₁ t (by omega), g₁ t ht]
    · rw [g₂ t ht, ← s₃ _ (by omega)]
      exact congrArg c₂ (by omega)
    · by_cases h : k + ε ≤ n
      · exact key k h
      · rw [key (2 * n - ε - k) (by omega)]
        exact congrArg c₂ (by omega)

/-- The colours on places that do not exist may be changed. -/
theorem Col.congr_right (hε : ε ≤ 1) {d : ι → ℕ → C} {w : List (Slice ι)} {a b : ℕ}
    (hw : Runs X a w b) {c c' y : ℕ → C} (h : Col ε X d w c c') (hy : ∀ t, t + ε ≤ b → y t = c' t) :
    ∃ x, Col ε X d w x y ∧ ∀ t, t + ε ≤ a → x t = c t := by
  induction w generalizing a c with
  | nil => cases hw; cases (h : c = c'); exact ⟨y, rfl, hy⟩
  | cons g w ih =>
    obtain ⟨h₁, h₂⟩ := hw
    obtain ⟨c₁, ⟨g₁, g₂, g₃⟩, h₃⟩ := h
    obtain ⟨x₁, h₄, h₅⟩ := ih h₂ h₃
    have hx : ∃ x : ℕ → C, (∀ t, t + ε ≤ a → x t = c t) ∧
        ∀ t, ¬ t + ε ≤ a → x t = x₁ (t - g.inp + g.out X) :=
      ⟨fun t => if t + ε ≤ a then c t else x₁ (t - g.inp + g.out X), fun t ht => if_pos ht,
        fun t ht => if_neg ht⟩
    obtain ⟨x, k₁, k₂⟩ := hx
    refine ⟨x, ⟨x₁, ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩, h₄⟩, k₁⟩
    · rw [h₅ t (by omega), g₁ t ht, k₁ t (by omega)]
    · by_cases h : t + g.inp + ε ≤ a
      · rw [k₁ _ h, ← g₂ t ht, h₅ _ (by omega)]
      · rw [k₂ _ h]
        exact congrArg x₁ (by omega)
    · exact inner_congr hε (fun k hk => k₁ _ (by omega)) (fun k hk => h₅ _ (by omega)) g₃

/-- Only the colours at the discs of a list of slices matter. -/
theorem Col.congr_discs {d d' : ι → ℕ → C} {w : List (Slice ι)} {c c' : ℕ → C}
    (h : Col ε X d w c c') (hd : ∀ i ∈ discs w, d' i = d i) : Col ε X d' w c c' := by
  induction w generalizing c with
  | nil => exact h
  | cons g w ih =>
    obtain ⟨c₁, ⟨g₁, g₂, g₃⟩, h₃⟩ := h
    rw [discs_cons] at hd
    refine ⟨c₁, ⟨g₁, g₂, ?_⟩, ih h₃ fun i hi => hd i (List.mem_append_right _ hi)⟩
    cases g with
    | min p => exact g₃
    | max p => exact g₃
    | disc p i =>
      intro k hk
      rw [hd i (by simp [Slice.name?])]
      exact g₃ k hk

/-- One colour may be given to all places of a list of slices. -/
theorem exists_col_const (hε : ε ≤ 1) (α : C) {w : List (Slice ι)} {a b : ℕ} (hw : Runs X a w b)
    {x : ℕ → C} (hx : ∀ t, t + ε ≤ a → x t = α) :
    ∃ y, Col ε X (fun _ _ => α) w x y ∧ ∀ t, t + ε ≤ b → y t = α := by
  induction w generalizing a x with
  | nil => cases hw; exact ⟨x, rfl, hx⟩
  | cons g w ih =>
    obtain ⟨h₁, h₂⟩ := hw
    obtain ⟨y, k₁, k₂⟩ : ∃ y : ℕ → C, (∀ t, t + ε ≤ a - g.inp + g.out X → y t = α) ∧
        ∀ t, ¬ t + ε ≤ a - g.inp + g.out X → y t = x (t - g.out X + g.inp) :=
      ⟨fun t => if t + ε ≤ a - g.inp + g.out X then α else x (t - g.out X + g.inp),
        fun t ht => if_pos ht, fun t ht => if_neg ht⟩
    obtain ⟨z, h₃, h₄⟩ := ih h₂ k₁
    refine ⟨z, ⟨y, ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩, h₃⟩, h₄⟩
    · rw [k₁ t (by omega), hx t (by omega)]
    · by_cases h : t + g.out X + ε ≤ a - g.inp + g.out X
      · rw [k₁ _ h, hx _ (by omega)]
      · rw [k₂ _ h]
        exact congrArg x (by omega)
    · refine inner_congr (x := fun _ => α) (y := fun _ => α) hε (fun k hk => hx _ (by omega))
        (fun k hk => k₁ _ (by omega)) ?_
      cases g with
      | min p => exact rfl
      | max p => exact rfl
      | disc p i => exact fun _ _ => rfl

end FurtherNotions.PlanarIsotopy
