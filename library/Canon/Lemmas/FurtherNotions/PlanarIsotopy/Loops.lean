/-
Pictures with closed strings.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.StringMarks
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic

/-!
# Pictures with closed strings

Two pictures, with or without closed strings, are isotopic when the colourings of one are carried to
those of the other, strand by strand.

## Main results

* `FurtherNotions.PlanarIsotopy.tight_mark`: a marked list of slices is tight.
* `FurtherNotions.PlanarIsotopy.mark_eq`: the two points of a mark have one colour.
* `FurtherNotions.PlanarIsotopy.IsGapColouring.sides`: the sides of the strands are a colouring.
* `FurtherNotions.PlanarIsotopy.Carries.colours_one`, `FurtherNotions.PlanarIsotopy.Carries.colours_zero`:
  the marked lists have the same colourings.
* `FurtherNotions.PlanarIsotopy.isoIn_of_carries`: lists of slices whose colourings correspond are
  isotopic.
-/

open ShadedPlanar Finset

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Parities of strands

Colour the strands of a list of slices by `0` and `1` modulo `2`. The sum of the colours of all
strands in a row changes only at the discs, by the sum of the colours of the marked points. So
every closed string meets a disc with two points, with one colour at both of them, and a marked list
of slices has no closed string. -/

section Parity

variable {ι L : Type} {K K' K'' : Type*} {X : ι → Colour} {w : List (Slice ι)} {o : L}
  {U : ℕ → ℕ → L} {b j k p t : ℕ}

/-! #### Places -/

/-- The first slices of a list which starts without strands lead to some number of strands. -/
theorem exists_runs_take (hw : Runs X 0 w b) (j : ℕ) : ∃ a, Runs X 0 (w.take j) a := by
  rw [← List.take_append_drop j w] at hw
  obtain ⟨a, ha, -⟩ := hw.of_append
  exact ⟨a, ha⟩

/-- A colouring of the strands of a list is one of the strands of its first slices. -/
theorem IsStrandColouring.take {d : ι → ℕ → K} {F : ℕ → ℕ → K} (h : IsStrandColouring X w d F)
    (j : ℕ) : IsStrandColouring X (w.take j) d F := by
  intro k hk
  rw [List.getElem_take]
  exact h k (hk.trans_le (List.length_take_le' j w))

/-- Beyond the last strand the colours come from the lowest row. -/
theorem exists_eq_zero_of_not_isPlace (hw : Runs X 0 w b) (hj : j ≤ w.length)
    (h : ¬IsPlace X w (j, t)) : ∃ s, ∀ (d : ι → ℕ → K) (F : ℕ → ℕ → K), IsStrandColouring X w d F →
      F j t = F 0 s := by
  obtain ⟨a, ha⟩ := exists_runs_take hw j
  have h₁ : a ≤ t := not_lt.1 fun h' => h ⟨hj, a, ha, h'⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h₁
  refine ⟨s, fun d F hF => ?_⟩
  have h₂ := (hF.take j).right ha s
  rwa [List.length_take, min_eq_left hj] at h₂

/-- The strands on the left of a slice. -/
theorem isPlace_of_lt_pos (hw : Runs X 0 w b) (hk : k < w.length) (ht : t < w[k].pos) :
    IsPlace X w (k, t) := by
  obtain ⟨a, ha⟩ := exists_runs_take hw (k + 1)
  rw [List.take_add_one, List.getElem?_eq_getElem hk] at ha
  obtain ⟨a', h₁, h₂, -⟩ := ha.of_append
  exact ⟨hk.le, a', h₁, ht.trans_le ((Nat.le_add_right _ _).trans h₂)⟩

/-- The strands at a minimum. -/
theorem isPlace_of_min (hw : Runs X 0 w b) (hk : k < w.length) (hp : w[k] = Slice.min p) :
    IsPlace X w (k + 1, p) := by
  obtain ⟨a, ha⟩ := exists_runs_take hw (k + 1)
  refine ⟨hk, a, ha, ?_⟩
  rw [List.take_add_one, List.getElem?_eq_getElem hk, hp] at ha
  obtain ⟨a', -, h₁, h₂⟩ := ha.of_append
  change p + 0 ≤ a' at h₁
  change a' - 0 + 2 = a at h₂
  change p < a
  omega

/-- The rows of two lists of slices, one above the other. -/
theorem exists_rows_append {ε : ℕ} {d : ι → ℕ → K} {u v : List (Slice ι)} {c c₁ c' : ℕ → K}
    (h₁ : Col ε X d u c c₁) (h₂ : Col ε X d v c₁ c') : ∃ F : ℕ → ℕ → K, F 0 = c ∧ F u.length = c₁ ∧
      F (u ++ v).length = c' ∧
      ∀ k, (hk : k < (u ++ v).length) → SliceCol ε X d (u ++ v)[k] (F k) (F (k + 1)) := by
  induction u generalizing c with
  | nil =>
    obtain rfl : c = c₁ := h₁
    obtain ⟨F, h₃, h₄, h₅⟩ := col_iff_exists.1 h₂
    exact ⟨F, h₃, h₃, h₄, h₅⟩
  | cons g u ih =>
    obtain ⟨c₂, h₃, h₄⟩ := h₁
    obtain ⟨F, rfl, h₅, h₆, h₇⟩ := ih h₄
    refine ⟨fun | 0 => c | k + 1 => F k, rfl, h₅, h₆, fun k hk => ?_⟩
    cases k with
    | zero => exact h₃
    | succ k => exact h₇ k (by simpa using hk)

/-- A marked list of slices has no closed string. -/
theorem tight_mark (hU : IsLabelling X w o U) (hw : Runs X 0 w b) :
    Tight (markColour X) (mark o U w) := by
  intro u v huv c h₁ h₂ t ht
  obtain ⟨F, h₃, h₄, h₅, h₆⟩ := exists_rows_append h₁ h₂
  rw [← huv] at h₅
  have h₇ : IsStrandColouring (markColour X) (mark o U w) (fun _ _ => False) F := by
    intro k hk
    have h₈ := h₆ k (huv ▸ hk)
    simp only [← huv] at h₈
    exact strandRule_iff.2 h₈
  obtain ⟨h₈, h₉⟩ := isStrandColouring_mark.1 ⟨h₇, fun _ _ _ _ _ => rfl⟩
  rw [length_mark] at h₅
  have hF : IsClosedColouring X w F := ⟨h₈, fun t => by rw [h₅]; exact not_false⟩
  have hj : u.length ≤ w.length := by
    have := congrArg List.length huv
    rw [length_mark, List.length_append] at this
    omega
  rw [← h₄] at ht
  have hplace : IsPlace X w (u.length, t) := by
    by_contra h
    obtain ⟨s, hs⟩ := exists_eq_zero_of_not_isPlace (K := Prop) hw hj h
    rw [hs _ F h₈, h₃] at ht
    exact ht
  have hne : U u.length t ≠ o := fun h => hU.not_of_eq F hF _ hplace h ht
  obtain ⟨k, hk, p, hp, hlow, h⟩ := hU.exists_isLowest hw hne hj rfl
  have h' := (hU.iff_of_eq F hF _ _ hplace (isPlace_of_min hw hk hp) h.symm).1 ht
  exact (h₉ k hk p hp hlow).1.mpr h'

/-! #### Sums -/

/-- Two colourings of the strands, combined strand by strand, are a colouring. -/
theorem IsStrandColouring.map₂ (f : K → K' → K'') {d : ι → ℕ → K} {d' : ι → ℕ → K'}
    {F : ℕ → ℕ → K} {F' : ℕ → ℕ → K'} (h : IsStrandColouring X w d F)
    (h' : IsStrandColouring X w d' F') :
    IsStrandColouring X w (fun i m => f (d i m) (d' i m)) fun k t => f (F k t) (F' k t) := by
  intro k hk
  obtain ⟨h₁, h₂, h₃⟩ := h k hk
  obtain ⟨h₁', h₂', h₃'⟩ := h' k hk
  refine ⟨fun t ht => congrArg₂ f (h₁ t ht) (h₁' t ht),
    fun t ht => congrArg₂ f (h₂ t ht) (h₂' t ht), ?_⟩
  generalize w[k] = g at *
  cases g with
  | min p => exact congrArg₂ f h₃ h₃'
  | max p => exact congrArg₂ f h₃ h₃'
  | disc p i => exact fun m hm => congrArg₂ f (h₃ m hm) (h₃' m hm)

/-- The sum of the colours of the marked points of the disc of a slice. -/
def discSum (X : ι → Colour) (e : ι → ℕ → ZMod 2) : Slice ι → ZMod 2
  | .disc _ i => ∑ m ∈ range (2 * (X i).2), e i m
  | _ => 0

/-- The sum of the colours of the first strands of a row changes by the sum at the disc. -/
theorem StrandRule.sum_eq {e : ι → ℕ → ZMod 2} {g : Slice ι} {c c' : ℕ → ZMod 2}
    (h : StrandRule X e g c c') (u : ℕ) : ∑ s ∈ range (g.pos + g.out X + u), c' s =
      ∑ s ∈ range (g.pos + g.inp + u), c s + discSum X e g := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have h₄ : ∑ s ∈ range u, c' (g.pos + g.out X + s) = ∑ s ∈ range u, c (g.pos + g.inp + s) :=
    sum_congr rfl fun s _ => by
      rw [Nat.add_right_comm, h₂ _ (Nat.le_add_right _ _), Nat.add_right_comm]
  have h₅ : ∑ s ∈ range g.pos, c' s = ∑ s ∈ range g.pos, c s :=
    sum_congr rfl fun s hs => h₁ s (mem_range.1 hs)
  have h₆ : ∑ s ∈ range (g.out X), c' (g.pos + s) =
      ∑ s ∈ range g.inp, c (g.pos + s) + discSum X e g := by
    cases g with
    | min p =>
      have h₃ : c' p = c' (p + 1) := h₃
      change ∑ s ∈ range 2, c' (p + s) = 0 + 0
      rw [sum_range_succ, sum_range_one, Nat.add_zero, ← h₃, CharTwo.add_self_eq_zero, add_zero]
    | max p =>
      have h₃ : c p = c (p + 1) := h₃
      change 0 = ∑ s ∈ range 2, c (p + s) + 0
      rw [sum_range_succ, sum_range_one, Nat.add_zero, ← h₃, CharTwo.add_self_eq_zero, add_zero]
    | disc p i =>
      change _ = 0 + _
      rw [zero_add]
      exact sum_congr rfl fun m hm => (h₃ m (mem_range.1 hm)).symm
  rw [sum_range_add, sum_range_add, sum_range_add, sum_range_add, h₄, h₅, h₆]
  ring

/-- When the colours vanish below and above, and at all discs but one, they have sum zero at this
disc. -/
theorem discSum_eq_zero {e : ι → ℕ → ZMod 2} {F : ℕ → ℕ → ZMod 2} (hw : Runs X 0 w b)
    (hF : IsStrandColouring X w e F) (h₀ : ∀ t, F 0 t = 0) (h₁ : ∀ t, F w.length t = 0)
    (hk : k < w.length) (h : ∀ j, (hj : j < w.length) → j ≠ k → discSum X e w[j] = 0) :
    discSum X e w[k] = 0 := by
  choose a ha using exists_runs_take hw
  have hstep : ∀ j, (hj : j < w.length) → ∑ s ∈ range (a (j + 1)), F (j + 1) s =
      ∑ s ∈ range (a j), F j s + discSum X e w[j] := by
    intro j hj
    have h₂ := ha (j + 1)
    rw [List.take_add_one, List.getElem?_eq_getElem hj] at h₂
    obtain ⟨a', h₃, h₄, h₅⟩ := h₂.of_append
    obtain rfl := h₃.eq (ha j)
    obtain ⟨u, hu⟩ := Nat.exists_eq_add_of_le h₄
    change a j - w[j].inp + w[j].out X = a (j + 1) at h₅
    rw [show a (j + 1) = w[j].pos + w[j].out X + u by omega, hu]
    exact (hF j hj).sum_eq u
  have hlow : ∀ j ≤ k, ∑ s ∈ range (a j), F j s = 0 := by
    intro j
    induction j with
    | zero => exact fun _ => sum_eq_zero fun s _ => h₀ s
    | succ j ih =>
      intro hj
      rw [hstep j (by omega), ih (by omega), h j _ (by omega), add_zero]
  have hhigh : ∀ j, k < j → j ≤ w.length → ∑ s ∈ range (a j), F j s = discSum X e w[k] := by
    intro j
    induction j with
    | zero => exact fun hj => absurd hj (Nat.not_lt_zero k)
    | succ j ih =>
      intro hj hj'
      rw [hstep j hj']
      rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | h₂
      · rw [hlow k le_rfl, zero_add]
      · rw [ih h₂ (by omega), h j _ h₂.ne', add_zero]
  rw [← hhigh _ hk le_rfl]
  exact sum_eq_zero fun s _ => h₁ s

/-- The labels colour the strands of the marked list. -/
theorem IsLabelling.isStrandColouring_mark (hU : IsLabelling X w o U) :
    IsStrandColouring (markColour X) (mark o U w) (Sum.elim (fun _ _ => o) fun a _ => a) U :=
  (PlanarIsotopy.isStrandColouring_mark.2 ⟨hU.isStrandColouring, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩).1

/-- The two points of a mark have one colour. -/
theorem mark_eq (hU : IsLabelling X w o U) (hw : Runs X 0 w b) {D : ι ⊕ L → ℕ → Prop}
    {F : ℕ → ℕ → Prop} (hF : IsStrandColouring (markColour X) (mark o U w) D F) (hk : k < w.length)
    (hp : w[k] = Slice.min p) (h : IsLowest o U k p) :
    D (.inr (U (k + 1) p)) 0 = D (.inr (U (k + 1) p)) 1 := by
  classical
  set a := U (k + 1) p with ha
  have h₁ := hF.map₂ (fun P b => if P ∧ b = a then (1 : ZMod 2) else 0) hU.isStrandColouring_mark
  have hk' : k < (mark o U w).length := by rwa [length_mark]
  have h₂ := discSum_eq_zero (runs_mark hw) h₁ (fun t => if_neg fun h' => h.1 ?_)
    (fun t => if_neg fun h' => h.1 ?_) hk' fun j hj hjk => ?_
  · rw [getElem_mark, hp, markSlice_min_pos h, ← ha] at h₂
    change ∑ m ∈ range 2, (if D (.inr a) m ∧ a = a then (1 : ZMod 2) else 0) = 0 at h₂
    rw [sum_range_succ, sum_range_one] at h₂
    by_cases h₄ : D (.inr a) 0 <;> by_cases h₅ : D (.inr a) 1 <;> simp [h₄, h₅] at h₂ ⊢
  · rw [← ha, ← h'.2, hU.zero hw]
  · rw [← ha, ← h'.2, length_mark, hU.top]
  · rw [length_mark] at hj
    rw [getElem_mark]
    generalize hg : w[j] = g
    cases g with
    | min q =>
      by_cases h' : IsLowest o U j q
      · rw [markSlice_min_pos h']
        have hne : U (j + 1) q ≠ a := by
          intro h₃
          rcases lt_or_gt_of_ne hjk with h₄ | h₄
          · exact h.2 (j + 1) h₄ q h₃
          · exact h'.2 (k + 1) h₄ p (ha.symm.trans h₃.symm)
        exact sum_eq_zero fun m _ => if_neg fun h₃ => hne h₃.2
      · rw [markSlice_min_neg h']
        rfl
    | max q => rfl
    | disc q i => exact sum_eq_zero fun m _ => if_neg fun h₃ => h.1 h₃.2.symm

end Parity

/-! ### Colourings of marked lists of slices

Two lists of slices correspond, strand by strand, such that colourings are carried along. Mark their
closed strings with the same names. Then the marked lists have the same colourings. For the strands
this is so as a colouring is constant on closed strings. For the gaps, the two sides of a closed
string are told apart by the number of strands of this string on the left, modulo `2`, which is a
colouring of the gaps. -/

section MarkedColours

variable {ι L : Type} {K K' K'' : Type*} {X : ι → Colour} {w w' : List (Slice ι)} {o : L}
  {U U' : ℕ → ℕ → L} {R : ℕ × ℕ → ℕ × ℕ → Prop} {b k p : ℕ}

/-- Two colourings of the gaps, combined gap by gap, are a colouring. -/
theorem IsGapColouring.map₂ (f : K → K' → K'') {d : ι → ℕ → K} {d' : ι → ℕ → K'} {G : ℕ → ℕ → K}
    {G' : ℕ → ℕ → K'} (h : IsGapColouring X w d G) (h' : IsGapColouring X w d' G') :
    IsGapColouring X w (fun i m => f (d i m) (d' i m)) fun k t => f (G k t) (G' k t) := by
  intro k hk
  obtain ⟨h₁, h₂, h₃⟩ := h k hk
  obtain ⟨h₁', h₂', h₃'⟩ := h' k hk
  refine ⟨fun t ht => congrArg₂ f (h₁ t ht) (h₁' t ht),
    fun t ht => congrArg₂ f (h₂ t ht) (h₂' t ht), ?_⟩
  generalize w[k] = g at *
  cases g with
  | min p => trivial
  | max p => trivial
  | disc p i => exact ⟨congrArg₂ f h₃.1 h₃'.1, fun m hm => congrArg₂ f (h₃.2 m hm) (h₃'.2 m hm)⟩

/-- The gap on the left of all strands has one colour in all rows. -/
theorem IsGapColouring.left {d : ι → ℕ → K} {G : ℕ → ℕ → K} (hG : IsGapColouring X w d G)
    (hk : k ≤ w.length) : G k 0 = G 0 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact ((hG k hk).1 0 (Nat.zero_le _)).trans (ih (by omega))

/-- The sides of the strands are a colouring of the strands. -/
theorem IsGapColouring.sides {d : ι → ℕ → K} {G : ℕ → ℕ → K} (hG : IsGapColouring X w d G) :
    IsStrandColouring X w (fun i m => ({d i m, d i ((m + 1) % (2 * (X i).2))} : Set K))
      fun k t => {G k t, G k (t + 1)} := by
  intro k hk
  obtain ⟨h₁, h₂, h₃⟩ := hG k hk
  refine ⟨fun t ht => ?_, fun t ht => ?_, ?_⟩
  · beta_reduce
    rw [h₁ t ht.le, h₁ (t + 1) ht]
  · beta_reduce
    rw [h₂ t ht, Nat.add_right_comm, h₂ (t + 1) (ht.trans t.le_succ), Nat.add_right_comm]
  · generalize w[k] = g at *
    cases g with
    | min p =>
      have h₄ : G (k + 1) (p + 1 + 1) = G (k + 1) p := (h₂ p le_rfl).trans (h₁ p le_rfl).symm
      change ({_, _} : Set K) = {_, _}
      rw [h₄, Set.pair_comm]
    | max p =>
      have h₄ : G k (p + 1 + 1) = G k p := (h₂ p le_rfl).symm.trans (h₁ p le_rfl)
      change ({_, _} : Set K) = {_, _}
      rw [h₄, Set.pair_comm]
    | disc p i =>
      obtain ⟨h₄, h₅⟩ := h₃
      have h₆ : G (k + 1) (p + 2 * (X i).2) = d i 0 := (h₂ p le_rfl).trans h₄.symm
      intro m hm
      beta_reduce
      rw [h₅ m hm]
      obtain h | h := (Nat.succ_le_of_lt hm).eq_or_lt
      · rw [← h, Nat.mod_self, ← h₆, ← h]
        rfl
      · rw [Nat.mod_eq_of_lt h, h₅ _ h]
        rfl

/-- A colouring of the strands is constant on every closed string. -/
theorem IsLabelling.eq_of_eq (hU : IsLabelling X w o U) {e : ι → ℕ → K} {T : ℕ → ℕ → K}
    (hT : IsStrandColouring X w e T) {x y : ℕ × ℕ} (hx : IsPlace X w x) (hy : IsPlace X w y)
    (h : U x.1 x.2 = U y.1 y.2) (ho : U y.1 y.2 ≠ o) : T x.1 x.2 = T y.1 y.2 := by
  have h₁ := hT.map₂ (fun c a => c = T y.1 y.2 ∧ a = U y.1 y.2) hU.isStrandColouring
  have h₂ : ∀ c : K, (c = T y.1 y.2 ∧ o = U y.1 y.2) = False := fun c =>
    eq_false fun h => ho h.2.symm
  simp only [h₂] at h₁
  exact ((hU.iff_of_eq _ ⟨h₁, fun t ht => ho (ht.2.symm.trans (hU.top t))⟩ x y hx hy h).2
    ⟨rfl, rfl⟩).1

/-! #### The number of strands on the left -/

/-- The number of strands with the label `a` on the left of a gap, modulo `2`. -/
def leftSum (o : L) (U : ℕ → ℕ → L) (k t : ℕ) (a : L) : ZMod 2 :=
  open Classical in ∑ s ∈ range t, if U k s = a ∧ a ≠ o then 1 else 0

/-- A strand with another label does not change the number of strands labelled `a` on the left. -/
theorem leftSum_succ_of_ne {t : ℕ} {a : L} (h : U k t ≠ a) :
    leftSum o U k (t + 1) a = leftSum o U k t a := by
  rw [leftSum, sum_range_succ, if_neg fun h' => h h'.1, add_zero, leftSum]

/-- The number is zero if no strand on the left is labelled `a`. -/
theorem leftSum_eq_zero {t : ℕ} {a : L} (h : ∀ s < t, U k s ≠ a) : leftSum o U k t a = 0 :=
  sum_eq_zero fun s hs => if_neg fun h' => h s (mem_range.1 hs) h'.1

/-- The number is one on the right of the first strand labelled `a`. -/
theorem leftSum_succ_of_eq {t : ℕ} {a : L} (h : ∀ s < t, U k s ≠ a) (ha : a ≠ o)
    (h' : U k t = a) : leftSum o U k (t + 1) a = 1 := by
  rw [leftSum, sum_range_succ, if_pos ⟨h', ha⟩]
  exact add_eq_right.2 (leftSum_eq_zero h)

/-- Discs may be given the values of a function of the slices. -/
theorem exists_eq_of_disc [Nonempty K] (hw : (discs w).Nodup) (f : ℕ → ℕ → K) : ∃ d : ι → K,
    ∀ k, (hk : k < w.length) → ∀ p i, w[k] = Slice.disc p i → d i = f k p := by
  have key : ∀ i, ∃ a : K, ∀ k, (hk : k < w.length) → ∀ p, w[k] = Slice.disc p i → a = f k p := by
    intro i
    by_cases h : ∃ k, ∃ hk : k < w.length, ∃ p, w[k] = Slice.disc p i
    · obtain ⟨k, hk, p, hp⟩ := h
      refine ⟨f k p, fun j hj q hq => ?_⟩
      rw [nodup_discs_iff] at hw
      obtain hjk | rfl | hjk := lt_trichotomy j k
      · exact absurd hp (hw j k hj hk hjk q p i hq)
      · rw [(Slice.disc_inj.1 (hp.symm.trans hq)).1]
      · exact absurd hq (hw k j hk hj hjk p q i hp)
    · exact ⟨Classical.arbitrary K, fun k hk p hp => absurd ⟨k, hk, p, hp⟩ h⟩
  choose d hd using key
  exact ⟨d, fun k hk p i => hd i k hk p⟩

/-- The number of strands on the left is a colouring of the gaps. -/
theorem IsLabelling.exists_leftSum (hU : IsLabelling X w o U) (hw : (discs w).Nodup) :
    ∃ d, IsGapColouring X w d (leftSum o U) := by
  classical
  obtain ⟨d, hd⟩ := exists_eq_of_disc hw (leftSum o U)
  refine ⟨fun i _ => d i, fun k hk => ?_⟩
  replace hd := hd k hk
  have h := fun a =>
    (hU.isStrandColouring.map fun c => if c = a ∧ a ≠ o then (1 : ZMod 2) else 0) k hk
  have h₀ : ∀ a, (if o = a ∧ a ≠ o then (1 : ZMod 2) else 0) = 0 := fun a =>
    if_neg fun h => h.2 h.1.symm
  simp only [h₀] at h
  have h₁ : ∀ t ≤ w[k].pos, leftSum o U (k + 1) t = leftSum o U k t := fun t ht => funext fun a =>
    sum_congr rfl fun s hs => (h a).1 s ((mem_range.1 hs).trans_le ht)
  refine ⟨h₁, fun t ht => funext fun a => ?_, ?_⟩
  · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht
    have h₂ := (h a).sum_eq u
    have h₃ : discSum X (fun _ _ => 0) w[k] = 0 := by
      cases w[k] with
      | min p => rfl
      | max p => rfl
      | disc p i => exact sum_const_zero
    rw [h₃, add_zero, Nat.add_right_comm, Nat.add_right_comm _ w[k].inp] at h₂
    exact h₂
  · generalize w[k] = g at *
    cases g with
    | min p => trivial
    | max p => trivial
    | disc p i =>
      have h₂ : ∀ m < 2 * (X i).2, leftSum o U (k + 1) (p + m) = leftSum o U k p := by
        intro m hm
        refine (funext fun a => ?_ : _ = leftSum o U (k + 1) p).trans (h₁ p le_rfl)
        rw [leftSum, sum_range_add, leftSum, add_eq_left]
        exact sum_eq_zero fun s hs => ((h a).2.2 s ((mem_range.1 hs).trans hm)).symm
      exact ⟨hd p i rfl, fun m hm => (hd p i rfl).trans (h₂ m hm).symm⟩

/-! #### Carried lists -/

section

variable (h : Carries X w w' R) (hU : IsLabelling X w o U)
  (hR : ∀ x x', R x x' → U' x'.1 x'.2 = U x.1 x.2) (hw : Runs X 0 w b) (hw' : Runs X 0 w' b)

include h hU hR hw hw'

/-- The lowest point of a closed string of `w'` lies on the string of the lowest point of a closed
string of `w`. -/
theorem Carries.exists_isLowest (hk : k < w'.length) (hp : w'[k] = Slice.min p)
    (hlow : IsLowest o U' k p) : ∃ x, IsPlace X w x ∧ R x (k + 1, p) ∧
      ∃ j, ∃ hj : j < w.length, ∃ q, w[j] = Slice.min q ∧ IsLowest o U j q ∧
        U x.1 x.2 = U (j + 1) q ∧ U' (k + 1) p = U (j + 1) q := by
  obtain ⟨x, hx, hxx⟩ := h.exists_place _ (isPlace_of_min hw' hk hp)
  have h₁ : U' (k + 1) p = U x.1 x.2 := hR _ _ hxx
  obtain ⟨j, hj, q, hq, h₂, h₃⟩ := hU.exists_isLowest hw (h₁ ▸ hlow.1) hx.1 rfl
  exact ⟨x, hx, hxx, j, hj, q, hq, h₂, h₃.symm, h₁.trans h₃.symm⟩

/-- Colourings of the strands of the marked list are carried along. -/
theorem Carries.colours_one {D : ι ⊕ L → ℕ → Prop} {c : ℕ → Prop}
    (hc : Colours 1 (markColour X) (mark o U w) D c) :
    Colours 1 (markColour X) (mark o U' w') D c := by
  rw [colours_one_iff] at *
  obtain ⟨T, hT, rfl⟩ := hc
  obtain ⟨h₁, h₂⟩ := isStrandColouring_mark.1 ⟨hT, fun k hk p hp => mark_eq hU hw hT hk hp⟩
  obtain ⟨T', h₃, h₄, h₅⟩ := h.exists_strandColouring h₁
  refine ⟨T', (isStrandColouring_mark.2 ⟨h₃, fun k hk p hp hlow => ?_⟩).1, by simpa using h₄⟩
  obtain ⟨x, hx, hxx, j, hj, q, hq, hlow', h₆, h₇⟩ := h.exists_isLowest hU hR hw hw' hk hp hlow
  rw [h₇, h₅ _ _ hxx, hU.eq_of_eq h₁ hx (isPlace_of_min hw hj hq) h₆ hlow'.1]
  exact h₂ j hj q hq hlow'

/-- Colourings of the gaps of the marked list are carried along. -/
theorem Carries.colours_zero (hd : (discs w).Nodup) {D : ι ⊕ L → ℕ → Prop} {c : ℕ → Prop}
    (hc : Colours 0 (markColour X) (mark o U w) D c) :
    Colours 0 (markColour X) (mark o U' w') D c := by
  rw [colours_zero_iff] at *
  obtain ⟨G, hG, rfl⟩ := hc
  obtain ⟨h₁, h₂⟩ := isGapColouring_mark.1 hG
  obtain ⟨l, hl⟩ := hU.exists_leftSum hd
  have hΓ := h₁.map₂ Prod.mk hl
  obtain ⟨Γ, _, h₃, -, h₄, -, h₅⟩ := h.exists_pair hΓ hU.isStrandColouring
  refine ⟨fun k t => (Γ k t).1, isGapColouring_mark.2 ⟨h₃.map Prod.fst, fun k hk p hp hlow => ?_⟩,
    by rw [length_mark, length_mark]; exact congrArg (fun c t => (c t).1) h₄⟩
  obtain ⟨x, hx, hxx, j, hj, q, hq, hlow', h₆, h₇⟩ := h.exists_isLowest hU hR hw hw' hk hp hlow
  have hleft : ∀ t ≤ p, (Γ k t).2 (U' (k + 1) p) = 0 := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [h₃.left hk.le, ← h₃.left le_rfl, h₄]
      exact leftSum_eq_zero fun s hs => absurd hs (Nat.not_lt_zero s)
    | succ t ih =>
      intro ht
      have hplace : IsPlace X w' (k, t) := isPlace_of_lt_pos hw' hk (by rw [hp]; exact ht)
      obtain ⟨y, -, hy⟩ := h.exists_place _ hplace
      have hne : U y.1 y.2 ≠ U' (k + 1) p := fun h => hlow.2 k le_rfl t ((hR _ _ hy).trans h)
      have key : ∀ z ∈ ({Γ k t, Γ k (t + 1)} : Set _), z.2 (U' (k + 1) p) =
          leftSum o U y.1 y.2 (U' (k + 1) p) := by
        rw [(h₅ _ _ hy).2]
        rintro z (rfl | rfl)
        · rfl
        · exact leftSum_succ_of_ne hne
      exact (key _ (Or.inr rfl)).trans ((key _ (Or.inl rfl)).symm.trans (ih (by omega)))
  have h₈ := (h₅ _ _ hxx).2.trans (hU.eq_of_eq hΓ.sides hx (isPlace_of_min hw hj hq) h₆ hlow'.1)
  obtain ⟨h₉, h₁₀⟩ := h₂ j hj q hq hlow'
  have hG' : G (j + 1) q = G j q := (h₁ j hj).1 q (by rw [hq]; exact le_rfl)
  have hΓ' : Γ (k + 1) p = Γ k p := (h₃ k hk).1 p (by rw [hp]; exact le_rfl)
  have hno : ∀ s < q, U (j + 1) s ≠ U' (k + 1) p := fun s hs => by
    rw [h₇, (hU.isStrandColouring j hj).1 s (by rw [hq]; exact hs)]
    exact hlow'.2 j le_rfl s
  have hp₀ := hleft p le_rfl
  have hq₁ := leftSum_succ_of_eq hno (h₇ ▸ hlow'.1) h₇.symm
  rw [h₇, h₉, h₁₀, ← hG']
  simp only [hΓ'] at h₈
  have h₁₁ : Γ k p = (G (j + 1) q, leftSum o U (j + 1) q) := by
    have h₁₂ : Γ k p ∈ ({Γ k p, Γ (k + 1) (p + 1)} : Set _) := Or.inl rfl
    rw [h₈] at h₁₂
    refine h₁₂.resolve_right fun h₁₃ => ?_
    rw [h₁₃] at hp₀
    exact one_ne_zero (hq₁.symm.trans hp₀)
  have h₁₂ : (G (j + 1) (q + 1), leftSum o U (j + 1) (q + 1)) ∈
      ({Γ k p, Γ (k + 1) (p + 1)} : Set _) := h₈ ▸ Or.inr rfl
  refine ⟨congrArg Prod.fst h₁₁.symm, congrArg Prod.fst (h₁₂.resolve_left fun h₁₃ => ?_)⟩
  rw [← h₁₃] at hp₀
  exact one_ne_zero (hq₁.symm.trans hp₀)

end

end MarkedColours

/-! ### Pictures with closed strings

Two pictures are isotopic when the colourings of one are carried to those of the other, strand by
strand. The closed strings are marked by discs with two points, so that colourings determine the
pictures, and the marks are erased from the isotopy. -/

section Loops

variable {ι : Type} {X : ι → Colour} {w w' : List (Slice ι)}

/-- The marks are the same for two lists whose strands correspond. -/
theorem inr_mem_discs_of_carries {L : Type} {o : L} {U U' : ℕ → ℕ → L} {b : ℕ}
    {R : ℕ × ℕ → ℕ × ℕ → Prop} (h : Carries X w w' R) (hU : IsLabelling X w o U)
    (hR : ∀ x x', R x x' → U' x'.1 x'.2 = U x.1 x.2) (hw : Runs X 0 w b) (hw' : Runs X 0 w' b)
    {a : L} (ha : Sum.inr a ∈ discs (mark o U' w')) : Sum.inr a ∈ discs (mark o U w) := by
  obtain ⟨k, hk, p, hp, hlow, rfl⟩ := inr_mem_discs_mark.1 ha
  obtain ⟨-, -, -, j, hj, q, hq, hlow', -, h₁⟩ := h.exists_isLowest hU hR hw hw' hk hp hlow
  exact inr_mem_discs_mark.2 ⟨j, hj, q, hq, hlow', h₁.symm⟩

/-- Lists of slices whose colourings correspond are isotopic, with marks on corresponding closed
strings. -/
theorem exists_isoIn_mark {b : ℕ} {R : ℕ × ℕ → ℕ × ℕ → Prop} (hw : Runs X 0 w b)
    (hw' : Runs X 0 w' b) (hd : (discs w).Nodup) (hd' : (discs w').Nodup)
    (hi : ∀ i, i ∈ discs w ↔ i ∈ discs w') (h : Carries X w w' R) (h' : Carries X w' w (flip R)) :
    ∃ (L : Type) (o : L) (U U' : ℕ → ℕ → L), IsLabelling X w o U ∧ IsLabelling X w' o U' ∧
      (∀ x x', R x x' → U' x'.1 x'.2 = U x.1 x.2) ∧
      IsoIn (markColour X) 0 b (mark o U w) (mark o U' w') := by
  obtain ⟨L, o, U, hU⟩ := exists_isLabelling X w
  obtain ⟨U', hU', hR⟩ := hU.exists_carried h h'
  have hR' : ∀ x x', flip R x x' → U x'.1 x'.2 = U' x.1 x.2 := fun x x' hx => (hR x' x hx).symm
  refine ⟨L, o, U, U', hU, hU', hR, isoIn_of_sameColours (runs_mark hw) (runs_mark hw')
    (nodup_discs_mark hd) ((List.perm_ext_iff_of_nodup (nodup_discs_mark hd)
      (nodup_discs_mark hd')).2 fun a => ?_) (tight_mark hU hw) (tight_mark hU' hw')
        fun ε hε D c => ?_⟩
  · cases a with
    | inl i => rw [inl_mem_discs_mark, inl_mem_discs_mark, hi]
    | inr a => exact ⟨inr_mem_discs_of_carries h' hU' hR' hw' hw,
        inr_mem_discs_of_carries h hU hR hw hw'⟩
  · interval_cases ε
    · exact ⟨h.colours_zero hU hR hw hw' hd, h'.colours_zero hU' hR' hw' hw hd'⟩
    · exact ⟨h.colours_one hU hR hw hw', h'.colours_one hU' hR' hw' hw⟩

/-- **Lists of slices whose colourings correspond are isotopic.** -/
theorem isoIn_of_carries {b : ℕ} {R : ℕ × ℕ → ℕ × ℕ → Prop} (hw : Runs X 0 w b)
    (hw' : Runs X 0 w' b) (hd : (discs w).Nodup) (hd' : (discs w').Nodup)
    (hi : ∀ i, i ∈ discs w ↔ i ∈ discs w') (h : Carries X w w' R) (h' : Carries X w' w (flip R)) :
    IsoIn X 0 b w w' := by
  obtain ⟨L, o, U, U', -, -, -, key⟩ := exists_isoIn_mark hw hw' hd hd' hi h h'
  simpa only [erase_mark] using isoIn_erase (X := X) (fun _ => rfl) (fun _ => rfl) key

end Loops

end FurtherNotions.PlanarIsotopy
