/-
Colourings determine pictures.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Tight

/-!
# Colourings determine pictures

A picture without closed strings is determined, up to planar isotopy, by its colourings: the last
arc or the last disc is taken away, and the colourings of the rest are still known.

## Main definitions

* `FurtherNotions.PlanarIsotopy.SameColours`: two lists of slices have the same colourings.

## Main results

* `FurtherNotions.PlanarIsotopy.SameColours.of_arc`: the last arc is taken away.
* `FurtherNotions.PlanarIsotopy.SameColours.of_tied`,
  `FurtherNotions.PlanarIsotopy.SameColours.of_plug`: the last disc is taken away.
* `FurtherNotions.PlanarIsotopy.isoIn_of_sameColours`: lists of slices with the same colourings are
  isotopic.
-/

open ShadedPlanar

namespace FurtherNotions.PlanarIsotopy

/-! ### Taking away the last arc or the last disc

Two pictures which have the same colourings still do so when the last arc, or the last disc, is
taken away from both. -/

section Peel

variable {ι : Type} {X : ι → Colour} {C : Type*} {ε b m n m' n' j k j' k' : ℕ} {i i' : ι}
  {w w' x y x' y' z z' : List (Slice ι)}

/-- The lists `w` and `w'` of slices have the same colourings of the regions and of the strings. -/
def SameColours (X : ι → Colour) (w w' : List (Slice ι)) : Prop :=
  ∀ ε ≤ 1, ∀ (d : ι → ℕ → Prop) (c : ℕ → Prop), Colours ε X w d c ↔ Colours ε X w' d c

/-- Isotopic lists have the same colourings. -/
theorem IsoIn.sameColours {a b : ℕ} (h : IsoIn X a b w w') : SameColours X w w' :=
  fun _ hε d c => exists_congr fun _ => h.col hε d _ c

/-- Having the same colourings is a symmetric relation. -/
theorem SameColours.symm (h : SameColours X w w') : SameColours X w' w :=
  fun ε hε d c => (h ε hε d c).symm

/-- Having the same colourings is a transitive relation. -/
theorem SameColours.trans {w'' : List (Slice ι)} (h : SameColours X w w')
    (h' : SameColours X w' w'') : SameColours X w w'' :=
  fun ε hε d c => (h ε hε d c).trans (h' ε hε d c)

/-! #### The last arc -/

/-- An arc around a list adds no disc. -/
@[simp]
theorem discs_arc (y : List (Slice ι)) : discs (arc y) = discs y :=
  discs_sh 1 y

/-- A colouring of a picture with an arc, outside and under the arc. -/
theorem Colours.of_arc (hε : ε ≤ 1) (hy : Runs X 0 y n) {d : ι → ℕ → C} {c : ℕ → C}
    (h : Colours ε X (x ++ arc y) d c) : Colours ε X x d (fun t => c (n + 2 + t)) ∧
      Colours ε X y d (fun t => c (1 + t)) ∧ (ε = 1 → c 0 = c (n + 1)) := by
  obtain ⟨c₀, h₀⟩ := h
  obtain ⟨cx, h₁, c₁, ⟨-, h₂, h₃⟩, h₄⟩ := col_append.1 h₀
  obtain ⟨h₄, h₅⟩ := (col_sh hε).1 h₄
  have h₆ := h₅.right hy
  refine ⟨⟨c₀, ?_⟩, ⟨_, h₅⟩, ?_⟩
  · convert h₁ using 2 with t
    have h₂ : c₁ (t + 2) = cx t := h₂ t (Nat.zero_le t)
    rw [← h₂, show n + 2 + t = 1 + (n + (t + 1)) by omega, h₆]
    exact congrArg c₁ (by omega)
  · rintro rfl
    have h₃ : c₁ (0 + 0) = c₁ (0 + 1) := h₃
    rw [Nat.add_comm n 1, h₄ 0 le_rfl]
    exact h₃.trans (h₆ 0).symm

/-- Colourings outside and under an arc fit together. -/
theorem Colours.append_arc (hε : ε ≤ 1) (hy : Runs X 0 y n) {d : ι → ℕ → C} {cx cy : ℕ → C}
    (h : Colours ε X x d cx) (h' : Colours ε X y d cy) (α : C) :
    ∃ c, Colours ε X (x ++ arc y) d c ∧ (∀ t, c (n + 2 + t) = cx t) ∧
      (∀ t, t + ε ≤ n → c (1 + t) = cy t) ∧ c 0 = if ε = 0 then cx 0 else α := by
  obtain ⟨c, k₁, k₂, k₃, k₄⟩ : ∃ c : ℕ → C, (∀ t, c (n + 2 + t) = cx t) ∧
      (∀ t, t + ε ≤ n → c (1 + t) = cy t) ∧ (c 0 = if ε = 0 then cx 0 else α) ∧
      (ε = 1 → c (1 + n) = α) := by
    refine ⟨fun t => if t = 0 then if ε = 0 then cx 0 else α else if t + ε ≤ n + 1 then cy (t - 1)
      else if t = n + 1 then α else cx (t - (n + 2)), fun t => ?_, fun t ht => ?_, if_pos rfl,
      fun h => ?_⟩
    · simp only
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
    · simp only
      rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    · simp only
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  refine ⟨c, ?_, k₁, k₂, k₃⟩
  obtain ⟨c₀, h₀⟩ := h
  obtain ⟨c₁, h₁⟩ := h'.congr_right hε hy k₂
  have h₂ := h₁.right hy
  refine ⟨c₀, col_append.2 ⟨cx, h₀, fun t => if t = 0 then c 0 else c₁ (t - 1), ⟨?_, ?_, ?_⟩,
    (col_sh hε).2 ⟨?_, ?_⟩⟩⟩
  · rintro t ht
    obtain ⟨rfl, rfl⟩ : t = 0 ∧ ε = 0 := by simpa [Slice.pos] using ht
    exact k₃
  · intro t _
    show c₁ (t + 1) = cx t
    rw [← k₁, show n + 2 + t = 1 + (n + (t + 1)) by omega, h₂, Nat.zero_add]
  · obtain rfl | rfl : ε = 0 ∨ ε = 1 := by omega
    · show c 0 = c₁ 1
      rw [k₃, if_pos rfl, ← k₁]
      exact (congrArg c (by omega)).trans (h₂ 1)
    · show c 0 = c₁ 0
      rw [k₃, if_neg Nat.one_ne_zero, ← k₄ rfl]
      exact h₂ 0
  · intro t ht
    obtain rfl | ⟨rfl, rfl⟩ : t = 0 ∨ t = 1 ∧ ε = 0 := by omega
    · rfl
    · exact ((col_sh hε (p := 0)).1 (by rwa [sh_zero])).1 0 le_rfl
  · convert h₁ using 2 with k
    rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- If all discs have one colour, then every place can be given this colour. -/
theorem colours_const (ε : ℕ) (X : ι → Colour) (w : List (Slice ι)) (α : C) {d : ι → ℕ → C}
    (hd : ∀ i ∈ discs w, d i = fun _ => α) : Colours ε X w d fun _ => α :=
  ⟨fun _ => α, (col_const ε X α w).congr_discs hd⟩

/-- The parts outside the last arc have the same colourings. -/
theorem SameColours.outside (h : SameColours X (x ++ arc y) (x' ++ arc y')) (hε : ε ≤ 1)
    (hy : Runs X 0 y n) (hy' : Runs X 0 y' n) (hd : (discs x).Disjoint (discs y))
    (hx : discs x' ⊆ discs x) {d : ι → ℕ → Prop} {c : ℕ → Prop} (hc : Colours ε X x d c) :
    Colours ε X x' d c := by
  classical
  have h₁ := hc.congr_discs (d' := fun i => if i ∈ discs x then d i else fun _ => False)
    fun i hi => if_pos hi
  obtain ⟨c', h₂, h₃, -, -⟩ := h₁.append_arc hε hy
    (colours_const ε X y False fun i hi => if_neg fun h => hd h hi) False
  have h₄ := (((h ε hε _ _).1 h₂).of_arc hε hy').1
  simp only [h₃] at h₄
  exact h₄.congr_discs fun i hi => (if_pos (hx hi)).symm

/-- The parts under the last arc have the same colourings. -/
theorem SameColours.inside (h : SameColours X (x ++ arc y) (x' ++ arc y')) (hε : ε ≤ 1)
    (hy : Runs X 0 y n) (hy' : Runs X 0 y' n) (hd : (discs x).Disjoint (discs y))
    (hx : discs y' ⊆ discs y) {d : ι → ℕ → Prop} {c : ℕ → Prop} (hc : Colours ε X y d c) :
    Colours ε X y' d c := by
  classical
  have h₁ := hc.congr_discs (d' := fun i => if i ∈ discs y then d i else fun _ => False)
    fun i hi => if_pos hi
  obtain ⟨c', h₂, -, h₃, -⟩ := Colours.append_arc hε hy
    (colours_const ε X x False fun i hi => if_neg fun h => hd hi h) h₁ False
  have h₄ := (((h ε hε _ _).1 h₂).of_arc hε hy').2.1
  exact (h₄.congr_right hε hy' fun t ht => (h₃ t ht).symm).congr_discs
    fun i hi => (if_pos (hx hi)).symm

/-- **The last arc is taken away**: the parts outside and under it have the same colourings. -/
theorem SameColours.of_arc (h : SameColours X (x ++ arc y) (x' ++ arc y')) (hx' : Runs X 0 x' m')
    (hy : Runs X 0 y n) (hy' : Runs X 0 y' n') (hd : (discs (x ++ arc y)).Nodup)
    (hp : (discs (x ++ arc y)).Perm (discs (x' ++ arc y'))) (ht : Tight X (x' ++ arc y')) :
    n = n' ∧ (discs x).Perm (discs x') ∧ (discs y).Perm (discs y') ∧ SameColours X x x' ∧
      SameColours X y y' := by
  have hd' := hp.nodup_iff.1 hd
  rw [discs_append, discs_arc] at hd hp hd'
  rw [discs_append, discs_arc] at hp
  have hxy := List.disjoint_of_nodup_append hd
  -- the arc ends at the same strand
  obtain rfl : n = n' := by
    obtain ⟨c, h₁, h₂, h₃, h₄⟩ := Colours.append_arc le_rfl hy
      (colours_const 1 X x False (d := fun _ _ => False) fun _ _ => rfl)
      (colours_const 1 X y False fun _ _ => rfl) True
    have h₅ := (((h 1 le_rfl _ _).1 h₁).of_arc le_rfl hy').2.2 rfl
    rw [h₄, if_neg Nat.one_ne_zero] at h₅
    by_contra hn
    rcases Nat.lt_or_ge n' n with h | h
    · rw [Nat.add_comm, h₃ n' h] at h₅
      exact true_ne_false h₅
    · rw [show n' + 1 = n + 2 + (n' - n - 1) by omega, h₂] at h₅
      exact true_ne_false h₅
  -- the discs under the arc are the same
  obtain ⟨c, h₁, h₂, h₃, -⟩ := Colours.append_arc (ε := 0) (Nat.zero_le 1) hy
    (colours_const 0 X x False (d := fun i _ => i ∈ discs y)
      fun i hi => funext fun _ => eq_false fun h => hxy hi h)
    (colours_const 0 X y True fun i hi => funext fun _ => eq_true hi) True
  obtain ⟨h₄, h₅, -⟩ := ((h 0 (Nat.zero_le 1) _ _).1 h₁).of_arc (Nat.zero_le 1) hy'
  have h₆ : ∀ i ∈ discs x', i ∉ discs y := fun i hi => of_eq_false
    (ht.of_append_left.eq_of_colours hx' h₄ (fun _ _ _ _ => rfl) (fun t _ => h₂ t) hi)
  have h₇ : ∀ i ∈ discs y', i ∈ discs y := fun i hi => of_eq_true
    (ht.of_arc.eq_of_colours hy' h₅ (fun _ _ _ _ => rfl) (fun t ht => h₃ t ht) hi)
  have hm : ∀ i, i ∈ discs x ∨ i ∈ discs y ↔ i ∈ discs x' ∨ i ∈ discs y' := fun i => by
    rw [← List.mem_append, ← List.mem_append, hp.mem_iff]
  have h₈ : ∀ i, i ∈ discs x ↔ i ∈ discs x' := fun i =>
    ⟨fun hi => ((hm i).1 (Or.inl hi)).resolve_right fun h => hxy hi (h₇ i h),
      fun hi => ((hm i).2 (Or.inl hi)).resolve_right (h₆ i hi)⟩
  have h₉ : ∀ i, i ∈ discs y ↔ i ∈ discs y' := fun i =>
    ⟨fun hi => ((hm i).1 (Or.inr hi)).resolve_left fun h => h₆ i h hi, h₇ i⟩
  exact ⟨rfl, (List.perm_ext_iff_of_nodup hd.of_append_left hd'.of_append_left).2 h₈,
    (List.perm_ext_iff_of_nodup hd.of_append_right hd'.of_append_right).2 h₉,
    fun ε hε d c => ⟨h.outside hε hy hy' hxy fun i hi => (h₈ i).2 hi,
      h.symm.outside hε hy' hy (List.disjoint_of_nodup_append hd') fun i hi => (h₈ i).1 hi⟩,
    fun ε hε d c => ⟨h.inside hε hy hy' hxy fun i hi => (h₉ i).2 hi,
      h.symm.inside hε hy' hy (List.disjoint_of_nodup_append hd') fun i hi => (h₉ i).1 hi⟩⟩

/-! #### The last disc -/

/-- The colours at a disc whose strand number `j` goes up. -/
theorem col_tied (hε : ε ≤ 1) (hk : 2 * (X i).2 = k + 1) (hj : j ≤ k) {d : ι → ℕ → C}
    {c c' : ℕ → C} : Col ε X d (tied i j k) c c' ↔ c' 0 = d i j ∧ (∀ t, c' (1 + t) = c (k + t)) ∧
      ∀ r, r + ε ≤ k → c r = d i ((j + (k + 1 - ε - r)) % (k + 1)) := by
  have e : tied i j k = sh 0 (turned j i) ++ maxes 1 k := by simp [tied, turnBy, turned]
  rw [e, col_append]
  simp only [col_turned (X := X) hε (show j ≤ 2 * (X i).2 by omega), col_maxes, col_mins hε, hk,
    Nat.zero_add, Nat.zero_le, true_implies]
  have hj' : j % (k + 1) = j := Nat.mod_eq_of_lt (by omega)
  constructor
  · rintro ⟨c₂, ⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩
    refine ⟨?_, fun t => ?_, fun r hr => ?_⟩
    · rw [← b₁ 0 (by omega), a₃ 0 (by omega), Nat.add_zero, hj']
    · rw [← b₂ _ (by omega), ← a₂]
      exact congrArg c₂ (by omega)
    · rw [← a₂, show r + (k + 1) = 1 + (k + r) by omega, b₃ _ (by omega), a₃ _ (by omega)]
      exact congrArg (fun q => d i (q % (k + 1))) (by omega)
  · rintro ⟨g₁, g₂, g₃⟩
    have h₀ : ε = 0 → c 0 = d i j := fun h => by
      rw [g₃ 0 (by omega), show j + (k + 1 - ε - 0) = j + (k + 1) by omega, Nat.add_mod_right, hj']
    obtain ⟨c₂, a₃, a₂⟩ : ∃ c₂ : ℕ → C, (∀ r, r + ε ≤ k + 1 → c₂ r = d i ((j + r) % (k + 1))) ∧
        ∀ t, c₂ (t + (k + 1)) = c t := by
      refine ⟨fun t => if t ≤ k then d i ((j + t) % (k + 1)) else c (t - (k + 1)), fun r hr => ?_,
        fun t => ?_⟩
      · by_cases h : r ≤ k
        · exact if_pos h
        · obtain ⟨rfl, rfl⟩ : r = k + 1 ∧ ε = 0 := by omega
          simp only
          rw [if_neg h, Nat.sub_self, h₀ rfl, Nat.add_mod_right, hj']
      · simp only
        rw [if_neg (by omega), Nat.add_sub_cancel]
    have key : ∀ r, k ≤ r → r + ε ≤ 2 * k → c₂ (1 + r) = c₂ (1 + (2 * k - ε - r)) := by
      intro r hr hr'
      rw [show 1 + r = r - k + (k + 1) by omega, a₂, g₃ _ (by omega), a₃ _ (by omega)]
      exact congrArg (fun q => d i (q % (k + 1))) (by omega)
    refine ⟨c₂, ⟨fun t ht => ?_, a₂, a₃⟩, fun t ht => ?_, fun t ht => ?_, fun r hr => ?_⟩
    · obtain ⟨rfl, rfl⟩ : t = 0 ∧ ε = 0 := by omega
      rw [a₃ 0 (by omega), h₀ rfl, Nat.add_zero, hj']
    · obtain rfl | ⟨rfl, rfl⟩ : t = 0 ∨ t = 1 ∧ ε = 0 := by omega
      · rw [a₃ 0 (by omega), g₁, Nat.add_zero, hj']
      · rw [a₃ 1 (by omega), ← Nat.add_zero 1, g₂, g₃ _ (by omega)]
        exact congrArg (fun q => d i (q % (k + 1))) (by omega)
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [g₂, ← a₂]
      exact congrArg c₂ (by omega)
    · rcases Nat.lt_or_ge r k with h | h
      · rw [key (2 * k - ε - r) (by omega) (by omega)]
        exact congrArg c₂ (by omega)
      · exact key r h hr

/-- A strand at the top cannot belong to an arc and come from a disc. -/
theorem not_sameColours_arc_tied (hy : Runs X 0 y n) (hk : 2 * (X i).2 = k + 1) (hj : j ≤ k)
    (x z : List (Slice ι)) : ¬ SameColours X (x ++ arc y) (z ++ tied i j k) := by
  intro h
  obtain ⟨c, h₁, -, -, h₂⟩ := Colours.append_arc le_rfl hy
    (colours_const 1 X x False (d := fun _ _ => False) fun _ _ => rfl)
    (colours_const 1 X y False fun _ _ => rfl) True
  obtain ⟨c₀, h₃⟩ := (h 1 le_rfl _ _).1 h₁
  obtain ⟨c₁, -, h₃⟩ := col_append.1 h₃
  have h₄ := ((col_tied le_rfl hk hj).1 h₃).1
  rw [h₂, if_neg Nat.one_ne_zero] at h₄
  exact true_ne_false h₄

/-- If two lists without the disc `i` have the same colourings with this disc tied above them, then
every colouring of the first list is one of the second. -/
theorem SameColours.below_tied (h : SameColours X (z ++ tied i j k) (z' ++ tied i j k))
    (hε : ε ≤ 1) (hk : 2 * (X i).2 = k + 1) (hj : j ≤ k) (hi : i ∉ discs z) (hi' : i ∉ discs z')
    {d : ι → ℕ → Prop} {c : ℕ → Prop} (hc : Colours ε X z d c) : Colours ε X z' d c := by
  classical
  have hd : ∀ {u : List (Slice ι)}, i ∉ discs u → ∀ f, ∀ a ∈ discs u,
      Function.update d i f a = d a := fun hi f a ha => Function.update_of_ne (by
    rintro rfl
    exact hi ha) _ _
  obtain ⟨f, hf⟩ : ∃ f : ℕ → Prop, ∀ r, r + ε ≤ k →
      f ((j + (k + 1 - ε - r)) % (k + 1)) = c r := by
    refine ⟨fun m => c ((j + (k + 1) - ε - m) % (k + 1)), fun r hr => congrArg c ?_⟩
    have h₁ := Nat.mod_add_div (j + (k + 1 - ε - r)) (k + 1)
    rw [show j + (k + 1) - ε - (j + (k + 1 - ε - r)) % (k + 1) =
      r + (k + 1) * ((j + (k + 1 - ε - r)) / (k + 1)) by omega, Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨c₀, h₀⟩ := hc
  have h₁ : Colours ε X (z ++ tied i j k) (Function.update d i f)
      fun t => if t = 0 then f j else c (k + (t - 1)) := by
    refine ⟨c₀, col_append.2 ⟨c, h₀.congr_discs (hd hi f), (col_tied hε hk hj).2 ⟨?_, fun t => ?_,
      fun r hr => ?_⟩⟩⟩
    · rw [Function.update_self, if_pos rfl]
    · rw [if_neg (by omega), Nat.add_sub_cancel_left]
    · rw [Function.update_self, hf r hr]
  obtain ⟨c₁, h₁⟩ := (h ε hε _ _).1 h₁
  obtain ⟨c₂, h₂, h₃⟩ := col_append.1 h₁
  obtain ⟨-, h₄, h₅⟩ := (col_tied hε hk hj).1 h₃
  obtain rfl : c₂ = c := by
    funext t
    rcases Nat.lt_or_ge t k with ht | ht
    · rw [h₅ t (by omega), Function.update_self, hf t (by omega)]
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [← h₄, if_neg (by omega), Nat.add_sub_cancel_left]
  exact ⟨c₁, h₂.congr_discs fun a ha => (hd hi' f a ha).symm⟩

/-- **The last disc is taken away**, when one of its strands goes up: it is the same disc and the
same strand, and the rests have the same colourings. -/
theorem SameColours.of_tied (h : SameColours X (z ++ tied i j k) (z' ++ tied i' j' k'))
    (hk : 2 * (X i).2 = k + 1) (hj : j ≤ k) (hi : i ∉ discs z) (hk' : 2 * (X i').2 = k' + 1)
    (hj' : j' ≤ k') (hi' : i' ∉ discs z') : i = i' ∧ j = j' ∧ k = k' ∧ SameColours X z z' := by
  have h₁ : Colours 1 X (z ++ tied i j k) (fun a m => a = i ∧ m = j) fun t => t = 0 := by
    obtain ⟨c₀, h₀⟩ := colours_const 1 X z False (d := fun a m => a = i ∧ m = j)
      fun a ha => funext fun _ => eq_false fun h => hi (h.1 ▸ ha)
    refine ⟨c₀, col_append.2 ⟨_, h₀, (col_tied le_rfl hk hj).2 ⟨by simp, fun t => by simp,
      fun r hr => (eq_false fun h => ?_).symm⟩⟩⟩
    have h₂ := h.2
    rcases Nat.lt_or_ge (j + (k + 1 - 1 - r)) (k + 1) with h₃ | h₃
    · rw [Nat.mod_eq_of_lt h₃] at h₂
      omega
    · rw [Nat.mod_eq_sub_mod h₃, Nat.mod_eq_of_lt (by omega)] at h₂
      omega
  obtain ⟨c₁, h₂⟩ := (h 1 le_rfl _ _).1 h₁
  obtain ⟨c₂, -, h₃⟩ := col_append.1 h₂
  obtain ⟨rfl, rfl⟩ := of_eq_true (((col_tied le_rfl hk' hj').1 h₃).1.symm.trans (eq_true rfl))
  obtain rfl : k = k' := by omega
  exact ⟨rfl, rfl, rfl, fun ε hε d c => ⟨h.below_tied hε hk hj hi hi',
    h.symm.below_tied hε hk hj hi' hi⟩⟩

/-- If two lists without the disc `i` have the same colourings with this disc as a plug above them,
then every colouring of the first list is one of the second. -/
theorem SameColours.below_plug (h : SameColours X (z ++ plug X m i) (z' ++ plug X m i))
    (hε : ε ≤ 1) (hm : m ≤ 2 * (X i).2) (hz : Runs X 0 z (2 * (X i).2)) (hi : i ∉ discs z)
    (hi' : i ∉ discs z') {d : ι → ℕ → Prop} {c : ℕ → Prop} (hc : Colours ε X z d c) :
    Colours ε X z' d c := by
  obtain ⟨d', c', h₁, h₂, h₃, -, h₄⟩ := hc.plug hε (p := 0) hm hi fun hε' => by
    obtain ⟨c₀, h₀⟩ := hc
    have h₁ := ((col_sh hε (p := 0)).1 (by rwa [sh_zero])).1 0 (by omega)
    have h₂ := h₀.right hz 0
    rw [h₁, Nat.zero_add]
    exact h₂.symm
  rw [sh_zero] at h₁
  obtain ⟨c₁, h₁⟩ := (h ε hε _ _).1 h₁
  obtain ⟨c₂, h₅, h₆⟩ := col_append.1 h₁
  rw [← sh_zero (plug X m i), col_plug hε hm] at h₆
  obtain ⟨-, h₆, h₇⟩ := h₆
  obtain rfl : c₂ = c := by
    funext t
    rcases Nat.lt_or_ge t (2 * (X i).2) with ht | ht
    · rw [← Nat.zero_add t, h₇ t (by omega), h₃ t (by omega)]
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le ht
      rw [Nat.add_comm, ← h₆ s (Nat.zero_le s), h₄ s (Nat.zero_le s)]
  refine ⟨c₁, h₅.congr_discs fun a ha => (h₂ a ?_).symm⟩
  rintro rfl
  exact hi' ha

/-- **The last disc is taken away**, when there is no strand at the top. -/
theorem SameColours.of_plug (h : SameColours X (z ++ plug X m i) (z' ++ plug X m i))
    (hm : m ≤ 2 * (X i).2) (hz : Runs X 0 z (2 * (X i).2)) (hz' : Runs X 0 z' (2 * (X i).2))
    (hi : i ∉ discs z) (hi' : i ∉ discs z') : SameColours X z z' :=
  fun _ hε _ _ => ⟨h.below_plug hε hm hz hi hi', h.symm.below_plug hε hm hz' hi' hi⟩

end Peel

/-! ### Colourings determine pictures

A picture without closed strings is determined, up to planar isotopy, by the colourings of its
regions and of its strings. -/

section Main

variable {ι : Type} {X : ι → Colour} {b : ℕ} {w w' : List (Slice ι)}

/-- A tied disc contains no other disc. -/
@[simp]
theorem discs_tied (i : ι) (j k : ℕ) : discs (tied i j k) = [i] := by
  simp [tied, turnBy, discs_append, discs_cons, Slice.name?]

/-- A disc at the end of a list without repeated discs does not occur before. -/
theorem notMem_of_nodup_append {z T : List (Slice ι)} {i : ι} (hT : discs T = [i])
    (hd : (discs (z ++ T)).Nodup) : i ∉ discs z := fun hi => by
  rw [discs_append, hT] at hd
  exact List.disjoint_of_nodup_append hd hi (List.mem_singleton_self i)

/-- A picture without strands at the top and without closed strings is empty, or one of its discs
lies next to the outer region. -/
theorem eq_nil_or_exists_nearDisc (hw : Runs X 0 w 0) (ht : Tight X w) : w = [] ∨
    ∃ i ∈ discs w, ∃ m ≤ 2 * (X i).2, NearDisc 0 X w 0 i (m % (2 * (X i).2)) := by
  obtain rfl | ⟨u, s, rfl⟩ := w.eq_nil_or_concat'
  · exact Or.inl rfl
  obtain ⟨a, hu, hs, hs'⟩ := runs_append.1 hw
  have hs' : a - s.inp + s.out X = 0 := hs'
  refine Or.inr ?_
  cases s with
  | min p => exact absurd hs' (by simp [Slice.out])
  | disc p i =>
    obtain ⟨h₁, h₂⟩ : a = 0 ∧ 2 * (X i).2 = 0 := by
      simp only [Slice.inp, Slice.out] at hs'
      omega
    obtain rfl : p = 0 := by
      have : p ≤ a := hs
      omega
    refine ⟨i, by simp [discs_append, discs_cons, Slice.name?], 0, Nat.zero_le _, ?_⟩
    rintro d c ⟨c₀, h₀⟩
    obtain ⟨c₁, -, h₁⟩ := col_append.1 h₀
    have h₂ : c (0 + 0) = d i (0 % (2 * (X i).2)) := (col_singleton.1 h₁).2.2 0 (Nat.zero_le _)
    exact Eq.to_iff h₂
  | max p =>
    obtain ⟨rfl, rfl⟩ : a = 2 ∧ p = 0 := by
      have : p + 2 ≤ a := hs
      simp only [Slice.inp, Slice.out] at hs'
      omega
    have hmax : Runs X 2 [.max 0] 0 := ⟨le_rfl, rfl⟩
    rcases hasArc_or_hasDisc hu (Nat.zero_lt_two) with
      ⟨x, y, m, n, q₀, hx, hy, -, hmn, hq, -, h⟩ | ⟨i, j, k, b', z, hk, hj, -, hz, h⟩
    · obtain ⟨rfl, rfl, rfl⟩ : m = 0 ∧ n = 0 ∧ q₀ = 0 := by omega
      rw [sh_zero] at h
      exact absurd ((h.append_right hmax).tight_iff.1 ht) (not_tight_loop hy x)
    · rw [turnBy_zero] at h
      have h₁ := h.append_right hmax
      refine ⟨i, h₁.perm_discs.mem_iff.2 (by simp [discs_append]), j, by omega, ?_⟩
      rw [h₁.nearDisc (by omega), Nat.mod_eq_of_lt (by omega)]
      rintro d c ⟨c₀, h₀⟩
      obtain ⟨c₁, h₂, h₃⟩ := col_append.1 h₀
      obtain ⟨c₂, -, h₂⟩ := col_append.1 h₂
      rw [(col_singleton.1 h₃).1 0 le_rfl, ((col_tied (by omega) hk hj).1 h₂).1]

/-- **Colourings determine pictures**: two lists of slices without closed strings, with the same
discs and the same colourings, are isotopic. -/
theorem isoIn_of_sameColours (hw : Runs X 0 w b) (hw' : Runs X 0 w' b) (hd : (discs w).Nodup)
    (hp : (discs w).Perm (discs w')) (ht : Tight X w) (ht' : Tight X w')
    (h : SameColours X w w') : IsoIn X 0 b w w' := by
  induction hN : (discs w).length using Nat.strong_induction_on generalizing w w' b with
  | _ N ihN =>
  induction hL : w.length using Nat.strong_induction_on generalizing w w' b with
  | _ L ihL =>
  subst hN hL
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · -- no strand arrives at the top: a disc next to the outer region is taken off
    rcases eq_nil_or_exists_nearDisc hw ht with rfl | ⟨i, hi, m, hm, hnear⟩
    · rcases eq_nil_or_exists_nearDisc hw' ht' with rfl | ⟨i, hi, -⟩
      · exact IsoIn.refl ..
      · exact absurd (hp.symm.subset hi) (List.not_mem_nil)
    · obtain ⟨z, hz, h₁⟩ := exists_pull hw hd hi hm le_rfl hnear
      obtain ⟨z', hz', h₁'⟩ := exists_pull hw' (hp.nodup_iff.1 hd) (hp.subset hi) hm le_rfl
        fun d c hc => hnear d c ((h 0 (by omega) d c).2 hc)
      rw [sh_zero] at h₁ h₁'
      rw [Nat.zero_add] at hz hz'
      have h₂ := h₁.sameColours.symm.trans (h.trans h₁'.sameColours)
      have hp₂ := h₁.perm_discs.symm.trans (hp.trans h₁'.perm_discs)
      have hd₂ := h₁.perm_discs.nodup_iff.1 hd
      have hlen := h₁.perm_discs.length_eq
      have h₃ := h₂.of_plug hm hz hz' (notMem_of_nodup_append (discs_plug m i) hd₂)
        (notMem_of_nodup_append (discs_plug m i) (hp₂.nodup_iff.1 hd₂))
      rw [discs_append, discs_plug] at hd₂ hlen
      rw [discs_append, discs_append, discs_plug] at hp₂
      have h₄ := ihN _ (by rw [hlen]; simp) hz hz' hd₂.of_append_left
        ((List.perm_append_right_iff _).1 hp₂) (h₁.tight_iff.1 ht).of_append_left
        (h₁'.tight_iff.1 ht').of_append_left h₃ rfl
      exact (h₁.trans (h₄.append_right (runs_plug m i))).trans h₁'.symm
  · rcases hasArc_or_hasDisc hw hb with
      ⟨x, y, m, n, q₀, hx, hy, -, hmn, hq, hlen, h₁⟩ | ⟨i, j, k, c, z, hk, hj, hc, hz, h₁⟩ <;>
    rcases hasArc_or_hasDisc hw' hb with
      ⟨x', y', m', n', q₀', hx', hy', -, hmn', hq', -, h₁'⟩ |
      ⟨i', j', k', c', z', hk', hj', hc', hz', h₁'⟩
    · -- the first strand at the top belongs to an arc: both sides of it are compared
      obtain rfl : q₀ = 0 := by omega
      obtain rfl : q₀' = 0 := by omega
      rw [sh_zero] at h₁ h₁'
      have h₂ := h₁.sameColours.symm.trans (h.trans h₁'.sameColours)
      have hp₂ := h₁.perm_discs.symm.trans (hp.trans h₁'.perm_discs)
      have hd₂ := h₁.perm_discs.nodup_iff.1 hd
      have ht₂ := h₁.tight_iff.1 ht
      have ht₂' := h₁'.tight_iff.1 ht'
      obtain ⟨rfl, hpx, hpy, hcx, hcy⟩ := h₂.of_arc hx' hy hy' hd₂ hp₂ ht₂'
      obtain rfl : m = m' := by omega
      have hlen₂ := h₁.perm_discs.length_eq
      rw [discs_append, discs_arc] at hd₂ hlen₂
      rw [List.length_append] at hlen₂
      have key : ∀ {x x' : List (Slice ι)} {m : ℕ}, Runs X 0 x m → Runs X 0 x' m →
          (discs x).Nodup → (discs x).Perm (discs x') → Tight X x → Tight X x' →
          SameColours X x x' → (discs x).length ≤ (discs w).length → x.length < w.length →
          IsoIn X 0 m x x' := by
        intro x x' m hx hx' hdx hpx htx htx' hcx hle hlt
        rcases hle.lt_or_eq with hlt' | heq
        · exact ihN _ hlt' hx hx' hdx hpx htx htx' hcx rfl
        · exact ihL _ hlt hx hx' hdx hpx htx htx' hcx heq rfl
      have h₃ := key hx hx' hd₂.of_append_left hpx ht₂.of_append_left ht₂'.of_append_left hcx
        (by omega) (by omega)
      have h₄ := key hy hy' hd₂.of_append_right hpy ht₂.of_arc ht₂'.of_arc hcy (by omega) (by omega)
      have h₅ : IsoIn X m b (arc y) (arc y') :=
        (h₄.sh_of (p := 1) (by omega) (by omega)).append_left
          (show Runs X m [Slice.min 0] (m + 2) from ⟨Nat.zero_le _, rfl⟩)
      have h₆ : Runs X m (arc y) b := by
        simpa using (runs_arc hy).sh_of (p := 0) (a' := m) (b' := b) (by omega) (by omega)
      exact (h₁.trans ((h₃.append_right h₆).trans (h₅.append_left hx'))).trans h₁'.symm
    · obtain rfl : q₀ = 0 := by omega
      rw [sh_zero] at h₁
      rw [turnBy_zero] at h₁'
      exact (not_sameColours_arc_tied hy hk' hj' x z'
        (h₁.sameColours.symm.trans (h.trans h₁'.sameColours))).elim
    · obtain rfl : q₀' = 0 := by omega
      rw [sh_zero] at h₁'
      rw [turnBy_zero] at h₁
      exact (not_sameColours_arc_tied hy' hk hj x' z
        (h₁'.sameColours.symm.trans (h.symm.trans h₁.sameColours))).elim
    · -- the first strand at the top comes from a disc: this disc is taken off
      rw [turnBy_zero] at h₁ h₁'
      have h₂ := h₁.sameColours.symm.trans (h.trans h₁'.sameColours)
      have hp₂ := h₁.perm_discs.symm.trans (hp.trans h₁'.perm_discs)
      have hd₂ := h₁.perm_discs.nodup_iff.1 hd
      have hlen := h₁.perm_discs.length_eq
      obtain rfl : c = c' := by omega
      obtain ⟨rfl, rfl, rfl, h₃⟩ := h₂.of_tied hk hj
        (notMem_of_nodup_append (discs_tied i j k) hd₂) hk' hj'
        (notMem_of_nodup_append (discs_tied i' j' k') (hp₂.nodup_iff.1 hd₂))
      rw [discs_append, discs_tied] at hd₂ hlen
      rw [discs_append, discs_append, discs_tied] at hp₂
      have h₄ := ihN _ (by rw [hlen]; simp) hz hz' hd₂.of_append_left
        ((List.perm_append_right_iff _).1 hp₂) (h₁.tight_iff.1 ht).of_append_left
        (h₁'.tight_iff.1 ht').of_append_left h₃ rfl
      have h₅ : Runs X (k + c) (tied i j k) b := by
        simpa using (runs_tied hk j).sh_of (p := 0) (a' := k + c) (b' := b) (by omega) (by omega)
      exact (h₁.trans (h₄.append_right h₅)).trans h₁'.symm

end Main

end FurtherNotions.PlanarIsotopy
