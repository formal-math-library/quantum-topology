import Canon.Lemmas.Honeycomb.Links

/-!
# Four links of the honeycomb lattice that excite no `z`-link

A link of the honeycomb lattice other than a `z`-link joins the upper end of a `z`-link to the
lower end of a `z`-link in the next row. Four such links that, taken together, meet every `z`-link
an even number of times are equal in pairs or are the four links around a hexagon, provided the
periodic lattice has `L ≥ 3`. The proof sorts the four links by the rows of their `z`-links.
-/

namespace Honeycomb

open Quantum

/-! ## Sums of basis bit strings -/

section Single

variable {α : Type*} [DecidableEq α]

/-- Two points with the same indicator bit string are equal. -/
theorem eq_of_single_add_single_eq_zero {a b : α}
    (h : (Pi.single a 1 + Pi.single b 1 : α → ZMod 2) = 0) : a = b := by
  by_contra hab
  have h1 := congrFun h a
  simp [hab] at h1

/-- Four points whose indicator bit strings add up to `0` are equal in pairs. -/
theorem paired_of_four_single_eq_zero {a b c d : α}
    (h : (Pi.single a 1 + Pi.single b 1 + Pi.single c 1 + Pi.single d 1 : α → ZMod 2) = 0) :
    (a = b ∧ c = d) ∨ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  by_cases hab : a = b
  · subst hab
    rw [ZModModule.add_self, zero_add] at h
    exact Or.inl ⟨rfl, eq_of_single_add_single_eq_zero h⟩
  by_cases hac : a = c
  · subst hac
    rw [add_right_comm (Pi.single a 1), ZModModule.add_self, zero_add] at h
    exact Or.inr (Or.inl ⟨rfl, eq_of_single_add_single_eq_zero h⟩)
  by_cases had : a = d
  · subst had
    rw [add_right_comm _ _ (Pi.single a 1), add_right_comm (Pi.single a 1), ZModModule.add_self,
      zero_add] at h
    exact Or.inr (Or.inr ⟨rfl, eq_of_single_add_single_eq_zero h⟩)
  have h1 := congrFun h a
  simp [hab, hac, had] at h1

end Single

/-! ## Rows of the lattice of `z`-links -/

section Rows

/-- Four points of a cycle of length at least `5` whose indicator bit strings, added to those of
their successors, give `0`, are equal in pairs. -/
theorem paired_of_single_add_succ {n : ℕ} [NeZero n] (hn : 5 ≤ n) {c₀ c₁ c₂ c₃ : ZMod n}
    (h : (Pi.single c₀ 1 + Pi.single (c₀ + 1) 1 + (Pi.single c₁ 1 + Pi.single (c₁ + 1) 1 +
      (Pi.single c₂ 1 + Pi.single (c₂ + 1) 1 + (Pi.single c₃ 1 + Pi.single (c₃ + 1) 1))) :
        ZMod n → ZMod 2) = 0) :
    (c₀ = c₁ ∧ c₂ = c₃) ∨ (c₀ = c₂ ∧ c₁ = c₃) ∨ (c₀ = c₃ ∧ c₁ = c₂) := by
  set f : ZMod n → ZMod 2 := Pi.single c₀ 1 + Pi.single c₁ 1 + Pi.single c₂ 1 + Pi.single c₃ 1
    with hf
  have key : ∀ c x : ZMod n, (Pi.single (c + 1) (1 : ZMod 2) : ZMod n → ZMod 2) x =
      (Pi.single c 1 : ZMod n → ZMod 2) (x - 1) := by
    intro c x
    simp only [Pi.single_apply, sub_eq_iff_eq_add]
  have hshift : ∀ x, f x = f (x - 1) := by
    intro x
    have hx := congrFun h x
    simp only [Pi.add_apply, key, Pi.zero_apply] at hx
    rw [← CharTwo.add_eq_zero, ← hx]
    simp only [hf, Pi.add_apply]
    ring
  have hnat : ∀ k : ℕ, f (k : ZMod n) = f 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [hshift]
      simpa using ih
  have hconst : ∀ x, f x = f 0 := by
    intro x
    have h1 := hnat x.val
    rwa [ZMod.natCast_zmod_val] at h1
  by_cases h0 : f 0 = 0
  · refine paired_of_four_single_eq_zero (funext fun x => ?_)
    rw [← hf, hconst, h0]
    rfl
  · exfalso
    have hsub : (Finset.univ : Finset (ZMod n)) ⊆ {c₀, c₁, c₂, c₃} := by
      intro x _
      by_contra hx
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      apply h0
      rw [← hconst x]
      simp [hf, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_univ, ZMod.card] at h1
    have h2 := Finset.card_le_four (a := c₀) (b := c₁) (c := c₂) (d := c₃)
    omega

variable (L : ℕ) [NeZero L]

/-- The sums of a bit string of the `z`-links along the rows of the lattice. -/
def rowSum (f : ZMod L × ZMod (2 * L) → ZMod 2) : ZMod (2 * L) → ZMod 2 := fun c => ∑ a, f (a, c)

/-- The row sums are additive. -/
theorem rowSum_add (f g : ZMod L × ZMod (2 * L) → ZMod 2) :
    rowSum L (f + g) = rowSum L f + rowSum L g := by
  funext c
  simp [rowSum, Finset.sum_add_distrib]

/-- The row sums of the indicator bit string of a `z`-link: the indicator of its row. -/
theorem rowSum_single (a : ZMod L) (c : ZMod (2 * L)) :
    rowSum L (Pi.single (a, c) 1) = Pi.single c 1 := by
  funext c'
  simp only [rowSum, Pi.single_apply, Prod.mk.injEq]
  by_cases hc : c' = c
  · simp [hc]
  · simp [hc]

omit [NeZero L] in
/-- The restriction of a bit string of the `z`-links to a row of the lattice. -/
def rowRestrict (ρ : ZMod (2 * L)) (f : ZMod L × ZMod (2 * L) → ZMod 2) : ZMod L → ZMod 2 :=
  fun a => f (a, ρ)

omit [NeZero L] in
/-- The restriction to a row is additive. -/
theorem rowRestrict_add (ρ : ZMod (2 * L)) (f g : ZMod L × ZMod (2 * L) → ZMod 2) :
    rowRestrict L ρ (f + g) = rowRestrict L ρ f + rowRestrict L ρ g :=
  rfl

omit [NeZero L] in
/-- The restriction to a row of the indicator bit string of a `z`-link: the indicator of its
place in the row, or zero if the `z`-link is in another row. -/
theorem rowRestrict_single (ρ : ZMod (2 * L)) (a : ZMod L) (c : ZMod (2 * L)) :
    rowRestrict L ρ (Pi.single (a, c) 1) = if c = ρ then Pi.single a 1 else 0 := by
  funext a'
  by_cases hc : c = ρ
  · subst hc
    by_cases ha : a' = a
    · simp [rowRestrict, ha]
    · have : ((a', c) : ZMod L × ZMod (2 * L)) ≠ (a, c) := fun h => ha (congrArg Prod.fst h)
      simp [rowRestrict, ha, this]
  · have : ((a', ρ) : ZMod L × ZMod (2 * L)) ≠ (a, c) := fun h => hc (congrArg Prod.snd h).symm
    simp [rowRestrict, hc, this]

omit [NeZero L] in
/-- The two `z`-links at the ends of a link, in coordinates. -/
theorem linkDefect_mk (b : Bool) (a : ZMod L) (c : ZMod (2 * L)) :
    linkDefect L (b, (a, c)) =
      Pi.single (a, c) 1 + Pi.single (a + (if b then 1 else 0), c + 1) 1 := by
  cases b <;> simp [linkDefect, linkStep]

omit [NeZero L] in
/-- The restriction of the zero bit string to a row is zero. -/
theorem rowRestrict_zero (ρ : ZMod (2 * L)) : rowRestrict L ρ 0 = 0 :=
  rfl

/-! ## Closed sets of four links -/

/-- In `ZMod n` with `n ≥ 2`, `1 ≠ 0`. -/
theorem zmod_one_ne_zero {n : ℕ} (hn : 2 ≤ n) : (1 : ZMod n) ≠ 0 := by
  intro h
  have h1 : ((1 : ℕ) : ZMod n) = 0 := by simpa using h
  rw [ZMod.natCast_eq_zero_iff] at h1
  have := Nat.le_of_dvd one_pos h1
  omega

/-- In `ZMod n` with `n ≥ 3`, `1 + 1 ≠ 0`. -/
theorem zmod_one_add_one_ne_zero {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) + 1 ≠ 0 := by
  intro h
  have h1 : ((2 : ℕ) : ZMod n) = 0 := by
    rw [← h]
    push_cast
    norm_num
  rw [ZMod.natCast_eq_zero_iff] at h1
  have := Nat.le_of_dvd two_pos h1
  omega

omit [NeZero L] in
/-- The first coordinate of the step of a link determines its kind. -/
theorem bool_eq_of_ite_eq (h1 : (1 : ZMod L) ≠ 0) {b b' : Bool} {a : ZMod L}
    (h : a + (if b then 1 else 0) = a + (if b' then 1 else 0)) : b = b' := by
  have h' := add_left_cancel h
  cases b <;> cases b' <;> simp_all

omit [NeZero L] in
/-- Two pairs of steps with the same sum of first coordinates are equal, in one order or the
other. -/
theorem bool_paired_of_ite_add_eq (h1 : (1 : ZMod L) ≠ 0) (h2 : (1 : ZMod L) + 1 ≠ 0)
    {b₀ b₁ b₂ b₃ : Bool} {a : ZMod L}
    (h : a + (if b₀ then 1 else 0) + (if b₂ then 1 else 0) =
      a + (if b₁ then 1 else 0) + (if b₃ then 1 else 0)) :
    (b₀ = b₁ ∧ b₂ = b₃) ∨ (b₀ = b₃ ∧ b₂ = b₁) := by
  rw [add_assoc, add_assoc] at h
  have h' := add_left_cancel h
  cases b₀ <;> cases b₁ <;> cases b₂ <;> cases b₃ <;> simp_all

/-- The four links around the hexagon above the `z`-link `u`: the `x`-link and the `y`-link from
the upper end of `u`, the `y`-link from the upper end of `u + n₁` and the `x`-link from the upper
end of `u + n₂`. -/
def hexSet (u : ZMod L × ZMod (2 * L)) : Finset (Bool × (ZMod L × ZMod (2 * L))) :=
  {(true, u), (false, u), (false, u + (1, 1)), (true, u + (0, 1))}

/-- Four links are equal in pairs or are the four links around a hexagon. -/
def PairedOrHex (ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Bool × (ZMod L × ZMod (2 * L))) : Prop :=
  ((ℓ₀ = ℓ₁ ∧ ℓ₂ = ℓ₃) ∨ (ℓ₀ = ℓ₂ ∧ ℓ₁ = ℓ₃) ∨ (ℓ₀ = ℓ₃ ∧ ℓ₁ = ℓ₂)) ∨
    ∃ u, ({ℓ₀, ℓ₁, ℓ₂, ℓ₃} : Finset (Bool × (ZMod L × ZMod (2 * L)))) = hexSet L u

omit [NeZero L] in
/-- Four links, two from a row of `z`-links and two from the next row, that excite no `z`-link
together. -/
theorem pairedOrHex_of_succ_row (hL : 3 ≤ L) {b₀ b₁ b₂ b₃ : Bool} {a₀ a₁ a₂ a₃ : ZMod L}
    {c : ZMod (2 * L)}
    (h : linkDefect L (b₀, (a₀, c)) + (linkDefect L (b₁, (a₁, c)) +
      (linkDefect L (b₂, (a₂, c + 1)) + linkDefect L (b₃, (a₃, c + 1)))) = 0) :
    PairedOrHex L (b₀, (a₀, c)) (b₁, (a₁, c)) (b₂, (a₂, c + 1)) (b₃, (a₃, c + 1)) := by
  have e1 : (1 : ZMod (2 * L)) ≠ 0 := zmod_one_ne_zero (by omega)
  have e2 : (1 : ZMod (2 * L)) + 1 ≠ 0 := zmod_one_add_one_ne_zero (by omega)
  have f1 : (1 : ZMod L) ≠ 0 := zmod_one_ne_zero (by omega)
  have f2 : (1 : ZMod L) + 1 ≠ 0 := zmod_one_add_one_ne_zero hL
  have r1 : c + 1 ≠ c := fun h => e1 (add_eq_left.mp h)
  have r2 : c + 1 + 1 ≠ c := fun h => e2 (add_eq_left.mp (by rwa [add_assoc] at h))
  have r3 : c + 1 + 1 ≠ c + 1 := fun h => e1 (add_eq_left.mp h)
  simp only [linkDefect_mk] at h
  have h0 := congrArg (rowRestrict L c) h
  simp only [rowRestrict_add, rowRestrict_single, rowRestrict_zero, r1, r2, if_true, if_false,
    add_zero] at h0
  have h1 := congrArg (rowRestrict L (c + 1)) h
  simp only [rowRestrict_add, rowRestrict_single, rowRestrict_zero, r1.symm, r3, if_true, if_false,
    add_zero, zero_add] at h1
  have h2 := congrArg (rowRestrict L (c + 1 + 1)) h
  simp only [rowRestrict_add, rowRestrict_single, rowRestrict_zero, r2.symm, r3.symm, if_true,
    if_false, add_zero, zero_add] at h2
  have hA := eq_of_single_add_single_eq_zero h0
  have hB := eq_of_single_add_single_eq_zero h2
  subst hA
  rw [← add_assoc, ← add_assoc] at h1
  rcases paired_of_four_single_eq_zero h1 with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩
  · subst h4
    have hb := bool_eq_of_ite_eq L f1 h3
    have hb' := bool_eq_of_ite_eq L f1 hB
    subst hb hb'
    exact Or.inl (Or.inl ⟨rfl, rfl⟩)
  · subst h3 h4
    rcases bool_paired_of_ite_add_eq L f1 f2 hB with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
    · subst hb hb'
      exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · subst hb hb'
      cases b₀ <;> cases b₂ <;>
        first
        | exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        | (refine Or.inr ⟨(a₀, c), ?_⟩; ext x; simp [hexSet]; done)
        | (refine Or.inr ⟨(a₀, c), ?_⟩; ext x; simp [hexSet]; tauto)
  · subst h3 h4
    rcases bool_paired_of_ite_add_eq L f1 f2 hB with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
    · subst hb hb'
      exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · subst hb hb'
      cases b₁ <;> cases b₂ <;>
        first
        | exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        | (refine Or.inr ⟨(a₀, c), ?_⟩; ext x; simp [hexSet]; done)
        | (refine Or.inr ⟨(a₀, c), ?_⟩; ext x; simp [hexSet]; tauto)

omit [NeZero L] in
/-- Two pairs of links from the same row with the same upper ends across the pairs. -/
theorem bool_paired_of_cross (hL : 3 ≤ L) {b₀ b₁ b₂ b₃ : Bool} {a₀ a₁ a₂ a₃ : ZMod L}
    (h01 : a₀ = a₁) (h23 : a₂ = a₃)
    (h02 : a₀ + (if b₀ then 1 else 0) = a₂ + (if b₂ then 1 else 0))
    (h13 : a₁ + (if b₁ then 1 else 0) = a₃ + (if b₃ then 1 else 0)) :
    (b₀ = b₁ ∧ b₂ = b₃) ∨ (b₀ = b₂ ∧ b₁ = b₃ ∧ a₀ = a₂) := by
  have f1 : (1 : ZMod L) ≠ 0 := zmod_one_ne_zero (by omega)
  have f2 : (1 : ZMod L) + 1 ≠ 0 := zmod_one_add_one_ne_zero hL
  subst h01 h23
  have h : a₀ + (if b₀ then 1 else 0) + (if b₃ then 1 else 0) =
      a₀ + (if b₁ then 1 else 0) + (if b₂ then 1 else 0) := by
    rw [h02, h13, add_right_comm]
  rcases bool_paired_of_ite_add_eq L f1 f2 h with ⟨hb, hb'⟩ | ⟨hb, hb'⟩
  · exact Or.inl ⟨hb, hb'.symm⟩
  · subst hb hb'
    exact Or.inr ⟨rfl, rfl, add_right_cancel h02⟩

omit [NeZero L] in
/-- Four links from one row of `z`-links that excite no `z`-link together are equal in pairs. -/
theorem pairedOrHex_of_same_row (hL : 3 ≤ L) {b₀ b₁ b₂ b₃ : Bool} {a₀ a₁ a₂ a₃ : ZMod L}
    {c : ZMod (2 * L)}
    (h : linkDefect L (b₀, (a₀, c)) + (linkDefect L (b₁, (a₁, c)) +
      (linkDefect L (b₂, (a₂, c)) + linkDefect L (b₃, (a₃, c)))) = 0) :
    PairedOrHex L (b₀, (a₀, c)) (b₁, (a₁, c)) (b₂, (a₂, c)) (b₃, (a₃, c)) := by
  have e1 : (1 : ZMod (2 * L)) ≠ 0 := zmod_one_ne_zero (by omega)
  have f1 : (1 : ZMod L) ≠ 0 := zmod_one_ne_zero (by omega)
  have r1 : c + 1 ≠ c := fun h => e1 (add_eq_left.mp h)
  simp only [linkDefect_mk] at h
  have h0 := congrArg (rowRestrict L c) h
  simp only [rowRestrict_add, rowRestrict_single, rowRestrict_zero, r1, if_true, if_false,
    add_zero, ← add_assoc] at h0
  have h1 := congrArg (rowRestrict L (c + 1)) h
  simp only [rowRestrict_add, rowRestrict_single, rowRestrict_zero, r1.symm, if_true, if_false,
    add_zero, zero_add, ← add_assoc] at h1
  left
  rcases paired_of_four_single_eq_zero h0 with ⟨p1, p2⟩ | ⟨p1, p2⟩ | ⟨p1, p2⟩ <;>
    rcases paired_of_four_single_eq_zero h1 with ⟨q1, q2⟩ | ⟨q1, q2⟩ | ⟨q1, q2⟩
  · subst p1 p2
    have hb := bool_eq_of_ite_eq L f1 q1
    have hb' := bool_eq_of_ite_eq L f1 q2
    subst hb hb'
    simp
  · rcases bool_paired_of_cross L hL p1 p2 q1 q2 with ⟨hb, hb'⟩ | ⟨hb, hb', ha⟩ <;>
      (subst_vars; simp)
  · rcases bool_paired_of_cross L hL p1 p2.symm q1 q2 with ⟨hb, hb'⟩ | ⟨hb, hb', ha⟩ <;>
      (subst_vars; simp)
  · rcases bool_paired_of_cross L hL p1 p2 q1 q2 with ⟨hb, hb'⟩ | ⟨hb, hb', ha⟩ <;>
      (subst_vars; simp)
  · subst p1 p2
    have hb := bool_eq_of_ite_eq L f1 q1
    have hb' := bool_eq_of_ite_eq L f1 q2
    subst hb hb'
    simp
  · rcases bool_paired_of_cross L hL p1 p2.symm q1 q2.symm with ⟨hb, hb'⟩ | ⟨hb, hb', ha⟩ <;>
      (subst_vars; simp)
  · rcases bool_paired_of_cross L hL p1 p2 q1 q2.symm with ⟨hb, hb'⟩ | ⟨hb, hb', ha⟩ <;>
      (subst_vars; simp)
  · rcases bool_paired_of_cross L hL p1 p2.symm q1 q2.symm with ⟨hb, hb'⟩ | ⟨hb, hb', ha⟩ <;>
      (subst_vars; simp)
  · subst p1 p2
    have hb := bool_eq_of_ite_eq L f1 q1
    have hb' := bool_eq_of_ite_eq L f1 q2
    subst hb hb'
    simp

omit [NeZero L] in
/-- Four links, two from one row of `z`-links and two from a row that is neither the same nor
next to it, that excite no `z`-link together are equal in pairs. -/
theorem pairedOrHex_of_far_rows (hL : 3 ≤ L) {b₀ b₁ b₂ b₃ : Bool} {a₀ a₁ a₂ a₃ : ZMod L}
    {c c' : ZMod (2 * L)} (hc : c' ≠ c) (hc1 : c' ≠ c + 1) (hc2 : c' + 1 ≠ c)
    (h : linkDefect L (b₀, (a₀, c)) + (linkDefect L (b₁, (a₁, c)) +
      (linkDefect L (b₂, (a₂, c')) + linkDefect L (b₃, (a₃, c')))) = 0) :
    PairedOrHex L (b₀, (a₀, c)) (b₁, (a₁, c)) (b₂, (a₂, c')) (b₃, (a₃, c')) := by
  have e1 : (1 : ZMod (2 * L)) ≠ 0 := zmod_one_ne_zero (by omega)
  have f1 : (1 : ZMod L) ≠ 0 := zmod_one_ne_zero (by omega)
  have r1 : c + 1 ≠ c := fun h => e1 (add_eq_left.mp h)
  have r2 : c' + 1 ≠ c' := fun h => e1 (add_eq_left.mp h)
  have r3 : c' + 1 ≠ c + 1 := fun h => hc (add_right_cancel h)
  simp only [linkDefect_mk] at h
  have h0 := congrArg (rowRestrict L c) h
  simp only [rowRestrict_add, rowRestrict_single, rowRestrict_zero, r1, hc, hc2, if_true, if_false,
    add_zero] at h0
  have h1 := congrArg (rowRestrict L (c + 1)) h
  simp only [rowRestrict_add, rowRestrict_single, rowRestrict_zero, r1.symm, hc1, r3, if_true,
    if_false, add_zero, zero_add] at h1
  have h2 := congrArg (rowRestrict L c') h
  simp only [rowRestrict_add, rowRestrict_single, rowRestrict_zero, r2, hc.symm, hc1.symm, if_true,
    if_false, add_zero, zero_add] at h2
  have h3 := congrArg (rowRestrict L (c' + 1)) h
  simp only [rowRestrict_add, rowRestrict_single, rowRestrict_zero, r2.symm, hc2.symm, r3.symm,
    if_true, if_false, add_zero, zero_add] at h3
  have p1 := eq_of_single_add_single_eq_zero h0
  have p2 := eq_of_single_add_single_eq_zero h2
  subst p1 p2
  have hb := bool_eq_of_ite_eq L f1 (eq_of_single_add_single_eq_zero h1)
  have hb' := bool_eq_of_ite_eq L f1 (eq_of_single_add_single_eq_zero h3)
  subst hb hb'
  exact Or.inl (Or.inl ⟨rfl, rfl⟩)

variable {L}

omit [NeZero L] in
/-- The first two links may be exchanged with the last two. -/
theorem PairedOrHex.swap_pairs {ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Bool × (ZMod L × ZMod (2 * L))}
    (h : PairedOrHex L ℓ₂ ℓ₃ ℓ₀ ℓ₁) : PairedOrHex L ℓ₀ ℓ₁ ℓ₂ ℓ₃ := by
  rcases h with h | ⟨u, hu⟩
  · left
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · refine Or.inr ⟨u, ?_⟩
    rw [← hu]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

omit [NeZero L] in
/-- The second and the third link may be exchanged. -/
theorem PairedOrHex.swap_mid {ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Bool × (ZMod L × ZMod (2 * L))}
    (h : PairedOrHex L ℓ₀ ℓ₂ ℓ₁ ℓ₃) : PairedOrHex L ℓ₀ ℓ₁ ℓ₂ ℓ₃ := by
  rcases h with h | ⟨u, hu⟩
  · left
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · refine Or.inr ⟨u, ?_⟩
    rw [← hu]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

omit [NeZero L] in
/-- The last three links may be permuted cyclically. -/
theorem PairedOrHex.rotate {ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Bool × (ZMod L × ZMod (2 * L))}
    (h : PairedOrHex L ℓ₀ ℓ₃ ℓ₁ ℓ₂) : PairedOrHex L ℓ₀ ℓ₁ ℓ₂ ℓ₃ := by
  rcases h with h | ⟨u, hu⟩
  · left
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · refine Or.inr ⟨u, ?_⟩
    rw [← hu]
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto

variable (L)

omit [NeZero L] in
/-- Four links that excite no `z`-link together, the first two from one row of `z`-links and the
last two from one row. -/
theorem pairedOrHex_of_rows_eq (hL : 3 ≤ L) {ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Bool × (ZMod L × ZMod (2 * L))}
    (h01 : ℓ₀.2.2 = ℓ₁.2.2) (h23 : ℓ₂.2.2 = ℓ₃.2.2)
    (h : linkDefect L ℓ₀ + (linkDefect L ℓ₁ + (linkDefect L ℓ₂ + linkDefect L ℓ₃)) = 0) :
    PairedOrHex L ℓ₀ ℓ₁ ℓ₂ ℓ₃ := by
  obtain ⟨b₀, a₀, c⟩ := ℓ₀
  obtain ⟨b₁, a₁, c₁⟩ := ℓ₁
  obtain ⟨b₂, a₂, c'⟩ := ℓ₂
  obtain ⟨b₃, a₃, c₃⟩ := ℓ₃
  simp only at h01 h23
  subst h01 h23
  by_cases hc : c' = c
  · subst hc
    exact pairedOrHex_of_same_row L hL h
  by_cases hc1 : c' = c + 1
  · subst hc1
    exact pairedOrHex_of_succ_row L hL h
  by_cases hc2 : c' + 1 = c
  · subst hc2
    refine PairedOrHex.swap_pairs (pairedOrHex_of_succ_row L hL ?_)
    rw [← h]
    abel
  exact pairedOrHex_of_far_rows L hL hc hc1 hc2 h

/-- Four links that excite no `z`-link together are equal in pairs or are the four links around a
hexagon, on a torus with `L ≥ 3`. -/
theorem pairedOrHex_of_linkDefect_eq_zero (hL : 3 ≤ L)
    (ℓ₀ ℓ₁ ℓ₂ ℓ₃ : Bool × (ZMod L × ZMod (2 * L)))
    (h : linkDefect L ℓ₀ + (linkDefect L ℓ₁ + (linkDefect L ℓ₂ + linkDefect L ℓ₃)) = 0) :
    PairedOrHex L ℓ₀ ℓ₁ ℓ₂ ℓ₃ := by
  have hrow : ∀ ℓ : Bool × (ZMod L × ZMod (2 * L)),
      rowSum L (linkDefect L ℓ) = Pi.single ℓ.2.2 1 + Pi.single (ℓ.2.2 + 1) 1 := by
    rintro ⟨b, a, c⟩
    rw [linkDefect_mk, rowSum_add, rowSum_single, rowSum_single]
  have h' := congrArg (rowSum L) h
  simp only [rowSum_add, hrow] at h'
  have h0 : rowSum L 0 = 0 := by
    funext c
    simp [rowSum]
  rw [h0] at h'
  rcases paired_of_single_add_succ (by omega) h' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact pairedOrHex_of_rows_eq L hL h1 h2 h
  · refine PairedOrHex.swap_mid (pairedOrHex_of_rows_eq L hL h1 h2 ?_)
    rw [← h]
    abel
  · refine PairedOrHex.rotate (pairedOrHex_of_rows_eq L hL h1 h2 ?_)
    rw [← h]
    abel

end Rows

end Honeycomb
