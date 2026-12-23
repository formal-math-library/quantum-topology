/-
Six full twists but one row, inserted into the cable, above a degree.
-/
import Canon.Lemmas.Khovanov.CableBound.Around
import Canon.Lemmas.Khovanov.CableBound.TurnbackTwist

/-!
# Six full twists but one row in the cable

Minima followed by maxima through `k` strands, inserted into the cable, vanish above the degree
`5 k²`: a maximum at the lower end runs around the cable to the upper end, and the diagram without
curls has five crossings.  With the bound for a full twist this bounds the highest degree of six
full twists but one row.

## Main results

* `KhovanovB.PlatWord.vanishes_around`: minima followed by maxima in the cable.
* `KhovanovB.PlatWord.vanishes_around_twists`: six full twists but one row in the cable.
-/

namespace KhovanovB

namespace PlatWord

theorem crossings_eq_zero {w : List Piece}
    (h : ∀ x ∈ w, (∃ i, x = .peak i) ∨ ∃ i, x = .valley i) : crossings w = 0 := by
  induction w with
  | nil => rfl
  | cons p w ih =>
    rcases h p List.mem_cons_self with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem crossings_row (p m : ℕ) : crossings (row p m) = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [row_succ, crossings_append, ih]; rfl

theorem crossings_times (m : ℕ) (w : List Piece) : crossings (times m w) = m * crossings w := by
  induction m with
  | zero => simp [crossings]
  | succ m ih => rw [times_succ', crossings_append, ih, Nat.succ_mul]

theorem crossings_grid (p n : ℕ) : crossings (grid p n) = n * n := by
  have h : ∀ (l : List (List Piece)), (∀ x ∈ l, crossings x = n) →
      crossings l.flatten = l.length * n := by
    intro l hl
    induction l with
    | nil => simp [crossings]
    | cons x l ih =>
      rw [List.flatten_cons, crossings_append, hl x List.mem_cons_self,
        ih fun y hy => hl y (List.mem_cons_of_mem _ hy), List.length_cons, Nat.succ_mul,
        Nat.add_comm]
  rw [grid, h _ fun x hx => ?_]
  · simp
  · obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact crossings_row _ _

/-- The cable without the inserted word has five grids. -/
theorem crossings_around_nil (n : ℕ) : crossings (around n []) = 5 * (n * n) := by
  have hp : ∀ p, crossings (peaks p n) = 0 := fun p => crossings_eq_zero fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact Or.inl ⟨_, rfl⟩
  have hv : ∀ p, crossings (valleys p n) = 0 := fun p => crossings_eq_zero fun x hx => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
    exact Or.inr ⟨_, rfl⟩
  simp only [around, top, bottom, crossings_append, crossings_times, crossings_grid, hp, hv,
    crossings]
  omega

/-- **Minima followed by maxima in the cable.** -/
theorem vanishes_around : ∀ {n k : ℕ} {U V : List Piece}, Fits n U k → IsValleys U →
    Fits k V n → IsPeaks V → Vanishes (around n (U ++ V)) (5 * (k : ℤ) ^ 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k U V hU hU' hV hV'
    have eU := hU.le_of_isValleys hU'
    have eV := hV.le_of_isPeaks hV'
    rcases List.eq_nil_or_concat V with rfl | ⟨V₀, p, rfl⟩
    · simp only [List.length_nil] at eV
      obtain rfl : U = [] := List.eq_nil_of_length_eq_zero (by omega)
      cases hU
      refine (vanishes_crossings _).mono ?_
      rw [List.nil_append, crossings_around_nil]
      push_cast
      exact le_of_eq (by ring)
    · rw [List.concat_eq_append] at hV hV' eV ⊢
      obtain ⟨hV₀', hp⟩ := isPeaks_append.1 hV'
      obtain ⟨j, rfl⟩ := hp p List.mem_cons_self
      obtain ⟨c, hV₀, hfp⟩ := hV.exists_split
      obtain ⟨hj, rfl⟩ := Fits.peak_iff.1 hfp
      have hs := same_around (j := j) (n := c + 2) (w := U ++ V₀) (by omega)
        (by simpa using hU.append hV₀)
      rw [← List.append_assoc]
      refine hs.vanishes ?_
      obtain ⟨U', V', k', -, l2, -, g1, g2, g3, g4, g5⟩ := exists_turnback_form
        ((Fits.peak_iff.2 ⟨hj, rfl⟩).append hU) hV₀
        (isFlat_append.2 ⟨fun x hx => Or.inl (hp x hx), hU'.isFlat⟩) hV₀'.isFlat
      have h' := (ih c (by omega) g1 g2 g3 g4).mono (B' := 5 * (k : ℤ) ^ 2)
        (by
          have : (k' : ℤ) ≤ k := by omega
          nlinarith)
      rw [Nat.add_sub_cancel, ← List.append_assoc]
      exact g5.vanishes h'

/-- The bound after some full twists. -/
theorem vanishes_around_fullTwists {n : ℕ} : ∀ {j : ℕ}, j ≤ 5 → ∀ {k : ℕ} {U V : List Piece},
    Fits n U k → IsValleys U → Fits k V n → IsFlat V →
      Vanishes (around n (U ++ V ++ times (j * n) (twist n)))
        ((5 - j) * (k : ℤ) ^ 2 + j * n) := by
  intro j
  induction j with
  | zero =>
    intro _ k U V hU hU' hV hV'
    obtain ⟨U', V', k', -, l2, -, g1, g2, g3, g4, g5⟩ :=
      exists_turnback_form hU hV hU'.isFlat hV'
    have h' := (vanishes_around g1 g2 g3 g4).mono (B' := 5 * (k : ℤ) ^ 2)
      (by
        have : (k' : ℤ) ≤ k := by omega
        nlinarith)
    simpa [around] using g5.vanishes (u := top n) (v := bottom n) h'
  | succ j ih =>
    intro hj k U V hU hU' hV hV'
    rw [Nat.succ_mul, Nat.add_comm (j * n) n, times_add n (j * n)]
    have h : Vanishes (top n ++ (U ++ V) ++ times n (twist n) ++
        (times (j * n) (twist n) ++ bottom n))
        ((5 - (j + 1 : ℕ)) * (k : ℤ) ^ 2 + (j + 1 : ℕ) * n) := by
      refine vanishes_fullTwist n _ _ _ fun U₁ V₁ k₁ hU₁ hU₁' hV₁ hV₁' => ?_
      obtain ⟨U', V', k', l1, -, l3, g1, g2, g3, g4, g5⟩ :=
        exists_turnback_form hV hU₁ hV' hU₁'.isFlat
      have h' := ih (by omega) (hU.append g1) (List.forall_mem_append.2 ⟨hU', g2⟩)
        (g3.append hV₁) (isFlat_append.2 ⟨g4.isFlat, hV₁'.isFlat⟩)
      have e := (g5.mid U (V₁ ++ times (j * n) (twist n)) (a := U ++ V ++ U₁ ++ V₁ ++
        times (j * n) (twist n)) (b := U ++ U' ++ (V' ++ V₁) ++ times (j * n) (twist n))
        (by simp) (by simp)).vanishes (u := top n) (v := bottom n) h'
      have hb : ((5 - (j : ℕ)) * (k' : ℤ) ^ 2 + (j : ℕ) * n) ≤
          (5 - (j + 1 : ℕ)) * (k : ℤ) ^ 2 + (j + 1 : ℕ) * n - n + (k₁ : ℤ) ^ 2 := by
        have e₁ : (k' : ℤ) ≤ k := by omega
        have e₂ : (k' : ℤ) ≤ k₁ := by omega
        have e₃ : (j : ℤ) + 1 ≤ 5 := by omega
        push_cast
        nlinarith [mul_le_mul e₁ e₁ (by positivity) (by positivity),
          mul_le_mul e₂ e₂ (by positivity) (by positivity)]
      simpa [List.append_assoc] using e.mono hb
    simpa [around, List.append_assoc] using h

/-- **Six full twists but one row in the cable.** -/
theorem vanishes_around_twists {n : ℕ} (hn : 1 ≤ n) :
    Vanishes (around n (times (6 * n - 1) (twist n))) (6 * (n : ℤ) - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show 6 * (m + 1) - 1 = m + 5 * (m + 1) by omega, times_add]
  have h : Vanishes (top (m + 1) ++ times m (twist (m + 1)) ++
      (times (5 * (m + 1)) (twist (m + 1)) ++ bottom (m + 1))) (6 * ((m : ℤ) + 1) - 1) := by
    refine vanishes_partTwist m _ _ _ fun U V k hU hU' hV hV' => ?_
    have h' := (vanishes_around_fullTwists (le_refl 5) hU hU' hV hV').mono
      (B' := 6 * ((m : ℤ) + 1) - 1 - m + ((k : ℤ) ^ 2 - k)) (by push_cast; nlinarith)
    simpa [around, List.append_assoc] using h'
  simpa [around, List.append_assoc] using h

end PlatWord

end KhovanovB
