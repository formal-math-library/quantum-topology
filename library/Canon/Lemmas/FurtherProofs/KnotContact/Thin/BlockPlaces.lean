/-
Where the strands that follow a braid word in blocks are between neighbouring slices.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BlocksClosure
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FlatWords
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Ripple
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Slots
import Mathlib.Data.Set.Finite.List

/-!
# The places of the strands of blocks

If each block has many steps, the strands hardly move between neighbouring slices.  In each step all
of them rest but for the two strands of a letter.

## Main results

* `KnotContact.Thin.Blocks.exists_places`: the strands in one step.
* `KnotContact.Thin.Blocks.exists_rest`: the strands over the half of the circle where they rest.
-/

open Filter Set

noncomputable section

namespace KnotContact.Thin

open Braid

namespace Blocks

variable {n : ℕ} {δ : ℝ}

/-- The strand in the slot `l` before a block with the letter `o`, if there is one, at the time `u`
of the block. -/
private def inBlock (δ : ℝ) (o : Option (Fin (n - 1) × Bool)) (l : Fin n) (u : ℝ) : ℂ :=
  o.elim (l.val : ℂ) fun a => halfTurn a l (3 * u - δ)

private theorem inBlock_of_le (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (o : Option (Fin (n - 1) × Bool))
    (l : Fin n) {u : ℝ} (hu : u ≤ 1 / 6) : inBlock δ o l u = l.val := by
  obtain _ | a := o
  exacts [rfl, halfTurn_of_nonpos a l (by linarith [hδ.1])]

private theorem inBlock_of_ge (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n) (k : Fin n) (j : ℕ)
    {u : ℝ} (hu : 5 / 6 ≤ u) :
    inBlock δ (β.getD j none) (β.slot j k) u = (β.slot (j + 1) k).val := by
  rw [slot_succ]
  obtain _ | a := β.getD j none
  exacts [rfl, halfTurn_of_one_le a _ (by linarith [hδ.2])]

private theorem place_eq_inBlock (β : Blocks n) (k : Fin n) (t : ℝ) :
    β.place δ k t = inBlock δ (β.getD ⌊t⌋₊ none) (β.slot ⌊t⌋₊ k) (Int.fract t) := by
  rw [place]
  obtain _ | a := β.getD ⌊t⌋₊ none
  all_goals rfl

/-- The strands in the block `j`, and a sixth of a block before and after it. -/
private theorem place_eq (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n) (k : Fin n) (j : ℕ) {t : ℝ}
    (h₀ : 0 ≤ t) (h₁ : j - 1 / 6 ≤ t) (h₂ : t ≤ j + 7 / 6) :
    β.place δ k t = inBlock δ (β.getD j none) (β.slot j k) (t - j) := by
  have key (i : ℕ) (h : i ≤ t) (h' : t < i + 1) :
      β.place δ k t = inBlock δ (β.getD i none) (β.slot i k) (t - i) := by
    rw [place_eq_inBlock, (Nat.floor_eq_iff h₀).2 ⟨h, h'⟩, Int.fract,
      show ⌊t⌋ = i from Int.floor_eq_iff.2 ⟨h, h'⟩, Int.cast_natCast]
  obtain h | h := lt_or_ge t j
  · obtain _ | i := j
    · exact absurd h₀ (not_le.2 (by simpa using h))
    · push_cast at h h₁ ⊢
      rw [key i (by linarith) h, inBlock_of_ge hδ _ _ _ (by linarith),
        inBlock_of_le hδ _ _ (by linarith)]
  · obtain h' | h' := lt_or_ge t (j + 1)
    · exact key j h h'
    · rw [key (j + 1) (by push_cast; linarith) (by push_cast; linarith),
        inBlock_of_le hδ _ _ (by push_cast; linarith), inBlock_of_ge hδ _ _ _ (by linarith)]

/-- The strands begin at rest, and they rest before. -/
private theorem turn_eq_of_abs_le (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n) (hβ : 0 < β.length)
    (k : Fin n) {θ : ℝ} (hθ : |β.length * (θ / Real.pi)| ≤ 1 / 6) : β.turn δ k θ = k.val := by
  have hM : (1 : ℝ) ≤ β.length := by exact_mod_cast hβ
  have hpi := Real.pi_pos
  rw [abs_le] at hθ
  have h1 : |θ| ≤ Real.pi := by
    have h2 : |θ / Real.pi| ≤ 1 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rwa [abs_div, abs_of_pos hpi, div_le_one hpi] at h2
  rw [abs_le] at h1
  obtain h | h := le_or_gt 0 θ
  · rw [turn_of_mem_Icc hδ _ _ ⟨h, by linarith⟩, place_eq hδ _ _ 0 (by positivity)
      (by simp; linarith) (by simp; linarith), inBlock_of_le hδ _ _ (by simpa using hθ.2)]
    rfl
  · obtain ⟨l, rfl⟩ := (β.slot β.length).surjective k
    rw [← turn_add_two_pi, turn_of_mem_Icc hδ _ _ ⟨by linarith, by linarith⟩, place_of_length_le]
    rw [add_div, mul_div_cancel_right₀ _ hpi.ne']
    linarith

/-- The strands rest from the last block on, until the next turn has begun. -/
private theorem turn_eq_slot (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n) (hβ : 0 < β.length)
    (k : Fin n) {θ : ℝ} (h₁ : β.length ≤ β.length * (θ / Real.pi))
    (h₂ : β.length * (θ / Real.pi) ≤ 2 * β.length + 1 / 6) :
    β.turn δ k θ = (β.slot β.length k).val := by
  have hM : (0 : ℝ) < β.length := by exact_mod_cast hβ
  have h0 : Real.pi ≤ θ := (one_le_div Real.pi_pos).1 (le_of_mul_le_mul_left (by linarith) hM)
  obtain h | h := le_or_gt θ (2 * Real.pi)
  · rw [turn_of_mem_Icc hδ _ _ ⟨by linarith [Real.pi_pos], h⟩, place_of_length_le _ _ h₁]
  · have h3 : 2 * β.length < β.length * (θ / Real.pi) := by
      rw [mul_comm]
      exact mul_lt_mul_of_pos_left ((lt_div_iff₀ Real.pi_pos).2 h) hM
    rw [← sub_add_cancel θ (2 * Real.pi), turn_add_two_pi, turn_eq_of_abs_le hδ β hβ]
    rw [sub_div, mul_div_cancel_right₀ _ Real.pi_ne_zero]
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The strands at the angles of the block `j`, and a little before and after it. -/
private theorem turn_eq (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n) (k : Fin n) {j : ℕ}
    (hj : j < 2 * β.length) {θ : ℝ} (h₁ : j - 1 / 6 ≤ β.length * (θ / Real.pi))
    (h₂ : β.length * (θ / Real.pi) ≤ j + 7 / 6) : β.turn δ k θ =
      inBlock δ (β.getD j none) (β.slot j k) (β.length * (θ / Real.pi) - j) := by
  have hβ : 0 < β.length := by omega
  have hM : (0 : ℝ) < β.length := by exact_mod_cast hβ
  have hj' : (j : ℝ) + 1 ≤ 2 * β.length := by exact_mod_cast hj
  obtain h | h := lt_or_ge θ 0
  · have h3 : β.length * (θ / Real.pi) < 0 :=
      mul_neg_of_pos_of_neg hM (div_neg_of_neg_of_pos h Real.pi_pos)
    obtain rfl : j = 0 := Nat.lt_one_iff.1 (by exact_mod_cast (by linarith : (j : ℝ) < 1))
    push_cast at h₁ ⊢
    rw [turn_eq_of_abs_le hδ β hβ k (abs_le.2 ⟨by linarith, by linarith⟩),
      inBlock_of_le hδ _ _ (by linarith)]
    rfl
  obtain h' | h' := le_or_gt θ (2 * Real.pi)
  · have := Real.pi_pos
    rw [turn_of_mem_Icc hδ _ _ ⟨h, h'⟩, place_eq hδ _ _ j (by positivity) h₁ h₂]
  · have h3 : β.length * 2 < β.length * (θ / Real.pi) :=
      mul_lt_mul_of_pos_left ((lt_div_iff₀ Real.pi_pos).2 h') hM
    have h5 : β.length ≤ j := Nat.lt_succ_iff.1 (by
      exact_mod_cast (by linarith : (β.length : ℝ) < j + 1))
    rw [turn_eq_slot hδ β hβ k (by linarith) (by linarith), List.getD_eq_default _ _ h5]
    simp [inBlock, slot, List.take_of_length_le h5]

/-- The two strands of a letter turn about each other, the outer one outside. -/
private theorem exists_halfTurn_eq (g : Fin (n - 1) × Bool) (s : ℝ) : ∃ c σ : ℝ, 0 ≤ σ ∧
    c ^ 2 + σ ^ 2 = 1 ∧ halfTurn g (outer g) s = ⟨g.1 + 1 / 2 - c / 2, σ / 2⟩ ∧
      halfTurn g (inner g) s = ⟨g.1 + 1 / 2 + c / 2, -(σ / 2)⟩ := by
  have h0 : 0 ≤ Real.sin (Real.pi * Real.smoothTransition s) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (Real.smoothTransition.nonneg s))
      (mul_le_of_le_one_right Real.pi_pos.le (Real.smoothTransition.le_one s))
  have h1 (k : ℕ) (φ : ℝ) : (k : ℂ) + 1 / 2 - 1 / 2 * Complex.exp (φ * Complex.I) =
        ⟨k + 1 / 2 - Real.cos φ / 2, -(Real.sin φ / 2)⟩ ∧
      (k : ℂ) + 1 / 2 + 1 / 2 * Complex.exp (φ * Complex.I) =
        ⟨k + 1 / 2 + Real.cos φ / 2, Real.sin φ / 2⟩ := by
    constructor <;> apply Complex.ext <;>
      simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring
  have h2 (c σ : ℝ) (h : c ^ 2 + σ ^ 2 = 1) : (-c) ^ 2 + σ ^ 2 = 1 ∧ c ^ 2 + (-σ) ^ 2 = 1 := by
    rw [neg_sq, neg_sq]
    exact ⟨h, h⟩
  obtain ⟨k, _ | _⟩ := g
  · refine ⟨-Real.cos (turnAngle false s), _, h0, (h2 _ _ (Real.cos_sq_add_sin_sq _)).1,
      (halfTurn_right _ rfl s).trans ((h1 _ _).2.trans ?_),
      (halfTurn_left _ rfl s).trans ((h1 _ _).1.trans ?_)⟩
    · rw [neg_div, sub_neg_eq_add]
      rfl
    · rw [neg_div, ← sub_eq_add_neg]
      rfl
  · refine ⟨Real.cos (turnAngle true s), -Real.sin (turnAngle true s), ?_,
      (h2 _ _ (Real.cos_sq_add_sin_sq _)).2, (halfTurn_left _ rfl s).trans ((h1 _ _).1.trans ?_),
      (halfTurn_right _ rfl s).trans ((h1 _ _).2.trans ?_)⟩
    · rwa [turnAngle, cond_true, neg_mul, Real.sin_neg, neg_neg]
    · rw [neg_div]
    · rw [neg_div, neg_neg]

/-- Small waves change the strands by little. -/
private theorem abs_ripple_sub_le (β : Blocks n) (m : ℕ) (b : ℝ) (i : Fin n) (θ : ℝ) :
    |ripple m b (b ^ 2) (β.radius δ) i θ - β.radius δ i (θ - Real.sin (4 * m * θ) / (4 * m))| ≤
        (b ^ 2 + |b| * (n ^ 2 + 1)) / m ∧
      |ripple m b 0 (β.height δ) i θ - β.height δ i (θ - Real.sin (4 * m * θ) / (4 * m))| ≤
        (b ^ 2 + |b| * (n ^ 2 + 1)) / m ∧
      |β.radius δ i θ| ≤ n ^ 2 + 1 ∧ |β.height δ i θ| ≤ n ^ 2 + 1 := by
  have h1 (θ : ℝ) : |β.radius δ i θ| ≤ n ^ 2 + 1 ∧ |β.height δ i θ| ≤ n ^ 2 + 1 := by
    obtain ⟨h1, h2, h3⟩ : 0 ≤ (β.turn δ i θ).re ∧ (β.turn δ i θ).re ≤ n - 1 ∧
      |(β.turn δ i θ).im| ≤ 1 / 2 := place_re_mem β _ _
    rw [abs_le] at h3
    rw [radius, height, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith
  have h2 (c x : ℝ) (hx : |x| ≤ n ^ 2 + 1) (hc : |c| ≤ b ^ 2) :
      |c / m * Real.cos (2 * m * θ) + (1 + b / m * Real.cos (2 * m * θ)) * x - x| ≤
        (b ^ 2 + |b| * (n ^ 2 + 1)) / m := by
    have h3 : c / m * Real.cos (2 * m * θ) + (1 + b / m * Real.cos (2 * m * θ)) * x - x =
        (c + b * x) / m * Real.cos (2 * m * θ) := by ring
    rw [h3, abs_mul, abs_div, Nat.abs_cast]
    refine (mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)).trans ?_
    gcongr
    refine (abs_add_le _ _).trans (add_le_add hc ?_)
    rw [abs_mul]
    gcongr
  exact ⟨h2 _ _ (h1 _).1 (abs_of_nonneg (sq_nonneg b)).le,
    h2 _ _ (h1 _).2 (abs_zero.trans_le (sq_nonneg b)), h1 θ⟩

/-- Near the slices the angles are slowed down. -/
private theorem abs_sin_div_le (m : ℕ) (θ : ℝ) : |Real.sin (4 * m * θ) / (4 * m)| ≤ 1 / m := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simp
  · have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 4 * m)]
    exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hm' (by linarith)

/-- At most `l` steps away from a step all strands are as in its block, if the blocks are long. -/
private theorem turn_strandAt (hδ : δ ∈ Icc (1 / 2) (3 / 2)) (β : Blocks n) (hβ : 0 < β.length)
    {q l : ℕ} (hq : 6 * (l + 1) ≤ q) (s : ZMod (2 * (β.length * q))) {θ : ℝ}
    (hθ : |θ - wideAngle s| ≤ l * Real.pi / (β.length * q : ℕ)) (i : Fin n) :
    β.turn δ (β.strandAt q s i)
      (θ - Real.sin (4 * (β.length * q : ℕ) * θ) / (4 * (β.length * q : ℕ))) =
        inBlock δ (β.letter q s) i (β.length * ((θ - Real.sin (4 * (β.length * q : ℕ) * θ) /
          (4 * (β.length * q : ℕ))) / Real.pi) - (s.val / q : ℕ)) := by
  have hpi := Real.pi_pos
  have hM : (0 : ℝ) < β.length := by exact_mod_cast hβ
  have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hq0 : 6 * ((l : ℝ) + 1) ≤ q := by exact_mod_cast hq
  have hq1 : (0 : ℝ) < q := by linarith
  have hq2 : 0 < q := by exact_mod_cast hq1
  have : NeZero (2 * (β.length * q)) := ⟨by positivity⟩
  obtain ⟨j, hj⟩ : ∃ j, j = s.val / q := ⟨_, rfl⟩
  have h1 : j < 2 * β.length := hj ▸ Nat.div_lt_of_lt_mul (by linarith [ZMod.val_lt s])
  have h2 : (j * q : ℝ) ≤ s.val ∧ (s.val : ℝ) + 1 ≤ (j + 1) * q := by
    constructor
    · exact_mod_cast hj ▸ Nat.div_mul_le_self s.val q
    · exact_mod_cast hj ▸ Nat.lt_mul_of_div_lt (Nat.lt_succ_self (s.val / q)) (by omega)
  set τ := θ - Real.sin (4 * (β.length * q : ℕ) * θ) / (4 * (β.length * q : ℕ)) with hτ
  have h3 : |β.length * (τ / Real.pi) - (s.val + 1) / q| ≤ (l + 1) / q := by
    have e : β.length * (τ / Real.pi) - (s.val + 1) / q =
        β.length / Real.pi * (τ - wideAngle s) := by
      rw [wideAngle]
      push_cast
      field_simp
    have h4 : |τ - wideAngle s| ≤ (l + 1) * (Real.pi / (β.length * q : ℕ)) := by
      have h5 : τ - wideAngle s = θ - wideAngle s -
        Real.sin (4 * (β.length * q : ℕ) * θ) / (4 * (β.length * q : ℕ)) := by rw [hτ]; ring
      have h6 : |Real.sin (4 * (β.length * q : ℕ) * θ) / (4 * (β.length * q : ℕ))| ≤
          Real.pi / (β.length * q : ℕ) :=
        (abs_sin_div_le _ _).trans (by gcongr; linarith [Real.two_le_pi])
      rw [h5, add_one_mul, ← mul_div_assoc]
      exact (abs_sub _ _).trans (add_le_add hθ h6)
    rw [e, abs_mul, abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    push_cast
    field_simp
  have h4 : (l + 1) / (q : ℝ) ≤ 1 / 6 := by
    rw [div_le_div_iff₀ hq1 (by norm_num)]
    linarith
  have h5 : j ≤ (s.val + 1) / (q : ℝ) ∧ (s.val + 1) / (q : ℝ) ≤ j + 1 :=
    ⟨(le_div_iff₀ hq1).2 (by linarith), (div_le_iff₀ hq1).2 h2.2⟩
  rw [abs_le] at h3
  rw [turn_eq hδ β _ h1 (by linarith) (by linarith), strandAt, letter, ← hj,
    Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- Near a step the places of the strands depend on their numbers and on its letter only. -/
theorem turn_strandAt_congr (hδ : δ ∈ Icc (1 / 2) (3 / 2)) {β β' : Blocks n} {M : ℕ} (hM : 0 < M)
    (hβ : β.length = M) (hβ' : β'.length = M) {q l : ℕ} (hq : 6 * (l + 1) ≤ q)
    {s : ZMod (2 * (M * q))} (hs : β.letter q s = β'.letter q s) {θ : ℝ}
    (hθ : |θ - wideAngle s| ≤ l * Real.pi / (M * q : ℕ)) (i : Fin n) :
    β.turn δ (β.strandAt q s i) (θ - Real.sin (4 * (M * q : ℕ) * θ) / (4 * (M * q : ℕ))) =
      β'.turn δ (β'.strandAt q s i) (θ - Real.sin (4 * (M * q : ℕ) * θ) / (4 * (M * q : ℕ))) := by
  have key (γ : Blocks n) (hγ : γ.length = M) : γ.turn δ (γ.strandAt q s i)
      (θ - Real.sin (4 * (M * q : ℕ) * θ) / (4 * (M * q : ℕ))) = inBlock δ (γ.letter q s) i
        (M * ((θ - Real.sin (4 * (M * q : ℕ) * θ) / (4 * (M * q : ℕ))) / Real.pi) -
          (s.val / q : ℕ)) := by
    subst hγ
    exact turn_strandAt hδ γ hM hq s hθ i
  rw [key β hβ, key β' hβ', hs]

/-- **The strands of blocks between neighbouring slices.**  They move slowly.  In each step all of
them rest at their places but for the two strands of a letter, which stay between their neighbours;
the outer one is farther from the axis when they have the same height. -/
theorem exists_places (n : ℕ) {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ∈ Icc (1 / 2) (3 / 2)) (b : ℝ) :
    ∃ D g : ℝ, 0 < g ∧ ∀ η > 0, ∀ᶠ q : ℕ in atTop, ∀ (β : Blocks n) (r z : Fin n → ℝ → ℝ),
      β.length = M → r = ripple (M * q) b (b ^ 2) (β.radius d) →
        z = ripple (M * q) b 0 (β.height d) →
      (∀ i θ, |r i θ| ≤ D ∧ |z i θ| ≤ D) ∧
      (∀ i j θ, i ≠ j → g ≤ |r i θ - r j θ| + |z i θ - z j θ|) ∧
      (∀ i θ θ', |θ - θ'| ≤ Real.pi / (M * q : ℕ) → |r i θ - r i θ'| ≤ η ∧ |z i θ - z i θ'| ≤ η) ∧
      ∀ (s : ZMod (2 * (M * q))) (θ : ℝ), |θ - wideAngle s| ≤ Real.pi / (M * q : ℕ) →
        (∀ i, (∀ h, β.letter q s = some h → i ≠ outer h ∧ i ≠ inner h) →
          |r (β.strandAt q s i) θ - (n ^ 2 - i ^ 2)| ≤ η ∧ |z (β.strandAt q s i) θ + i| ≤ η) ∧
        ∀ h, β.letter q s = some h →
          (∀ i, i = outer h ∨ i = inner h →
            z (β.strandAt q s i) θ ∈ Icc (-(h.1 + 1 : ℝ) - η) (-(h.1 : ℝ) + η)) ∧
          (|z (β.strandAt q s (outer h)) θ - z (β.strandAt q s (inner h)) θ| ≤ 1 / (8 * n) →
            1 / 2 ≤ r (β.strandAt q s (outer h)) θ - r (β.strandAt q s (inner h)) θ) := by
  have := (List.finite_length_eq (Option (Fin (n - 1) × Bool)) M).to_subtype
  choose g hg hg' using fun β : {β : Blocks n | β.length = M} =>
    (isConfLoop β.1 hd).exists_separation
  obtain ⟨g₀, hg₀, hgle⟩ := exists_pos_le_of_finite g hg
  refine ⟨n ^ 2 + 2, g₀ / 2, by positivity, fun η hη => ?_⟩
  choose ν hν hν' using fun β : {β : Blocks n | β.length = M} =>
    (isConfLoop β.1 hd).exists_modulus (half_pos hη)
  obtain ⟨ν₀, hν₀, hνle⟩ := exists_pos_le_of_finite ν hν
  have small (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ q : ℕ in atTop, C / (M * q : ℕ) ≤ ε :=
    ((tendsto_const_div_atTop_nhds_zero_nat C).comp
      (tendsto_id.const_mul_atTop' hM)).eventually_le_const hε
  obtain ⟨κ, hκ, hκη, hκg, hκn⟩ : ∃ κ : ℝ, 0 < κ ∧ κ ≤ η / 4 ∧ κ ≤ g₀ / 8 ∧
      κ * (8 * (2 * n + 1)) ≤ 1 :=
    ⟨min (min (η / 4) (g₀ / 8)) (1 / (8 * (2 * n + 1))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)⟩
  have hκ1 : κ ≤ 1 := by nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  filter_upwards [small (b ^ 2 + |b| * (n ^ 2 + 1)) hκ, small (Real.pi + 2) hν₀,
    eventually_ge_atTop 12] with q hq hq' hq12 β r z hβ hr hz
  -- the strands are near those without waves
  set τ : ℝ → ℝ := fun θ => θ - Real.sin (4 * (M * q : ℕ) * θ) / (4 * (M * q : ℕ)) with hτ
  have h1 (i : Fin n) (θ : ℝ) : |r i θ - β.radius d i (τ θ)| ≤ κ ∧
      |z i θ - β.height d i (τ θ)| ≤ κ := by
    obtain ⟨h1, h2, -⟩ := abs_ripple_sub_le (δ := d) β (M * q) b i θ
    rw [hr, hz]
    exact ⟨h1.trans hq, h2.trans hq⟩
  have h2 {x y x' y' : ℝ} (hx : |x - x'| ≤ κ) (hy : |y - y'| ≤ κ) :
      |(|x - y| - |x' - y'|)| ≤ 2 * κ := by
    refine (abs_abs_sub_abs_le _ _).trans ?_
    rw [abs_le] at hx hy ⊢
    constructor <;> linarith
  refine ⟨fun i θ => ?_, fun i j θ hij => ?_, fun i θ θ' hθ => ?_, fun s θ hθ => ?_⟩
  · obtain ⟨-, -, h3, h4⟩ := abs_ripple_sub_le (δ := d) β (M * q) b i (τ θ)
    have h5 := (abs_sub_abs_le_abs_sub _ _).trans (h1 i θ).1
    have h6 := (abs_sub_abs_le_abs_sub _ _).trans (h1 i θ).2
    constructor <;> linarith
  · have h3 := (abs_le.1 (h2 (h1 i θ).1 (h1 j θ).1)).1
    have h4 := (abs_le.1 (h2 (h1 i θ).2 (h1 j θ).2)).1
    have h5 := hgle ⟨β, hβ⟩
    obtain h6 | h6 := hg' ⟨β, hβ⟩ (τ θ) i j hij
    · linarith [abs_nonneg (z i θ - z j θ)]
    · linarith [abs_nonneg (r i θ - r j θ)]
  · have h3 : |τ θ - τ θ'| ≤ ν ⟨β, hβ⟩ := by
      refine le_trans ?_ (hq'.trans (hνle _))
      have h4 := abs_le.1 (abs_sin_div_le (M * q) θ)
      have h5 := abs_le.1 (abs_sin_div_le (M * q) θ')
      rw [add_div, abs_le]
      rw [abs_le] at hθ
      have h6 : (2 : ℝ) / (M * q : ℕ) = 1 / (M * q : ℕ) + 1 / (M * q : ℕ) := by ring
      constructor <;> simp only [hτ] <;> linarith
    obtain ⟨h4, h5⟩ := hν' ⟨β, hβ⟩ i _ _ h3
    have h6 := (abs_le.1 (h2 (h1 i θ).1 (h1 i θ').1)).2
    have h7 := (abs_le.1 (h2 (h1 i θ).2 (h1 i θ').2)).2
    constructor <;> linarith
  · subst hβ
    obtain ⟨u, hu⟩ : ∃ u, ∀ i, β.turn d (β.strandAt q s i) (τ θ) = inBlock d (β.letter q s) i u :=
      ⟨_, turn_strandAt (l := 1) hd β hM hq12 s (by simpa using hθ)⟩
    have h3 (i : Fin n) {x y : ℝ} (h : inBlock d (β.letter q s) i u = ⟨x, y⟩) :
        |r (β.strandAt q s i) θ - (n ^ 2 - x ^ 2 + y)| ≤ κ ∧ |z (β.strandAt q s i) θ - -x| ≤ κ := by
      have h4 := h1 (β.strandAt q s i) θ
      rwa [radius, height, (hu i).trans h] at h4
    refine ⟨fun i hi => ?_, fun h hh => ?_⟩
    · have h4 : inBlock d (β.letter q s) i u = ⟨i.val, 0⟩ := by
        refine Eq.trans ?_ (Complex.ext (by simp) (by simp) : (i.val : ℂ) = ⟨i.val, 0⟩)
        obtain ho | ⟨h, ho⟩ := Option.eq_none_or_eq_some (β.letter q s)
        · rw [ho]
          rfl
        · obtain ⟨h5, h6⟩ := hi h ho
          rw [ho]
          obtain ⟨k, _ | _⟩ := h
          exacts [halfTurn_other _ (fun h => h6 (Fin.ext h)) (fun h => h5 (Fin.ext h)) _,
            halfTurn_other _ (fun h => h5 (Fin.ext h)) (fun h => h6 (Fin.ext h)) _]
      have h5 := h3 i h4
      rw [add_zero, sub_neg_eq_add] at h5
      exact ⟨h5.1.trans (by linarith), h5.2.trans (by linarith)⟩
    · rw [hh] at h3
      obtain ⟨c, σ, hσ, hc, ho, hi⟩ := exists_halfTurn_eq h (3 * u - d)
      obtain ⟨h4, h5⟩ := h3 _ ho
      obtain ⟨h6, h7⟩ := h3 _ hi
      have hc1 : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
      refine ⟨?_, fun h8 => ?_⟩
      · rw [abs_le] at h5 h7 hc1
        rintro i (rfl | rfl) <;> constructor <;> linarith
      · have hn : (h.1 : ℝ) + 2 ≤ n := by exact_mod_cast (by omega : h.1.val + 2 ≤ n)
        have hn0 : (0 : ℝ) < n := by linarith [(Nat.cast_nonneg h.1.val : (0 : ℝ) ≤ _)]
        have h9 : |c| ≤ 1 / (8 * n) + 2 * κ := by
          rw [abs_le] at h5 h7 h8 ⊢
          constructor <;> linarith
        have h10 : 2 * n * |c| ≤ 1 / 4 + 4 * n * κ := by
          refine (mul_le_mul_of_nonneg_left h9 (by positivity)).trans_eq ?_
          field_simp
          ring
        have h11 : 1 - |c| ≤ σ := by nlinarith [sq_abs c, abs_nonneg c]
        have h12 : -((2 * h.1 + 1) * |c|) ≤ (2 * h.1 + 1) * c := by
          nlinarith [neg_abs_le c]
        have h13 : (2 * h.1 + 2) * |c| ≤ 2 * n * |c| := by
          gcongr
          linarith
        rw [abs_le] at h4 h6
        nlinarith

/-- **The strands of blocks at rest.**  Over one half of the circle, and a little beyond, they rest
up to common waves, and of any three of them the middle one is outside of the line through the
others. -/
theorem exists_rest (n : ℕ) {M : ℕ} (hM : 0 < M) {d : ℝ} (hd : d ∈ Icc (1 / 2) (3 / 2)) (b : ℝ)
    (l : ℕ) : ∀ᶠ q : ℕ in atTop, ∀ (β : Blocks n) (r z : Fin n → ℝ → ℝ), β.length = M →
      r = ripple (M * q) b (b ^ 2) (β.radius d) → z = ripple (M * q) b 0 (β.height d) →
      let w (θ : ℝ) : ℝ := Real.cos (2 * (M * q : ℕ) * θ) / (M * q : ℕ)
      ∀ θ ∈ Icc (Real.pi - l * Real.pi / (M * q : ℕ)) (2 * Real.pi + l * Real.pi / (M * q : ℕ)),
        ∀ i, (r i θ + z i θ * Complex.I : ℂ) = (b ^ 2 * w θ : ℝ) + (1 + b * w θ : ℝ) *
          (n ^ 2 - β.slot M i ^ 2 - β.slot M i * Complex.I) := by
  filter_upwards [eventually_ge_atTop (6 * (l + 1))] with q hq β r z hβ hr hz w θ hθ i
  subst hβ
  have hM' : (0 : ℝ) < β.length := by exact_mod_cast hM
  have hq' : (6 : ℝ) * (l + 1) ≤ q := by exact_mod_cast hq
  set τ := θ - Real.sin (4 * (β.length * q : ℕ) * θ) / (4 * (β.length * q : ℕ)) with hτ
  have h1 : β.turn d i τ = (β.slot β.length i).val := by
    have hpi := Real.pi_pos
    obtain ⟨ε, hε⟩ : ∃ ε, ε = l * Real.pi / (β.length * q : ℕ) + Real.pi / (β.length * q : ℕ) :=
      ⟨_, rfl⟩
    have h4 : β.length * (ε / Real.pi) ≤ 1 / 6 := by
      have h5 : β.length * (ε / Real.pi) = (l + 1) / q := by
        rw [hε]
        push_cast
        field_simp
      rw [h5, div_le_div_iff₀ (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]) (by norm_num)]
      linarith
    have h5 : |Real.sin (4 * (β.length * q : ℕ) * θ) / (4 * (β.length * q : ℕ))| ≤
        Real.pi / (β.length * q : ℕ) :=
      (abs_sin_div_le _ _).trans (by gcongr; linarith [Real.two_le_pi])
    rw [abs_le] at h5
    have h6 : β.length - 1 / 6 ≤ β.length * (τ / Real.pi) := by
      have h7 : β.length * ((Real.pi - ε) / Real.pi) ≤ β.length * (τ / Real.pi) := by
        gcongr
        linarith [hθ.1]
      rw [sub_div, div_self hpi.ne'] at h7
      linarith
    have h7 : β.length * (τ / Real.pi) ≤ 2 * β.length + 1 / 6 := by
      have h8 : β.length * (τ / Real.pi) ≤ β.length * ((2 * Real.pi + ε) / Real.pi) := by
        gcongr
        linarith [hθ.2]
      rw [add_div, mul_div_cancel_right₀ _ hpi.ne'] at h8
      linarith
    obtain h | h := le_total (β.length : ℝ) (β.length * (τ / Real.pi))
    · exact turn_eq_slot hd β hM i h h7
    · rw [turn_eq hd β i (by omega) h6 (by linarith), List.getD_eq_default _ _ le_rfl]
      rfl
  have h2 : r i θ = b ^ 2 * w θ + (1 + b * w θ) * (n ^ 2 - (β.slot β.length i : ℕ) ^ 2) := by
    rw [hr, ripple, ← hτ, radius, h1, Complex.natCast_re, Complex.natCast_im]
    ring
  have h3 : z i θ = (1 + b * w θ) * -(β.slot β.length i : ℕ) := by
    rw [hz, ripple, ← hτ, height, h1, Complex.natCast_re]
    ring
  rw [h2, h3]
  push_cast
  ring

end Blocks

end KnotContact.Thin

end
