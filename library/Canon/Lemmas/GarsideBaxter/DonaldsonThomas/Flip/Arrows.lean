import Canon.Lemmas.Cluster.FlipTropicalSeed

/-!
# The arrows at a centre of the next step of a flip

In the tropical seed after `i` steps of a flip, a centre of the step `i + 1` has arrows to its two
neighbours on its line and from the two neighbours off its line, and no others.

## Main statements

* `GarsideBaxter.DonaldsonThomas.form_stepVector_after`: the form of a centre of the next step
  with every vertex.
-/

open Cluster Cluster.FlipSeed

namespace GarsideBaxter.DonaldsonThomas

variable {L : Type*} [AddCommGroup L] {ω : L →+ L →+ ℤ} {e : ℤ × ℤ → L} {m : ℤ}

/-- The two vertices of a square on the line of its centre, less the other two. -/
def squareArrows (k p : ℤ × ℤ) : ℤ :=
  ind (p.1 = k.1 ∧ (p.2 = k.2 - 1 ∨ p.2 = k.2 + 1)) - ind (p.1 = k.1 + 2 ∧ p.2 = k.2 + 1) -
    ind (p.1 = k.1 - 2 ∧ p.2 = k.2 - 1)

/-- The pairing of a centre of the next step with the segments on its line. -/
private theorem segmentPairing_afterData_self {i : ℤ} (hi : 0 ≤ i) (him : i + 1 ≤ m - 1) {σ y x : ℤ}
    (hk : InStep m (i + 1) (σ, y)) (hp : InQuad m (σ, x)) :
    (afterData m i (σ, x)).1 * segmentPairing σ ((y - i) / 2) (i + 1) (σ)
      (afterData m i (σ, x)).2.1 (afterData m i (σ, x)).2.2 =
        squareArrows (σ, y) (σ, x) := by
  simp only [InQuad, InStep, afterData] at hk hp ⊢
  generalize hd : (if i < x ∨ x < -i then _ else _ : ℤ × ℤ × ℕ) = d
  split_ifs at hd
  all_goals subst hd
  all_goals simp only [squareArrows, segmentPairing, ind, true_and]
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

/-- The pairing of a centre of the next step with the segments on the next line. -/
private theorem segmentPairing_afterData_add {i : ℤ} (hi : 0 ≤ i) (him : i + 1 ≤ m - 1) {σ y x : ℤ}
    (hk : InStep m (i + 1) (σ, y)) (hp : InQuad m (σ + 2, x)) :
    (afterData m i (σ + 2, x)).1 * segmentPairing σ ((y - i) / 2) (i + 1) (σ + 2)
      (afterData m i (σ + 2, x)).2.1 (afterData m i (σ + 2, x)).2.2 =
        squareArrows (σ, y) (σ + 2, x) := by
  simp only [InQuad, InStep, afterData] at hk hp ⊢
  generalize hd : (if i < x ∨ x < -i then _ else _ : ℤ × ℤ × ℕ) = d
  split_ifs at hd
  all_goals subst hd
  all_goals simp only [squareArrows, segmentPairing, ind, true_and]
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

/-- The pairing of a centre of the next step with the segments on the line before. -/
private theorem segmentPairing_afterData_sub {i : ℤ} (hi : 0 ≤ i) (him : i + 1 ≤ m - 1) {σ y x : ℤ}
    (hk : InStep m (i + 1) (σ, y)) (hp : InQuad m (σ - 2, x)) :
    (afterData m i (σ - 2, x)).1 * segmentPairing σ ((y - i) / 2) (i + 1) (σ - 2)
      (afterData m i (σ - 2, x)).2.1 (afterData m i (σ - 2, x)).2.2 =
        squareArrows (σ, y) (σ - 2, x) := by
  simp only [InQuad, InStep, afterData] at hk hp ⊢
  generalize hd : (if i < x ∨ x < -i then _ else _ : ℤ × ℤ × ℕ) = d
  split_ifs at hd
  all_goals subst hd
  all_goals simp only [squareArrows, segmentPairing, ind, true_and]
  all_goals (try simp (disch := omega) only [if_pos, if_neg])
  all_goals (try split_ifs)
  all_goals omega

/-- The pairing of a centre of the next step with the segments of the seed. -/
theorem segmentPairing_afterData {i : ℤ} (hi : 0 ≤ i) (him : i + 1 ≤ m - 1) {σ y τ x : ℤ}
    (hk : InStep m (i + 1) (σ, y)) (hp : InQuad m (τ, x))
    (hτ : τ = σ ∨ τ = σ + 2 ∨ τ = σ - 2) :
    (afterData m i (τ, x)).1 * segmentPairing σ ((y - i) / 2) (i + 1) τ
      (afterData m i (τ, x)).2.1 (afterData m i (τ, x)).2.2 = squareArrows (σ, y) (τ, x) := by
  rcases hτ with rfl | rfl | rfl
  exacts [segmentPairing_afterData_self hi him hk hp, segmentPairing_afterData_add hi him hk hp,
    segmentPairing_afterData_sub hi him hk hp]

/-- **The form of a centre of the next step with every vertex.** -/
theorem form_stepVector_after (h : IsQuadSeed ω e m) {i : ℤ} (hi : 0 ≤ i) (him : i + 1 ≤ m - 1)
    {k p : ℤ × ℤ} (hk : InStep m (i + 1) k) (hp : InQuad m p) :
    ω (stepVector e (i + 1) k) (after e m i p) = 2 * squareArrows k p := by
  rw [after, form_stepVector_value h (by omega) hk _ _ fun t ht =>
    inQuad_afterData hi (by omega) hp ht]
  have hsum : ∑ t ∈ Finset.range (afterData m i p).2.2,
      rowPairing k.1 ((k.2 - (i + 1) + 1) / 2) (i + 1) (p.1, (afterData m i p).2.1 + t) =
      segmentPairing k.1 ((k.2 - i) / 2) (i + 1) p.1 (afterData m i p).2.1
        (afterData m i p).2.2 := by
    rw [show (k.2 - (i + 1) + 1) = k.2 - i by ring]
    have key : ∀ (b c τ : ℤ) (n : ℕ), ∑ t ∈ Finset.range n, ind (p.1 = τ ∧ b + (t : ℤ) = c) =
        ind (p.1 = τ ∧ b ≤ c ∧ c < b + n) := fun b c τ n => sum_range_ind _ b c n
    simp only [rowPairing, segmentPairing, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, key]
  rw [hsum]
  obtain ⟨τ, x⟩ := p
  obtain ⟨σ, y⟩ := k
  dsimp only
  rcases (by omega : (τ = σ ∨ τ = σ + 2 ∨ τ = σ - 2) ∨
    (τ ≠ σ ∧ τ ≠ σ + 2 ∧ τ ≠ σ - 2)) with hτ | ⟨h1, h2, h3⟩
  · rw [segmentPairing_afterData hi him hk hp hτ]
  · simp [squareArrows, segmentPairing, ind, h1, h2, h3]

end GarsideBaxter.DonaldsonThomas
