/-
Closed chains of paths of Green operators.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ClosedWays

/-!
# Closed chains of legs

Static labels go along the legs of a closed way which shrinks, and at the stops between two legs
they may jump. We compare their coherent signs with the complex signs. Each stop has its own Hilbert
space.

## Main result

* `FurtherProofs.InstantonKnot.AreLinearSigns.prod_mul_prod_eq_one`
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A closed chain of legs.** The leg `k` leads from the stop `k` to the next one, with the label
`j k` at its beginning and the label `i (k + 1)` at its end. The signs of the legs, and the ratios
of coherent signs and complex ones for the two labels at each stop, have the product one. -/
theorem AreLinearSigns.prod_mul_prod_eq_one {σ : ℝ} {hσ : σ * σ = 1} {n : ℕ} [NeZero n]
    {H : Fin n → Type*} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)] {R : ∀ k, PathOperator (H k)} {J C r : ∀ k, H k →L[ℝ] H k}
    {f : ∀ k, (unitInterval → H k →L[ℝ] H k) →
      BorderFunction (SquarePaths (H k)) (SquarePaths (H k))}
    (hf : ∀ k, AreLinearSigns hσ (R k) (J k) (C k) (r k) (f k)) {𝓛 : Fin n → Type*}
    {β : ∀ k, 𝓛 k → H k →L[ℝ] H k}
    {τ : ∀ k, 𝓛 k → 𝓛 k → BorderFunction (SquarePaths (H k)) (SquarePaths (H k))}
    (h : ∀ k, IsGreenLine hσ (R k) (β k) (τ k)) {o i j : ∀ k, 𝓛 k} (ho : ∀ k, β k (o k) = r k)
    {p q : ∀ k, unitInterval → H k →L[ℝ] H k} (hp : ∀ k, IsLinearPath (R k) (J k) (C k) (p k))
    (hq : ∀ k, IsLinearPath (R k) (J k) (C k) (q k)) (hi : ∀ k, β k (i k) = p k 0)
    (hj : ∀ k, β k (j k) = q k 0) {a b a' b' : Fin n → ℕ}
    {T : ∀ k, SquarePaths (H k) × (Fin (a k) → ℝ) →L[ℝ] SquarePaths (H k) × (Fin (b k) → ℝ)}
    {T' : ∀ k, SquarePaths (H k) × (Fin (a' k) → ℝ) →L[ℝ] SquarePaths (H k) × (Fin (b' k) → ℝ)}
    (hT : ∀ k, corner (T k) ∈ greenHull σ (R k) (r k) (q k 0) ∧ (T k).IsInvertible)
    (hT' : ∀ k, corner (T' k) ∈ greenHull σ (R k) (r k) (p k 0) ∧ (T' k).IsInvertible)
    (hleg : ∀ k, f k (q k) (T k) = f (k + 1) (p (k + 1)) (T' (k + 1))) {c : Fin n → ℤ}
    (hc : ∀ k, IsPathRatio σ (R k) (J k) (C k) (p k) (q k) (τ k (i k) (j k)) (c k)) :
    (∏ k, c k) *
      ∏ k, τ k (o k) (j k) (T k) * τ (k + 1) (o (k + 1)) (i (k + 1)) (T' (k + 1)) = 1 := by
  let u (k : Fin n) : ℤ := τ k (o k) (i k) (T' k) * f k (p k) (T' k)
  let v (k : Fin n) : ℤ := τ k (o k) (j k) (T k) * f k (q k) (T k)
  have h1 (k : Fin n) : c k = u k * v k :=
    ((hf k).mul_eq (h k) (ho k) (hp k) (hq k) (hi k) (hj k) (hT' k).1 (hT' k).2 (hT k).1 (hT k).2
      (hc k)).symm
  have hu (k : Fin n) : u k * u k = 1 := by
    have h2 := (h k).isSignedLine.orients (o k) (i k)
    rw [ho, hi] at h2
    have h3 := h2.mul_self (hT' k).1 (hT' k).2
    have h4 := ((hf k).orients (hp k)).mul_self (hT' k).1 (hT' k).2
    change τ k (o k) (i k) (T' k) * f k (p k) (T' k) *
      (τ k (o k) (i k) (T' k) * f k (p k) (T' k)) = 1
    linear_combination f k (p k) (T' k) * f k (p k) (T' k) * h3 + h4
  have hv (k : Fin n) : v k * v k = 1 := by
    have h2 := (h k).isSignedLine.orients (o k) (j k)
    rw [ho, hj] at h2
    have h3 := h2.mul_self (hT k).1 (hT k).2
    have h4 := ((hf k).orients (hq k)).mul_self (hT k).1 (hT k).2
    change τ k (o k) (j k) (T k) * f k (q k) (T k) * (τ k (o k) (j k) (T k) * f k (q k) (T k)) = 1
    linear_combination f k (q k) (T k) * f k (q k) (T k) * h3 + h4
  have h2 (k : Fin n) : τ k (o k) (j k) (T k) * τ (k + 1) (o (k + 1)) (i (k + 1)) (T' (k + 1)) =
      v k * u (k + 1) := by
    have h4 := ((hf k).orients (hq k)).mul_self (hT k).1 (hT k).2
    change _ = τ k (o k) (j k) (T k) * f k (q k) (T k) *
      (τ (k + 1) (o (k + 1)) (i (k + 1)) (T' (k + 1)) * f (k + 1) (p (k + 1)) (T' (k + 1)))
    rw [← hleg k]
    linear_combination -(τ k (o k) (j k) (T k) *
      τ (k + 1) (o (k + 1)) (i (k + 1)) (T' (k + 1))) * h4
  have h3 : ∏ k : Fin n, u (k + 1) = ∏ k, u k :=
    Equiv.prod_comp (Equiv.addRight (1 : Fin n)) u
  simp only [h1, h2, Finset.prod_mul_distrib, h3]
  have h4 : (∏ k, u k) * ∏ k, u k = 1 := by rw [← Finset.prod_mul_distrib]; simp [hu]
  have h5 : (∏ k, v k) * ∏ k, v k = 1 := by rw [← Finset.prod_mul_distrib]; simp [hv]
  linear_combination ((∏ k, v k) * ∏ k, v k) * h4 + h5

end FurtherProofs.InstantonKnot
