/-
Lemmas only: an identity of signed counts gives the triangle inequality for towers.
-/
import Canon.Lemmas.FloerTheory.InfinityTriangle.Convolve

/-!
# Subadditivity from a signed identity of levels

Associativity with signs expresses the composite of the two maps by the two composites of the
count of rectangles with the differentials, with weights in the end generators.  These weights are
absorbed by reweighting the rectangles, so the composite is null homotopic over power series in
`U` and the towers of the middle complex are at most those of the outer two.

## Main results

* `FloerTheory.SignedRectangles.convolve_eq_add_of_level_identity`: the null homotopy.
* `FloerTheory.SignedRectangles.finrank_folded_le_add_of_level_identity`: the inequality.
-/

open FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels Module

noncomputable section

namespace FloerTheory.SignedRectangles

section Ring

variable {R : Type*} [CommRing R] {A B C : Type*}

/-- A differential of a graded complex reverses the sign of the parity. -/
theorem negOnePow_of_isGradedBy {c : A → A → ℤ → R} {M : A → ℤ} (H : IsGradedBy c M) {x y : A}
    {n : ℤ} (h : c x y n ≠ 0) : (M y).negOnePow = -(M x).negOnePow := by
  rw [show M y = M x + (2 * n - 1) by have := H.degree_eq x y n h; omega, Int.negOnePow_add,
    Int.negOnePow_sub, Int.negOnePow_two_mul, Int.negOnePow_one]
  simp

/-- A convolution vanishes on a row where its first factor does. -/
theorem convolve_eq_zero_of_row {c : A → B → ℤ → R} (d : B → C → ℤ → R) {x : A}
    (h : ∀ y k, c x y k = 0) (z : C) (n : ℤ) : convolve c d x z n = 0 := by
  simp [convolve, h]

/-- A weight that on the support of the first factor is determined by the ends comes out of the
convolution. -/
theorem convolve_weight_right [Finite B] (c : A → B → ℤ → R) (h : B → C → ℤ → R) (φ : B → C → R) {x : A}
    {z : C} {r : R} (hφ : ∀ q k, c x q k ≠ 0 → φ q z = r) (n : ℤ) :
    convolve c (fun q z k => φ q z * h q z k) x z n = r * convolve c h x z n := by
  have := Fintype.ofFinite B
  simp only [convolve, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hc : c x q k = 0
  · simp [hc]
  · rw [hφ q k hc]
    ring

/-- A weight that on the support of the second factor is determined by the ends comes out of the
convolution. -/
theorem convolve_weight_left [Finite B] (h : A → B → ℤ → R) (c : B → C → ℤ → R) (φ : A → B → R) {x : A}
    {z : C} {r : R} (hφ : ∀ q k, c q z k ≠ 0 → φ x q = r) (n : ℤ) :
    convolve (fun x q k => φ x q * h x q k) c x z n = r * convolve h c x z n := by
  have := Fintype.ofFinite B
  simp only [convolve, finsum_eq_sum_of_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun k _ => ?_
  by_cases hc : c q z (n - k) = 0
  · simp [hc]
  · rw [hφ q _ hc]
    ring

/-- **The null homotopy.**  A level identity with weights in the ends makes the composite null
homotopic, by the rectangles with a weight `φ` that the two differentials transport to the ratios
of the given weights. -/
theorem convolve_eq_add_of_level_identity [Finite A] [Finite C] {cA : A → A → ℤ → R} {cC : C → C → ℤ → R}
    {f : A → B → ℤ → R} {g : B → C → ℤ → R} {h : A → C → ℤ → R} (u : A → C → Rˣ)
    (a b φ : A → C → R)
    (hid : ∀ x z n, 0 ≤ n → (u x z : R) * convolve f g x z n + a x z * convolve cA h x z n +
      b x z * convolve h cC x z n = 0)
    (hA : ∀ x q z k, cA x q k ≠ 0 → (u x z : R) * φ q z = -a x z)
    (hC : ∀ x q z k, cC q z k ≠ 0 → (u x z : R) * φ x q = -b x z)
    (x : A) (z : C) (n : ℤ) (hn : 0 ≤ n) :
    convolve f g x z n = convolve (fun x z k => φ x z * h x z k) cC x z n +
      convolve cA (fun x z k => φ x z * h x z k) x z n := by
  rw [convolve_weight_right cA h φ (r := ↑(u x z)⁻¹ * -a x z) fun q k hk => ?_,
    convolve_weight_left h cC φ (r := ↑(u x z)⁻¹ * -b x z) fun q k hk => ?_]
  · linear_combination ↑(u x z)⁻¹ * hid x z n hn -
      convolve f g x z n * (u x z).inv_mul
  · rw [← hC x q z k hk, Units.inv_mul_cancel_left]
  · rw [← hA x q z k hk, Units.inv_mul_cancel_left]

end Ring

variable {K : Type*} [Field K]

/-- **The inequality from signed associativity.**  Chain maps, a level identity with weights in
the ends and the triangular shape at multiplicity zero bound the towers of the middle complex of
a triangle by those of the outer two. -/
theorem finrank_folded_le_add_of_level_identity {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {cA : A → A → ℤ → K} {cB : B → B → ℤ → K} {cC : C → C → ℤ → K}
    {MA : A → ℤ} {MB : B → ℤ} {MC : C → ℤ}
    (hA : IsGradedBy cA MA) (hB : IsGradedBy cB MB) (hC : IsGradedBy cC MC)
    (posA : ∀ x y n, n < 0 → cA x y n = 0) (posB : ∀ x y n, n < 0 → cB x y n = 0)
    (posC : ∀ x y n, n < 0 → cC x y n = 0)
    (sqA : ∀ v, foldedDifferential cA (foldedDifferential cA v) = 0)
    (sqB : ∀ v, foldedDifferential cB (foldedDifferential cB v) = 0)
    (f : A → B → ℤ → K) (g : B → C → ℤ → K) (h : A → C → ℤ → K)
    (hf : ∀ x y n, 0 ≤ n → convolve f cB x y n = convolve cA f x y n)
    (hg : ∀ x y n, 0 ≤ n → convolve g cC x y n = convolve cB g x y n)
    (u : A → C → Kˣ) (a b φ : A → C → K)
    (hid : ∀ x z n, 0 ≤ n → (u x z : K) * convolve f g x z n + a x z * convolve cA h x z n +
      b x z * convolve h cC x z n = 0)
    (hφA : ∀ x q z k, cA x q k ≠ 0 → (u x z : K) * φ q z = -a x z)
    (hφC : ∀ x q z k, cC q z k ≠ 0 → (u x z : K) * φ x q = -b x z)
    (e : A ⊕ C ≃ B) (r : A ⊕ C → A ⊕ C → Prop) [IsStrictOrder (A ⊕ C) r]
    (f_diag : ∀ x, f x (e (Sum.inl x)) 0 ≠ 0)
    (f_low : ∀ x z, z ≠ x → f x (e (Sum.inl z)) 0 ≠ 0 → r (Sum.inl z) (Sum.inl x))
    (g_diag : ∀ y, g (e (Sum.inr y)) y 0 ≠ 0)
    (g_low : ∀ y z, z ≠ y → g (e (Sum.inr y)) z 0 ≠ 0 → r (Sum.inr z) (Sum.inr y))
    (d_low : ∀ y x, cB (e (Sum.inr y)) (e (Sum.inl x)) 0 ≠ 0 → r (Sum.inl x) (Sum.inr y))
    (h_low : ∀ x y, h x y 0 ≠ 0 → r (Sum.inr y) (Sum.inl x)) :
    finrank K (LinearMap.ker (foldedDifferential cB)) +
        finrank K (LinearMap.range (foldedDifferential cA)) +
          finrank K (LinearMap.range (foldedDifferential cC)) ≤
      finrank K (LinearMap.ker (foldedDifferential cA)) +
        finrank K (LinearMap.ker (foldedDifferential cC)) +
          finrank K (LinearMap.range (foldedDifferential cB)) :=
  InfinityTriangle.finrank_folded_le_add_of_convolve hA hB hC posA posB posC sqA sqB f g
    (fun x z k => φ x z * h x z k) hf hg (convolve_eq_add_of_level_identity u a b φ hid hφA hφC)
    e r f_diag f_low g_diag g_low d_low fun x y hxy => h_low x y (right_ne_zero_of_mul hxy)

end FloerTheory.SignedRectangles
