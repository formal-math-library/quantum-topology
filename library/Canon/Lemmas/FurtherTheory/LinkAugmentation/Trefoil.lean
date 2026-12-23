import Canon.Lemmas.KnotContact.TrefoilAugmentation

/-!
# The augmentable points of the trefoil

The points of the torus at which the DGA of the right-handed trefoil has an augmentation are all the
zeros of its augmentation polynomial, also those with `λ μ V + U = 0`, which the general lemma leaves
out.
-/

noncomputable section

namespace FurtherTheory.LinkAugmentation

open KnotContact MvPolynomial NgDGA

/-- The four units of a knot form a point of the set exactly when its DGA has an augmentation. -/
theorem coe_mem_augmentationSet_iff {n : ℕ} {w : List (Fin (n - 1) × Bool)} (hw : IsKnotWord n w)
    (lam μ U V : ℂˣ) :
    ![(lam : ℂ), (μ : ℂ), (U : ℂ), (V : ℂ)] ∈ augmentationSet n w ↔
      HasAugmentation (differential n lam μ U V w) := by
  refine ⟨?_, fun h => ⟨hw, lam, μ, U, V, rfl, h⟩⟩
  rintro ⟨-, lam', μ', U', V', he, h⟩
  obtain rfl : lam = lam' := Units.ext (congrFun he 0)
  obtain rfl : μ = μ' := Units.ext (congrFun he 1)
  obtain rfl : U = U' := Units.ext (congrFun he 2)
  obtain rfl : V = V' := Units.ext (congrFun he 3)
  exact h

/-- If `c + μ² = 0` and `U = V μ²`, a root of the quadratic equation of the cord augments the twist of
`σ³`. -/
theorem augments_trefoilTwist_of_eq {K : Type*} [Field K] {c μ U V : Kˣ} {y : K}
    (hc : (c : K) = -(μ : K) ^ 2) (hU : (U : K) = V * μ ^ 2)
    (hy : (c : K) * y ^ 2 + μ * y + (1 - V * μ) = 0) :
    Augments (augWeight (μ : K) U V 2) (trefoilTwist K * scaleTwist ![c, 1])
      (pairChar (-((c : K) * y)) y) := by
  have hμ : (μ : K) ≠ 0 := μ.ne_zero
  have hi : ((c⁻¹ : Kˣ) : K) = -((μ : K) ^ 2)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, hc, inv_neg]
  have hV : (V : K) = (1 + μ * y - (μ * y) ^ 2) / μ := by
    field_simp
    rw [hc] at hy
    linear_combination -hy
  refine (augments_trefoilTwist_iff c μ U V _ y).2 ⟨⟨rfl, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;>
    simp only [hU, hi, hc, hV] <;> field_simp <;> ring

/-- The points at which the DGA of `σ³` has an augmentation are the zeros of the polynomial of the
trefoil in the torus. -/
theorem mem_augmentationSet_trefoilWord_iff (p : Fin 4 → ℂ) :
    p ∈ augmentationSet 2 trefoilWord ↔ (∀ i, p i ≠ 0) ∧ aeval p (trefoilPoly ℂ) = 0 := by
  obtain ⟨h₁, h₂⟩ := augmentationSet_trefoilWord_subset_superset
  constructor
  · intro hp
    refine ⟨?_, h₁ p hp⟩
    obtain ⟨-, lam, μ, U, V, rfl, -⟩ := hp
    simp [Fin.forall_fin_succ]
  · rintro ⟨h0, hp⟩
    by_cases h : aeval p (X 0 * X 1 * X 2 * X 3 * (X 0 * X 1 * X 3 + X 2) : MvPolynomial (Fin 4) ℂ) = 0
    swap
    · exact h₂ p hp h
    have hlin : p 0 * p 1 * p 3 + p 2 = 0 := by simpa [h0] using h
    have hU : p 2 = p 3 * p 1 ^ 2 := by
      rw [aeval_trefoilPoly] at hp
      refine sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
      refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero 2 (h0 2))
      linear_combination -p 1 * hp + (p 1 ^ 2 * (1 - p 3 * p 1) * (p 0 * p 1 * p 3 - p 2) +
        p 2 * (p 2 ^ 2 - p 2 * p 1 + 2 * p 1 ^ 2 * (1 - p 2 * p 3) - p 3 * p 1 ^ 3 +
        p 3 ^ 2 * p 1 ^ 4)) * hlin
    refine (mem_augmentationSet_iff _ _).2 ⟨isKnotWord_trefoilWord, Units.mk0 _ (h0 0),
      Units.mk0 _ (h0 1), Units.mk0 _ (h0 2), Units.mk0 _ (h0 3), ?_, ?_⟩
    · funext i
      fin_cases i <;> rfl
    rw [mk_trefoilWord, isAugmentablePoint_trefoil]
    set c : ℂˣ := Units.mk0 _ (h0 0) * Units.mk0 _ (h0 1) ^ 3 * Units.mk0 _ (h0 3) *
      (Units.mk0 _ (h0 2))⁻¹ with hcdef
    have hc : (c : ℂ) = -(p 1) ^ 2 := by
      have h2 := h0 2
      simp [hcdef]
      field_simp
      linear_combination p 1 ^ 2 * hlin
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim (c : ℂ) (p 1) (1 - p 3 * p 1))
    obtain ⟨y, hy⟩ := exists_quadratic_eq_zero c.ne_zero ⟨s, hs⟩
    exact ⟨_, augments_trefoilTwist_of_eq (by simpa using hc) (by simpa using hU)
      (y := y) (by simp only [Units.val_mk0]; linear_combination hy)⟩

end FurtherTheory.LinkAugmentation
