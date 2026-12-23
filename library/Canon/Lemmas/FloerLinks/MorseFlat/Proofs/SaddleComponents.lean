/-
The components of the links before and after a saddle.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.Proofs.SaddleEvent

/-!
# Components at a saddle

In the window of a saddle every component of the links at both ends leaves the disc: over the disc
the links are graphs over one coordinate, which contain no closed curve.

## Main results

* `FloerLinks.MorseFlat.IsSaddleSlab.exists_notMem_roundDisc`
-/

open Set FoamCat Knot
open scoped Manifold

noncomputable section

namespace FloerLinks.MorseFlat

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

/-- A component of a link does not lie on a curve in the plane over which one coordinate determines
the square of the other, which is nowhere nought. -/
theorem false_of_sq_eq {n : ℕ} (K : Link 𝓘(ℝ, R3) R3 n) (i : Fin n) {k l : Fin 3}
    (hkl : ∀ j, j = k ∨ j = l ∨ j = 2) (h2 : ∀ u, K i u 2 = 0) (hl : ∀ u, K i u l ≠ 0)
    (hdet : ∀ u v, K i u k = K i v k → K i u l ^ 2 = K i v l ^ 2) : False := by
  have hc : ∀ j, Continuous fun u => K i u j := fun j =>
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (K.contMDiff i).continuous
  obtain ⟨u, hu⟩ : (0 : ℝ) ∈ range fun u => K i (u + Real.pi) k - K i u k := by
    have hp : K i (0 + Real.pi + Real.pi) = K i 0 := by
      rw [zero_add, ← two_mul, ← zero_add (2 * Real.pi)]
      exact K.periodic' i 0
    have hcont : Continuous fun u => K i (u + Real.pi) k - K i u k :=
      ((hc k).comp (continuous_add_const Real.pi)).sub (hc k)
    rcases le_total (K i (0 + Real.pi) k) (K i 0 k) with h | h
    · exact mem_range_of_exists_le_of_exists_ge hcont ⟨0, sub_nonpos.2 h⟩
        ⟨0 + Real.pi, by simpa only [hp] using sub_nonneg.2 h⟩
    · exact mem_range_of_exists_le_of_exists_ge hcont
        ⟨0 + Real.pi, by simpa only [hp] using sub_nonpos.2 h⟩ ⟨0, sub_nonneg.2 h⟩
  have hu : K i (u + Real.pi) k = K i u k := sub_eq_zero.1 hu
  have hul : K i (u + Real.pi) l = K i u l := by
    refine (sq_eq_sq_iff_eq_or_eq_neg.1 (hdet _ _ hu)).resolve_right fun h => ?_
    obtain ⟨v, hv⟩ : (0 : ℝ) ∈ range fun u => K i u l := by
      rcases le_total (K i u l) 0 with h' | h'
      · exact mem_range_of_exists_le_of_exists_ge (hc l) ⟨u, h'⟩ ⟨u + Real.pi, by
          simpa only [h] using neg_nonneg.2 h'⟩
      · exact mem_range_of_exists_le_of_exists_ge (hc l) ⟨u + Real.pi, by
          simpa only [h] using neg_nonpos.2 h'⟩ ⟨u, h'⟩
    exact hl v hv
  obtain ⟨-, m, hm⟩ := K.injective' i i (u + Real.pi) u (by
    ext j
    rcases hkl j with rfl | rfl | rfl
    exacts [hu, hul, (h2 _).trans (h2 _).symm])
  have hm : (1 : ℝ) = 2 * m := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  have : (1 : ℤ) = 2 * m := by exact_mod_cast hm
  omega

variable {n₀ n₁ : ℕ} {K₀ : Link 𝓘(ℝ, R3) R3 n₀} {K₁ : Link 𝓘(ℝ, R3) R3 n₁}
  {P : LinkCobordism K₀ K₁} {t ε r : ℝ} {w θ : ℝ → ℝ}

/-- The level over the last end. -/
theorem IsSaddleSlab.mem_last_iff (h : IsSaddleSlab P.toSlab t ε r w θ) {y : R3}
    (hy : y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2) :
    y ∈ K₁.carrier ↔ y 2 = 0 ∧ w (y 0 ^ 2 + y 1 ^ 2) * θ 1 = y 0 ^ 2 - y 1 ^ 2 + ε := by
  rw [← Link.image_toPeriodOne, ← P.toSlab.slice_one.1]
  exact h.shape 1 (right_mem_Icc.2 zero_le_one) y hy

/-- **Every component leaves the disc**, before and after the saddle. -/
theorem IsSaddleSlab.exists_notMem_roundDisc (h : IsSaddleSlab P.toSlab t ε r w θ) :
    (∀ i, ∃ u, planeProj (K₀ i u) ∉ roundDisc 0 r) ∧
      ∀ i, ∃ u, planeProj (K₁ i u) ∉ roundDisc 0 r := by
  obtain ⟨L, hL0, hL1, hL⟩ := h.weight_lipschitz
  have hε := h.eps_pos
  have hεr := h.eps_le
  -- the equation determines each square by the other
  have key : ∀ a ∈ Icc (0 : ℝ) (2 * ε), ∀ s x y : ℝ, ∀ p q, w p * a = s + x + ε →
      w q * a = s + y + ε → |p - q| = |x - y| → x = y := fun a ha s x y p q hp hq hpq => by
    have h₁ : x - y = (w p - w q) * a := by linarith
    have h₂ : |x - y| ≤ L * |x - y| * (2 * ε) := by
      conv_lhs => rw [h₁, abs_mul, abs_of_nonneg ha.1]
      exact mul_le_mul (hpq ▸ hL p q) ha.2 ha.1 (by positivity)
    exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm (by nlinarith [abs_nonneg (x - y)])
      (abs_nonneg _)))
  have mem : ∀ {n : ℕ} (K : Link 𝓘(ℝ, R3) R3 n) i u, K i u ∈ K.carrier := fun K i u =>
    mem_iUnion.2 ⟨i, u, rfl⟩
  constructor <;> intro i <;> by_contra! hn
  · have hy := fun u => (h.mem_first_iff (mem_roundDisc_zero_iff.1.1 (hn u))).1 (mem K₀ i u)
    obtain ⟨ha, hlt, -⟩ := h.level_mem 0 (left_mem_Icc.2 zero_le_one)
    refine false_of_sq_eq K₀ i (k := 0) (l := 1) (by decide) (fun u => (hy u).1) (fun u hu => ?_)
      fun u v huv => ?_
    · have := (hy u).2
      rw [hu] at this
      have := mul_le_of_le_one_left ha.1 (h.weight_mem (K₀ i u 0 ^ 2 + 0 ^ 2)).2
      nlinarith [hlt h.time_mem.1, sq_nonneg (K₀ i u 0)]
    · refine neg_injective (key _ ha (K₀ i u 0 ^ 2) _ _ _ _ (by linarith [(hy u).2])
        (by rw [huv]; linarith [(hy v).2]) ?_)
      rw [huv, add_sub_add_left_eq_sub, neg_sub_neg, abs_sub_comm]
  · have hy := fun u => (h.mem_last_iff (mem_roundDisc_zero_iff.1.1 (hn u))).1 (mem K₁ i u)
    obtain ⟨ha, -, hlt⟩ := h.level_mem 1 (right_mem_Icc.2 zero_le_one)
    refine false_of_sq_eq K₁ i (k := 1) (l := 0) (by decide) (fun u => (hy u).1) (fun u hu => ?_)
      fun u v huv => ?_
    · have := (hy u).2
      rw [hu, zero_pow two_ne_zero, zero_add] at this
      rcases le_total (K₁ i u 1 ^ 2) (r ^ 2 / 4) with hle | hle
      · rw [h.weight_one _ (sq_nonneg _) hle] at this
        linarith [hlt h.time_mem.2, sq_nonneg (K₁ i u 1)]
      · linarith [mul_nonneg (h.weight_mem (K₁ i u 1 ^ 2)).1 ha.1]
    · refine key _ ha (-K₁ i u 1 ^ 2) _ _ _ _ (by linarith [(hy u).2])
        (by rw [huv]; linarith [(hy v).2]) ?_
      rw [huv, add_sub_add_right_eq_sub]

end FloerLinks.MorseFlat
