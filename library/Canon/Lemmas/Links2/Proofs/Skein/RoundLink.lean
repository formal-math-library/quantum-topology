import Canon.Lemmas.Links2.Proofs.Skein.FramedUnlink
import Canon.Other.Proofs.Lemmas.Skein.StatedIsotopy.Closed

/-!
# Rows of round circles of any radii

The proofs about stated tangles use rows of round circles in a horizontal plane with the vertical
framing, `Canon.Skein.roundLink`.  They are official zero-framed unlinks.

## Main results

* `Published2.Links.Skein.isZeroFramedUnlink_roundLink`
-/

noncomputable section

open Real Canon.Skein Canon.Skein.Closure Published2.FramedUnlink
open scoped ContDiff

namespace Published2.Links.Skein

/-- **Every row of disjoint round circles is a zero-framed unlink**: it is isotopic, as a framed
link, to the official `zeroFramedUnlink n` with the same number of components, for all centres,
radii and starting points of the circles. -/
theorem isZeroFramedUnlink_roundLink {n : ℕ} {a k δ : Fin n → ℝ} (hk : ∀ i, 0 < k i)
    (h : ∀ i j, i ≠ j → k i + k j < |a i - a j|) :
    IsZeroFramedUnlink (n := n) (spaceLinkEquiv (roundLink a k δ hk h)).2 := by
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℝ, 0 ≤ c ∧ ∀ i j, i ≠ j → 8 < c * |a i - a j| := by
    obtain ⟨c, hc⟩ := (Set.finite_range fun p : Fin n × Fin n => 9 / |a p.1 - a p.2|).bddAbove
    refine ⟨max c 0, le_max_right _ _, fun i j hij => ?_⟩
    have h0 : 0 < |a i - a j| := (add_pos (hk i) (hk j)).trans (h i j hij)
    have h1 := (div_le_iff₀ h0).1 ((hc ⟨(i, j), rfl⟩).trans (le_max_left c 0))
    linarith
  have hab (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (i j : Fin n) :
      |x * a i + y * (c * a i) - (x * a j + y * (c * a j))| = (x + y * c) * |a i - a j| := by
    rw [← abs_of_nonneg (add_nonneg hx (mul_nonneg hy hc0)), ← abs_mul]
    congr 1
    ring
  have h8 (i j : Fin n) (hij : i ≠ j) : 8 < |c * a i - c * a j| := by
    have h0 := hab 0 1 le_rfl zero_le_one i j
    rw [zero_mul, zero_add, one_mul, zero_mul, zero_add, one_mul, zero_add, one_mul] at h0
    exact h0 ▸ hc i j hij
  let σ : ℝ → ℝ := smoothTransition
  have hσ (s : ℝ) : 0 ≤ 1 - σ s := sub_nonneg.2 (smoothTransition.le_one s)
  have hσ' (s : ℝ) : 0 ≤ σ s := smoothTransition.nonneg s
  let A (s : ℝ) (i : Fin n) : ℝ := (1 - σ s) * a i + σ s * (c * a i)
  let K (s : ℝ) (i : Fin n) : ℝ := (1 - σ s) * k i + σ s * 4
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 := smoothTransition.contDiff.comp contDiff_fst
  have hA (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => A p.1 i :=
    ((contDiff_const.sub hs).mul contDiff_const).add (hs.mul contDiff_const)
  have hK (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => K p.1 i :=
    ((contDiff_const.sub hs).mul contDiff_const).add (hs.mul contDiff_const)
  have ht (i : Fin n) : ContDiff ℝ ∞ fun p : ℝ × ℝ => p.2 + δ i := contDiff_snd.add contDiff_const
  refine (isotopicB_of_vband_ends (u := fun i p => A p.1 i + K p.1 i * sn (p.2 + δ i))
    (w := fun i p => K p.1 i * cn (p.2 + δ i)) (z := fun _ _ => 0)
    (fun i => (hA i).add ((hK i).mul (contDiff_sn.comp (ht i))))
    (fun i => (hK i).mul (contDiff_cn.comp (ht i))) (fun _ => contDiff_const)
    (fun s => isFramedLinkBand_round (A s) (K s) δ (fun i => ?_) fun i j hij => ?_)
    (roundLink a k δ hk h).isFramedLinkBand (circles (fun i => c * a i) δ h8).isFramedLinkBand
    (fun i t => ?_) fun i t => ?_).trans (isZeroFramedUnlink_circles h8)
  · rcases (hσ' s).lt_or_eq with h0 | h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (hσ s) (hk i).le) (mul_pos h0 four_pos)
    · simpa [K, ← h0] using hk i
  · refine lt_of_lt_of_eq ?_ (hab _ _ (hσ s) (hσ' s) i j).symm
    rcases (hσ' s).lt_or_eq with h2 | h2
    · have h0 := mul_le_mul_of_nonneg_left (h i j hij).le (hσ s)
      have h1 := mul_lt_mul_of_pos_left (hc i j hij) h2
      simp only [K]
      linarith
    · simpa [K, ← h2] using h i j hij
  · simp [A, K, σ]
  · simp [A, K, σ]

end Published2.Links.Skein
