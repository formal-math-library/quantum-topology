/-
The energy of solutions on the quiet pieces of the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmPieces

/-!
# The energy on quiet pieces

A solution on a four-manifold with ends, up to a time on some of the ends, has little energy on all
windows of length one of a piece of an end.  Then its energy on a window of this piece decreases
exponentially with the distance from the ends of the piece.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_lintegral_piece_le`
-/

open scoped Manifold ContDiff ENNReal Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {P : Perturbation F} {R : ℝ}

/-- **The energy on quiet pieces** of the ends decreases exponentially. -/
theorem exists_lintegral_piece_le (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
    (hN : ∀ k, (N k).term.IsRegular) (hc : ∀ k, ConnectedSpace (N k).Slice) :
    ∃ e : ℝ≥0∞, 0 < e ∧ ∃ δ > 0, ∃ C > 0, ∃ r : ℝ, ∀ (Z : Set κ) (t₀ : ℝ) A S,
      F.IsConnection A → (∀ x ∈ W.beforeOn Z t₀, P.equation A x = 0) →
      W.IsQuietBefore Z t₀ A S e → ∀ k a b, r ≤ a → a + r ≤ b → (k ∈ Z → b ≤ t₀) →
        (∀ j : ℕ, (k, j) ∈ S → j + 1 ≤ a ∨ b < j) → ∀ c, a + 1 ≤ c → c + 2 ≤ b →
          ∫⁻ x in W.piece k (Ico c (c + 1)), F.endDensity W.time A x ∂T.volume ≤
            ENNReal.ofReal (C * Real.exp (-δ * min (c - a) (b - (c + 1)))) := by
  choose ε₁ hε₁ δ₁ hδ₁ C₁ hC₁ r₁ h₁ using fun k =>
    haveI := hc k; SliceTerm.exists_norm_sub_le_of_calm (hN k)
  have hmin {f : κ → ℝ} (hf : ∀ k, 0 < f k) : ∃ e > 0, ∀ k, e ≤ f k := by
    have h : ∀ᶠ e : ℝ in 𝓝[>] 0, ∀ k, e ≤ f k :=
      nhdsWithin_le_nhds (eventually_all.2 fun k => eventually_le_nhds (hf k))
    exact (h.and self_mem_nhdsWithin).exists.imp fun e h => ⟨h.2, h.1⟩
  have hmax (f : κ → ℝ) (m : ℝ) : ∃ c, (∀ k, f k ≤ c) ∧ m < c :=
    ((eventually_all.2 fun k => eventually_ge_atTop (f k)).and (eventually_gt_atTop m)).exists
  obtain ⟨e, he, he'⟩ := hmin hε₁
  obtain ⟨δ, hδ, hδ'⟩ := hmin hδ₁
  obtain ⟨C, hC, hC0⟩ := hmax (fun k => C₁ k ^ 2 * (N k).frame.volume.real univ) 0
  obtain ⟨r, hr, hr0⟩ := hmax r₁ (max R 0)
  have h0 := (le_max_right R 0).trans_lt hr0
  refine ⟨ENNReal.ofReal (e / 2), by simpa using he, 2 * δ, by positivity, C, hC0, r,
    fun Z t₀ A S hA hA0 hS k a b ha hab hb h c hac hcb => ?_⟩
  have hσ := W.sign_mul_self k
  have hmul (t : ℝ) : ε k * (ε k * t) = t := by rw [← mul_assoc, hσ, one_mul]
  obtain ⟨D, hD, -, hDe⟩ := exists_isSolutionOn_piece (R := max R 0)
    (fun A hA t y h => hP k A hA t y ((le_max_left _ _).trans_lt h)) hA (le_max_right _ _) hr0
      (fun t ht => ha.trans (le_of_lt ht.1)) fun x hx => hA0 x (W.piece_subset_beforeOn
        (fun hk t ht => lt_of_lt_of_le (show t ∈ Ioo a b from ht).2 (hb hk)) hx)
  obtain ⟨X, -, g, -, hg⟩ := h₁ k D (ε k) a b hσ hD
    ((add_le_add_right (hr k) a).trans hab) fun t hat htb => by
      refine le_trans ?_ (he' k)
      refine (ENNReal.ofReal_le_ofReal_iff he.le).1 ((hDe _ _ (ha.trans hat) (lt_add_one t).le
        ).trans_le ((hS.lintegral_piece_le h (h0.le.trans ha) hat htb hb).trans_eq ?_))
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      congr 1
      ring
  rw [← hDe c (c + 1) (by linarith) (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  set m := min (c - a) (b - (c + 1))
  have h2 : ∀ s ∈ Icc c (c + 1), (N k).bundle.sliceEnergy D (ε k * s) ≤
      C * Real.exp (-(2 * δ) * m) := fun s hs => by
    have h3 : m ≤ min (s - a) (b - s) := min_le_min (by linarith [hs.1]) (by linarith [hs.2])
    have h4 : 0 ≤ m := le_min (by linarith) (by linarith)
    rw [hD.sliceEnergy_eq (show ε k * (ε k * s) ∈ Ioo a b by
      rw [hmul]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
    refine (integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg _)
      (integrable_const ((C₁ k * Real.exp (-δ * m)) ^ 2)) (ae_of_all _ fun y => ?_)).trans ?_
    · refine pow_le_pow_left₀ (norm_nonneg _)
        ((hg s ⟨by linarith [hs.1], by linarith [hs.2]⟩ y).1.trans ?_) 2
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hC₁ k).le
      nlinarith [hδ' k, hδ₁ k]
    · rw [integral_const, smul_eq_mul, mul_pow, ← Real.exp_nat_mul, ← mul_assoc,
        mul_comm ((N k).frame.volume.real univ)]
      refine (mul_le_mul_of_nonneg_right (hC k) (Real.exp_pos _).le).trans_eq ?_
      congr 2
      push_cast
      ring
  refine (intervalIntegral.integral_mono_on (by linarith) ?_ intervalIntegrable_const h2).trans_eq
    ?_
  · exact (hD.isConnection.continuous_sliceEnergy.comp (continuous_const_mul _)).intervalIntegrable
      _ _
  · simp

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
