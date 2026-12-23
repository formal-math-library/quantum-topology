/-
Several half twists of open books with strips.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.LaterTwist
import Canon.Lemmas.FurtherProofs.ContactClass.HalfTwist.Proofs.TwistedStrips

/-!
# Several half twists of open books with strips

Half twists at different times in one twist box are half twists in this box, and each of them adds a
strip to an open book whose strips avoid the box.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.exists_isTwist`: after `m` half twists there are `m`
  strips more.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

open HalfTwist

/-- Single half twists at several times are half twists. -/
theorem HalfTwist.IsTwist.sum {ε' : ℝ} {χ a : ℝ → ℝ} (h : IsTwist 1 ε' χ a) (hε' : 0 < ε') {k : ℕ}
    {ε : ℝ} (hε : (4 * k + 1) * ε' ≤ ε) :
    IsTwist k ε χ fun t => ∑ i ∈ Finset.range k, a (t - (2 * i + 2) * ε') := by
  have hk := mul_nonneg k.cast_nonneg hε'.le
  refine ⟨h.contDiff_cutoff, ContDiff.sum fun i _ => h.contDiff_angle.comp
    (contDiff_id.sub contDiff_const), h.cutoff_eq_one, h.cutoff_eq_zero, h.antitone_cutoff,
    h.neg_half_lt_deriv, fun t u htu => Finset.sum_le_sum fun i _ => h.monotone_angle (by linarith),
    fun t ht => Finset.sum_eq_zero fun i _ => h.angle_eq_zero _ ?_, fun t ht => ?_⟩
  · have := mul_nonneg (i.cast_nonneg (α := ℝ)) hε'.le
    linarith
  · rw [Finset.sum_congr rfl fun i hi => h.angle_eq _ ?_]
    · simp
    · have h1 : ((i + 1 : ℕ) : ℝ) ≤ k := Nat.cast_le.2 (Finset.mem_range.1 hi)
      have h2 := mul_le_mul_of_nonneg_right h1 hε'.le
      push_cast at h2
      linarith

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {s : M → ℂ} {Φ : ℝ × ℂ → M} {ε δ : ℝ} {n d : ℕ}
  {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {ρ : M → ℂ} {F : Fin d → ℝ × ℝ → M}

/-- **Several half twists of open books with strips.**  After `m` half twists in a box off the
strips there are `m` strips more. -/
theorem IsStripBook.exists_isTwist (hB : IsStripBook o T ρ δ F) (hs : IsBookFunction L ρ s)
    (hΦ : IsTwistBox o s Φ ε)
    (hdisj : ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, F i p ∉ Φ '' box ε) (m : ℕ) :
    ∃ (χ a : ℝ → ℝ) (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (ρ' : M → ℂ) (δ' : ℝ)
      (F' : Fin (d + m) → ℝ × ℝ → M), IsTwist m ε χ a ∧ IsBookFunction L' ρ' (twist χ a s Φ ε) ∧
        IsStripBook o T' ρ' δ' F' := by
  obtain ⟨ε', hε', hm⟩ : ∃ ε' : ℝ, 0 < ε' ∧ (4 * m + 4) * ε' = min ε 1 :=
    ⟨min ε 1 / (4 * m + 4), div_pos (lt_min hΦ.pos one_pos) (by positivity),
      mul_div_cancel₀ _ (by positivity)⟩
  have hmε := hm.trans_le (min_le_left ε 1)
  have hm1 := hm.trans_le (min_le_right ε 1)
  obtain ⟨χ, a, h⟩ := HalfTwist.exists_isTwist 1 hε'
  let b : ℕ → ℝ → ℝ := fun k t => ∑ i ∈ Finset.range k, a (t - (2 * i + 2) * ε')
  have hb : ∀ k ≤ m, IsTwist k ε χ (b k) := fun k hk => h.sum hε' (by
    have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hk) hε'.le
    linarith)
  suffices H : ∀ k ≤ m, ∃ (n' : ℕ) (L' : Knot.Link (𝓡 3) M n') (T' : Knot.Tube L') (ρ' : M → ℂ)
      (δ' : ℝ) (F' : Fin (d + k) → ℝ × ℝ → M), IsBookFunction L' ρ' (twist χ (b k) s Φ ε) ∧
        IsStripBook o T' ρ' δ' F' ∧ ∀ i, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, ∀ q ∈ box ε,
          (2 * k + 1) * ε' ≤ q.1 → F' i p ≠ Φ q by
    obtain ⟨n', L', T', ρ', δ', F', h1, h2, -⟩ := H m le_rfl
    exact ⟨χ, b m, n', L', T', ρ', δ', F', hb m le_rfl, h1, h2⟩
  intro k
  induction k with
  | zero =>
    refine fun _ => ⟨n, L, T, ρ, δ, F, ?_, hB,
      fun i p hp q hq _ he => hdisj i p hp ⟨q, hq, he.symm⟩⟩
    simpa only [b, Finset.range_zero, Finset.sum_empty, hΦ.twist_zero] using hs
  | succ k ih =>
    intro hk
    obtain ⟨n', L', T', ρ', δ', F', hs', hB', hF'⟩ := ih (by omega)
    -- the next time
    obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (2 * k + 2) * ε' := ⟨_, rfl⟩
    have hk0 := mul_nonneg (k.cast_nonneg (α := ℝ)) hε'.le
    have hkm : (k + 1) * ε' ≤ m * ε' :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hε'.le
    have hτε : |τ| + ε' ≤ ε := by
      rw [abs_of_pos (by rw [hτ]; positivity)]
      linarith
    have hbτ : ∀ t, |t - τ| < ε' → Complex.exp (b k t * Complex.I) = 1 := fun t ht => by
      have h1 := (h.sum hε' (k := k) le_rfl).angle_eq t (by linarith [(abs_lt.1 ht).1])
      rw [show b k t = _ from h1, Complex.exp_eq_one_iff]
      exact ⟨k, by push_cast; ring⟩
    have hθ : -Complex.exp ((Real.pi - τ : ℝ) * Complex.I) =
        Complex.exp ((-τ : ℝ) * Complex.I) := by
      rw [sub_eq_add_neg, Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring
    have hs'' : IsBookFunction L' (fun x => -(Complex.exp ((Real.pi - τ : ℝ) * Complex.I) * ρ' x))
        fun x => Complex.exp ((-τ : ℝ) * Complex.I) * twist χ (b k) s Φ ε x := by
      simp only [← neg_mul, hθ]
      exact hs'.const_mul (Complex.norm_exp_ofReal_mul_I (-τ))
    obtain ⟨n'', L'', T'', ρ'', H, F'', q, hL, hρ, hB'', -, hq, hF'', hlast, -⟩ :=
      hB'.exists_halfTwist (β := 1 / 4) hs'' (hΦ.later hε' hτε hbτ) h
        (by
          rw [abs_of_pos (by linarith [Real.pi_gt_three])]
          linarith)
        (fun i p hp ⟨r, hr, he⟩ => hF' i p hp _ (addTime_mem_box hτε hr) (by
          rw [addTime_apply]
          linarith [hr.1.1]) he.symm) (by norm_num) le_rfl
    rw [hΦ.twist_later h hε' hτε hbτ] at hL hρ
    have hsum : (fun t => b k t + a (t - τ)) = b (k + 1) := funext fun t => by
      rw [hτ]
      exact (Finset.sum_range_succ _ _).symm
    rw [hsum] at hL hρ
    refine ⟨n'', L'', T'', ρ'', _, F'', ⟨hΦ.contMDiff_twist hs.contMDiff (hb _ hk), fun x => ?_,
      fun x hx => hΦ.surjective_mfderiv_twist (hb _ hk) hs.contMDiff hs.surjective hx,
      fun x hx => ?_⟩, hB'', fun i => ?_⟩
    · change _ ↔ x ∈ L''.carrier
      rw [hL, mem_ofPred_eq, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
    · have h0 : twist χ (b (k + 1)) s Φ ε x ≠ 0 := fun h0 => hx (hL.ge (by simp [h0]))
      have h1 : Complex.exp (-((Real.pi - τ : ℝ) * Complex.I)) *
          Complex.exp ((-τ : ℝ) * Complex.I) = -1 := by
        rw [← Complex.exp_add, ← inv_neg_one, ← Complex.exp_pi_mul_I, ← Complex.exp_neg]
        congr 1
        push_cast
        ring
      rw [hρ, pageFunction, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, mul_div_assoc,
        ← mul_assoc, h1, neg_one_mul, neg_neg, mul_div_cancel₀ _ (by simpa using h0)]
    · induction i using Fin.lastCases with
      | last =>
        intro p hp x hx hτx he
        obtain ⟨r, hr, h1⟩ := hlast.mem_image p hp
        have h2 := congrArg Prod.fst (hΦ.injOn (addTime_mem_box hτε hr) hx (h1.trans he))
        rw [addTime_apply] at h2
        push_cast at hτx
        dsimp only at h2
        linarith [hr.1.2]
      | cast i =>
        intro p hp x hx hτx
        rw [hF'']
        obtain ⟨-, h1, h2, h3, -⟩ := hq i
        push_cast at hτx
        exact hF' i (q i p.1, p.2) ⟨⟨h2.ge.trans (h1.monotone hp.1.1),
          (h1.monotone hp.1.2).trans h3.le⟩, hp.2⟩ x hx (by linarith)

end FurtherProofs.ContactClass
