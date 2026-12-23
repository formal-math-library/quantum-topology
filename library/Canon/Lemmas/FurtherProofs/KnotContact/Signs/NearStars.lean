/-
The sign of all stars.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.FramedStars
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.PlantedPath
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarSegments
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.StarSign

/-!
# The sign of stars

The sign of a star is the product of those of its parts, for all stars with given bounds.  Stars
join it to the problem that is filled at a small scale: first it moves to the planted problem with
the same places and scales, and then these move.

## Main results

* `KnotContact.DiscProblem.HasSign.of_isStar`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace KnotContact.DiscProblem

variable {P : DiscProblem} {k : ℤ} {top : EndOperator} {C : Fin P.arity → EndOperator}
  {r : Fin P.arity → Vec} {n : ℕ} {Q : Fin n → (ℂ → Vec) → ℝ}

/-- **All stars with given bounds** have the product of the signs of their parts. -/
theorem HasSign.of_isStar (hP : P.HasIndex k) (htop : top.IsCap P.radial)
    (hC : ∀ i, (C i).IsCap (r i)) (hends : P.HasEnds top C) (hQ : P.IsFramedBy Q)
    {σ : ℤˣ} (h : P.HasSign top C Q σ) {X : Finset ℂ} (hX : P.IsMarkedBy X) :
    ∃ δ₀ > 0, ∀ δ ∈ Ioo (0 : ℝ) δ₀, ∀ (N : ℕ) (A M : ℝ), ∃ Λ η : ℝ, 0 < η ∧
      ∀ (Z : Fin P.arity → EndProblem) (τ : Fin P.arity → ℤˣ) (y lam ρ : Fin P.arity → ℝ)
        (R : EndProblem) (eU : Fin P.unknowns ⊕ₗ (Σₗ i, Fin (Z i).unknowns) ≃o Fin R.unknowns)
        (eQ : Fin n ⊕ₗ (Σₗ i, Fin (Z i).equations) ≃o Fin R.equations),
        (∀ i, (Z i).IsComparable (C i) (r i) ∧ Even (Z i).unknowns ∧
          (Z i).HasSign (C i) (r i) (τ i) ∧ (Z i).IsPiece N A M δ ∧
          IsClose {-Complex.I} {z | Real.exp (-Λ) * ρ i ≤ lam i * ‖z‖} η (C i).frame (Z i).frame
            (C i).potential (Z i).potential) →
        R.IsOver top → (∀ j, R.image j ∈ discTargets (Fin.elim0 : Fin 0 → ℝ)) →
        P.IsStar X Q Z y lam ρ Λ η R eU eQ → R.HasSign top P.radial (σ * ∏ i, τ i) := by
  have hover {C : EndOperator} {r : Vec} (hC : C.IsCap r) : ∃ R : EndProblem, R.IsOver C :=
    ⟨C.toProblem, hC.isFramed.1, hC.isFramed.2.1, hC.isFramed.2.2.1, 0, fun _ _ => rfl,
      fun _ _ _ => rfl⟩
  obtain ⟨δ₀, hδ₀, hfr⟩ := exists_isFramed_of_isStar hP htop hends hQ hX
  obtain ⟨A₀, hA₀⟩ := hends.exists_isTameFrame hX (hover htop) fun i => hover (hC i)
  obtain ⟨-, hPi, Φ, T, m, hΦ, -, -⟩ := id hP
  obtain ⟨W, E, _, _, _, _, _, _, ⟨𝓡⟩⟩ := htop.exists_realisation
  refine ⟨δ₀, hδ₀, fun δ hδ N A M => ?_⟩
  obtain ⟨Λ₁, η₁, hη₁, hfr⟩ := hfr δ hδ N A M
  -- the bounds of the stars on the way
  set L := max Λ₁ 0
  obtain ⟨η₂, hη₂, hη₂₁, hη₂A⟩ : ∃ η₂ > 0, η₂ ≤ η₁ ∧ 4 * A₀ * η₂ < 1 := by
    refine ⟨min η₁ (1 / (4 * |A₀| + 1)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ 4 * |A₀| * (1 / (4 * |A₀| + 1)) := by
          gcongr
          exacts [le_abs_self _, min_le_right _ _]
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        exact lt_add_one _
  obtain ⟨c₀, hc₀, hc⟩ := hends.exists_isStar_planted (Q := Q) hΦ.injective_puncture hX
    htop.isFramed.1 (fun i => (hC i).isFramed.2.2.1.continuousOn) L hη₂
  set c := min (c₀ / 2) (1 / 2)
  have hc1 : 0 < c := by positivity
  obtain ⟨hap, hstar⟩ := hc c ⟨hc1, (min_le_left _ _).trans_lt (half_lt_self hc₀)⟩
  refine ⟨L - Real.log c, min c η₂, by positivity, fun Z τ y lam ρ R eU eQ hZ hR hi hs => ?_⟩
  have hL : 0 ≤ L := le_max_right _ _
  have hc2 : c ≤ 1 / 2 := min_le_right _ _
  have hL1 : Real.exp (-L) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hL)
  have hexp : Real.exp (-(L - Real.log c)) = c * Real.exp (-L) := by
    rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_log hc1]
  have hρ := hs.radius_pos
  have hin (i) : lam i + |y i - P.puncture i| ≤ c * ρ i := by
    have h1 := mul_le_mul_of_nonneg_left (hs.inner i) (Real.exp_pos (-(L - Real.log c))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, hexp, mul_assoc] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (hρ i).le hL1) hc1.le)
  have hout (i) : Real.exp L * ρ i ≤ c := by
    have h1 := hs.outer i
    rwa [Real.exp_sub, Real.exp_log hc1, div_mul_eq_mul_div, div_le_one hc1] at h1
  have hpl : P.IsPlanting C Z y lam ρ (fun i => Real.exp L * ρ i) c L c := by
    refine ⟨hs.lam_pos, fun i => ?_, fun i => ?_, fun i => le_rfl, hout, hc1, le_rfl, fun i =>
      (hZ i).2.2.2.2.mono (fun z hz => ?_) (min_le_left _ _)⟩
    · linarith [hin i, abs_nonneg (y i - P.puncture i)]
    · linarith [hin i, hs.lam_pos i]
    · have h1 : Real.exp (-L) * ρ i ≤ 2 * lam i * ‖z‖ := hz
      show Real.exp (-(L - Real.log c)) * ρ i ≤ lam i * ‖z‖
      rw [hexp, mul_assoc]
      nlinarith [mul_pos (Real.exp_pos (-L)) (hρ i)]
  obtain ⟨ε₀, hε₀, hfilled⟩ := HasSign.filled hP htop hC hends hQ h
    fun i => ⟨(hZ i).1, (hZ i).2.1, (hZ i).2.2.1⟩
  obtain ⟨ε, hε, hεε₀, hεc, hεi⟩ : ∃ ε > 0, ε < ε₀ ∧ ε < c * Real.exp (-L) ∧
      ∀ i, ε * (2 * c * ρ i) < Real.exp (-L) * lam i := by
    have h1 : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < ε₀ ∧ ε < c * Real.exp (-L) ∧
        ∀ i, ε * (2 * c * ρ i) < Real.exp (-L) * lam i :=
      (eventually_lt_nhds hε₀).and ((eventually_lt_nhds (by positivity)).and (eventually_all.2
        fun i => (by fun_prop : Continuous fun ε : ℝ =>
          ε * (2 * c * ρ i)).continuousAt.eventually_lt_const
            (by simpa using mul_pos (Real.exp_pos (-L)) (hs.lam_pos i))))
    obtain ⟨ε, h2, hε⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin).exists
      (f := 𝓝[>] (0 : ℝ))
    exact ⟨ε, hε, h2⟩
  have hpl₀ : P.IsPlanting C Z P.puncture (fun _ => ε ^ 2) (fun _ => Real.exp (-L) * ε)
      (fun _ => ε) ε L c := by
    have h1 : ε ≤ c := hεc.le.trans (mul_le_of_le_one_right hc1.le hL1)
    have h2 := Real.exp_pos (-L)
    refine ⟨fun i => by positivity, fun i => by nlinarith, fun i => ?_, fun i => ?_, fun i => h1,
      hε, h1, fun i => (hZ i).2.2.2.2.mono (fun z hz => ?_) (min_le_left _ _)⟩
    · rw [sub_self, abs_zero]
      positivity
    · rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    · have h3 : Real.exp (-L) * (Real.exp (-L) * ε) ≤ 2 * ε ^ 2 * ‖z‖ := hz
      show Real.exp (-(L - Real.log c)) * ρ i ≤ lam i * ‖z‖
      have h4 : Real.exp (-L) * Real.exp (-L) ≤ 2 * ε * ‖z‖ :=
        le_of_mul_le_mul_left (by linarith) hε
      rw [hexp]
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * ε)
      linarith [mul_le_mul_of_nonneg_left (hεi i).le h2.le,
        mul_le_mul_of_nonneg_right h4 (hs.lam_pos i).le]
  have ha (t : ℝ) : Real.smoothTransition t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hsmooth (u v : ℝ) : ContDiff ℝ ∞ fun t =>
      (1 - Real.smoothTransition t) * u + Real.smoothTransition t * v :=
    ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
      (Real.smoothTransition.contDiff.mul contDiff_const)
  have key := HasSign.of_planted_path (b := min ε c) (σ := σ * ∏ i, τ i) hP 𝓡 htop.isFramed hends
    hQ hX hA₀ hη₂A hL (fun i => (hZ i).1) hap (fun hpl => hstar (fun i => (hZ i).1.isOver) hpl)
    (fun y lam ρ R eU eQ hR hi hs => hfr Z y lam ρ R eU eQ
      (fun i => ⟨(hZ i).1.isOver, (hZ i).2.2.2.1⟩) hR hi (hs.mono (le_max_left _ _) hη₂₁))
    (fun i => hsmooth _ _) (fun i => hsmooth _ _) (fun i => hsmooth _ _) (hsmooth _ _)
    (lt_min hε hc1) (fun t => ?_) (fun t => hpl₀.segment hpl (ha t)) ?_
  · simp only [Real.smoothTransition.one, sub_self, zero_mul, one_mul, zero_add] at key
    have hst := hstar (fun i => (hZ i).1.isOver) hpl
    refine hst.hasSign_of_isStar 𝓡 htop.isFramed hends hQ hX hA₀ hη₂A hL (fun i => (hZ i).1)
      (fun R eU eQ hR hi hs => hfr Z y lam ρ R eU eQ
        (fun i => ⟨(hZ i).1.isOver, (hZ i).2.2.2.1⟩) hR hi (hs.mono (le_max_left _ _) hη₂₁))
      (hends.isOver_planted hΦ.contDiffOn_potential ⟨htop.isFramed.1, htop.isFramed.2.1,
        htop.isFramed.2.2.1, 0, fun _ _ => rfl, fun _ _ _ => rfl⟩ (fun i => (hZ i).1.isOver)
        hs.lam_pos (hpl.isApart hap) hc1 (hst.totallyReal hX hA₀ hη₂A hL
          fun i => (hZ i).1.isOver.totallyReal)) hR
      (hends.image_planted_mem hPi hs.lam_pos fun i => (hZ i).1.isFramed.1) hi
      (hs.mono ?_ (min_le_right _ _)) key
    linarith [Real.log_nonpos hc1.le (hc2.trans (by norm_num))]
  · nlinarith [(ha t).1, (ha t).2, min_le_left ε c, min_le_right ε c]
  · simp only [Real.smoothTransition.zero, sub_zero, zero_mul, one_mul, add_zero]
    rw [← filled_eq_planted]
    exact hfilled ε ⟨hε, hεε₀⟩

end KnotContact.DiscProblem

end
