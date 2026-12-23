/-
Sequences of monopoles on four-manifolds with ends have broken limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.EndRetraction
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaks.Energy
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.BrokenLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.LocalLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.OneEnd
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Patching

/-!
# Broken limits

Monopoles of bounded energy on a four-manifold with cylindrical ends have a subsequence which
converges on compact sets after gauge transformations.  At each end finitely many trajectories are
lost.  The energy is bounded if the dimension and the classes of the limits are given.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.IsCylindrical.exists_isBrokenLimit`: bounded
  energy.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.HasRegularSlices.exists_isBrokenLimit`: one
  dimension.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ}
  [I.Boundaryless] [T2Space M]

/-- **Limits near all points** give a limit on the whole manifold. -/
theorem Ends.exists_tendstoGauge [SigmaCompactSpace M] (W : S.Ends N ε) {u : ℕ → M → PairSpace}
    (hu : ∀ n, S.pairs.IsSmooth (u n))
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x, S.HasLocalLimit (fun n => u (φ n)) x) :
    ∃ (ψ : ℕ → ℕ) (g : ℕ → M → ℂ) (a : M → PairSpace), StrictMono ψ ∧
      S.TendstoGauge (u ∘ ψ) g a := by
  have hτ : Continuous W.time := W.isEndSystem.contMDiff.continuous
  have hint (m : ℕ) : {x | W.time x ≤ (m : ℝ) + 1} ⊆
      interior {x | W.time x ≤ ((m + 1 : ℕ) : ℝ) + 1} := by
    intro x hx
    have h1 : W.time x ≤ (m : ℝ) + 1 := hx
    refine interior_maximal (t := {y | W.time y < (m : ℝ) + 2}) (fun y hy => ?_)
      (isOpen_lt hτ continuous_const) (show W.time x < (m : ℝ) + 2 by linarith)
    have h2 : W.time y < (m : ℝ) + 2 := hy
    show W.time y ≤ ((m + 1 : ℕ) : ℝ) + 1
    push_cast
    linarith
  choose r hr hr1 hr2 using fun m : ℕ => W.isEndSystem.exists_retraction
    (R := (m : ℝ) + 1) (by positivity)
  obtain ⟨ψ, g, a, hψ, hg, ha, hl⟩ := exists_gauge_convergesSmoothly S
    (C := fun m => {x | W.time x ≤ (m : ℝ) + 1}) (fun m => W.isEndSystem.isCompact_le _)
    hint
    (iUnion_eq_univ_iff.2 fun x => (exists_nat_ge (W.time x)).imp fun m hm =>
      show W.time x ≤ (m : ℝ) + 1 by linarith) hr (fun m x hx => hr1 m x hx)
    (fun m x => (hr2 m x).trans_eq (by push_cast; ring)) hu fun x φ hφ => h φ hφ x
  exact ⟨ψ, g, a, hψ, fun n => (hg n).1, fun n => (hg n).2, ha, hl⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] {Λ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [NormedAddCommGroup Ψ] {P : S.Family Λ} {W : S.Ends N ε} {C : Λ → (M → PairSpace) → Ψ}

/-- **Broken limits.**  Solutions of bounded energy, with parameters in a compact set, have a broken
limit. -/
theorem Family.IsCylindrical.exists_isBrokenLimit [Finite κ] (hP : P.IsCylindrical W)
    (hN : ∀ k, (N k).IsRegular) {K : Set Λ} (hK : IsCompact K) {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, (P.problem C).IsSolution (z n) ∧ (z n).1 ∈ K) (hE : ∃ R₀, ∀ R ≥ R₀, ∃ B : ℝ, ∀ n,
      ∫ y in {y | W.time y ≤ R}, (S.energyDensity (fun y => ((z n).2 y).fst) y +
        ‖((z n).2 y).snd‖ ^ 4) ∂T.volume ≤ B ∧ ∀ k (s : ℝ), ∫ t in R..s, fieldInner (N k).frame
          ((W.toEnd k).gradient (z n).2 (ε k * t)) ((W.toEnd k).gradient (z n).2 (ε k * t)) ≤ B) :
    ∃ (φ : ℕ → ℕ) (l₀ : Λ) (g : ℕ → M → ℂ) (a : M → PairSpace) (t₀ : ℝ) (m : κ → ℕ),
      StrictMono φ ∧ Tendsto (fun n => (z (φ n)).1) atTop (𝓝 l₀) ∧
        S.TendstoGauge (fun n => (z (φ n)).2) g a ∧
          W.IsBrokenLimit t₀ (fun n => gauge T (g n) (z (φ n)).2) a m := by
  have hzs (n : ℕ) : S.pairs.IsSmooth (z n).2 := (hz n).1.isField.1
  obtain ⟨l₀, -, φ₀, hφ₀, hl⟩ := hK.tendsto_subseq fun n => (hz n).2
  obtain ⟨R₁, hR₁⟩ := hE
  obtain ⟨R₂, hR₂, heq⟩ := hP.hasEnds.isAdapted.exists_equation_eq W.isEndSystem
  -- limits near each point
  obtain ⟨ψ, g, a, hψ, hg⟩ := W.exists_tendstoGauge (fun n => hzs (φ₀ n)) fun φ hφ y => by
    refine P.hasLocalLimit hP.isPerturbation_or_disjoint (hl.comp hφ.tendsto_atTop)
      (fun n => hzs _) (fun K' _ => .of_forall fun n y _ =>
        congrFun (hz (φ₀ (φ n))).1.equation_eq_zero y) (fun K' hK' => ?_) y
    obtain ⟨R, hR⟩ := (hK'.image W.isEndSystem.contMDiff.continuous).bddAbove
    obtain ⟨B, hB⟩ := hR₁ (max R₁ R) (le_max_left _ _)
    refine ⟨B, .of_forall fun n => (setIntegral_mono_set ?_ (ae_of_all _ fun y => ?_)
      (ae_of_all _ fun y hy => ?_)).trans (hB _).1⟩
    · obtain ⟨h1, h2⟩ := MetricBundle.isSmooth_prod.1 (hzs (φ₀ (φ n)))
      exact ((continuous_energyDensity h1).add
        (h2.continuous_norm.pow 4)).continuousOn.integrableOn_compact (W.isEndSystem.isCompact_le _)
    · exact add_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
    · exact (hR (mem_image_of_mem _ hy)).trans (le_max_right _ _)
  obtain ⟨g, a, hg, -, ht⟩ := hg.exists_time_eq_zero (τ := W.time) (Φ := W.toEnd) W.isEndSystem
    (fun n => hzs _) hR₂
  set φ₁ := φ₀ ∘ ψ
  have hφ₁ : StrictMono φ₁ := hφ₀.comp hψ
  set R := max R₁ (R₂ + 1)
  have hRR₂ : R₂ + 1 ≤ R := le_max_right _ _
  have hR : 0 < R := by linarith
  set u : ℕ → M → PairSpace := fun n => gauge T (g n) (z (φ₁ n)).2 with hu
  have hus (n : ℕ) : S.pairs.IsSmooth (u n) :=
    isSmooth_gauge (hzs _) (hg.contMDiff n) (hg.norm_eq_one n)
  obtain ⟨B, hB⟩ := hR₁ R (le_max_left _ _)
  have hs (k : κ) {s : ℝ} (hs : R ≤ s) : ε k * s ∈ (W.toEnd k).times := by
    rw [(W.toEnd k).mem_times, ← mul_assoc]
    exact (W.toEnd k).sign_mul_self.symm ▸ (one_mul s).symm ▸ hR.trans_le hs
  have heq' (n k) (s : ℝ) (hs : R ≤ s) (y) : S.equation (u n) (W.map k (ε k * s, y)) +
      (W.toEnd k).term 1 (u n) (W.map k (ε k * s, y)) = 0 := by
    refine ((W.toEnd k).equation_add_term_gauge (hg.contMDiff n) (hg.norm_eq_one n) (hzs _) _).trans
      ((congrArg _ ?_).trans (map_zero _))
    exact (heq k _ _ s y (hzs _) (by linarith)).symm.trans
      (congrFun (hz (φ₁ n)).1.equation_eq_zero _)
  have hB' (n k) (s : ℝ) :
      let g (t : ℝ) := gradient (N k).isLocalFrameOn (N k).field (N k).perturbation
        ((W.toEnd k).slice (u n) (ε k * t))
      ∫ t in R..s, fieldInner (N k).frame (g t) (g t) ≤ B := by
    have h1 {t : ℝ} (ht : R ≤ t) := (W.toEnd k).toNeck.fieldInner_gradient_slice_gauge
      (hg.contMDiff n) (hg.norm_eq_one n) (hzs (φ₁ n)) (hs k ht)
    have h2 := (hB (φ₁ n)).2 k
    intro g
    rcases le_total R s with hRs | hRs
    · refine (intervalIntegral.integral_congr fun t ht => ?_).trans_le (h2 s)
      rw [uIcc_of_le hRs] at ht
      exact h1 ht.1
    · refine (intervalIntegral.integral_symm _ _).trans_le ((neg_nonpos.2 ?_).trans
        (intervalIntegral.integral_same.symm.trans_le (h2 R)))
      exact intervalIntegral.integral_nonneg hRs fun t _ => fieldInner_self_nonneg _ _
  -- broken limits at finitely many ends
  have h1 (s : Set κ) : ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ k ∈ s, ∃ m z τ w x,
      (W.toEnd k).IsBrokenLimit (R + 4) (fun _ => ⊤) (u ∘ χ) z (m := m) τ w x := by
    refine s.toFinite.induction_on _ ⟨id, strictMono_id, fun k hk => hk.elim⟩ ?_
    rintro k s - - ⟨χ, hχ, hs⟩
    obtain ⟨χ', m, y, τ, w, x, hχ', hk⟩ := (W.toEnd k).exists_isBrokenLimit
      (hN k).isMorse hR (b := fun _ => ⊤) tendsto_const_nhds (u := u ∘ χ)
      (fun n => hus _) hg.isSmooth (hg.comp hχ).convergesSmoothly
      (fun n s hs => ht _ k s (hRR₂.trans hs)) (fun n s hs _ y => heq' _ k s hs y) (B := B)
      fun n s _ => hB' _ k s
    · refine ⟨χ ∘ χ', hχ.comp hχ', ?_⟩
      rintro k' (rfl | hk')
      · exact ⟨m, y, τ, w, x, hk⟩
      · obtain ⟨m, y, τ, w, x, h2⟩ := hs k' hk'
        exact ⟨m, _, _, _, _, h2.comp tendsto_const_nhds hχ' (by linarith) fun n y _ => rfl⟩
  obtain ⟨χ, hχ, h2⟩ := h1 univ
  choose m h2 using fun k => h2 k trivial
  exact ⟨φ₁ ∘ χ, l₀, g ∘ χ, a, R + 4, m, hφ₁.comp hχ, hl.comp (hψ.comp hχ).tendsto_atTop,
    hg.comp hχ, by linarith, hg.isSmooth, (hg.comp hχ).convergesSmoothly, h2⟩

variable [FiniteDimensional ℝ Λ] [NormedSpace ℝ Ψ] [FiniteDimensional ℝ Ψ]

/-- **Broken limits** of solutions of one dimension with limits of given classes. -/
theorem Family.HasRegularSlices.exists_isBrokenLimit [Finite κ] (hP : P.HasRegularSlices W C)
    {K : Set Λ} (hK : IsCompact K) {x : ∀ k, (N k).CriticalClass} {d : ℤ}
    {z : ℕ → Λ × (M → PairSpace)}
    (hz : ∀ n, z n ∈ (P.problem C).solutions (W.ofDimension (P.problem C) x d) ∧ (z n).1 ∈ K) :
    ∃ (φ : ℕ → ℕ) (l₀ : Λ) (g : ℕ → M → ℂ) (a : M → PairSpace) (t₀ : ℝ) (m : κ → ℕ),
      StrictMono φ ∧ Tendsto (fun n => (z (φ n)).1) atTop (𝓝 l₀) ∧
        S.TendstoGauge (fun n => (z (φ n)).2) g a ∧
          W.IsBrokenLimit t₀ (fun n => gauge T (g n) (z (φ n)).2) a m := by
  obtain ⟨R₀, hR₀⟩ := hP.exists_energy_le hK x d
  exact hP.toIsCylindrical.exists_isBrokenLimit hP.isRegular hK
    (fun n => ⟨(hz n).1.1, (hz n).2⟩) ⟨R₀, fun R hR => (hR₀ R hR).imp fun B hB n =>
      hB _ (hz n).1 (hz n).2⟩

end FurtherProofs.MonopoleKnot.SpincBundle
