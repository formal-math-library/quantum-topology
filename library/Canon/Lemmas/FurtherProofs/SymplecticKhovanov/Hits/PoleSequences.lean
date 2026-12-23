/-
Removal of the poles of a sequence of discs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleRemoval

/-!
# Removal of the poles of a sequence

Holomorphic discs with one pole that converge off a point, to a disc that crosses the exceptional
set of a blow-down there, converge everywhere after the poles are removed.

## Main results

* `SeidelSmith.BlowDown.eventually_norm_sub_lt`: the coordinates of the blow-down converge.
* `SeidelSmith.BlowDown.IsChart.exists_removal_of_tendstoOff`: the removal of the poles.
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Filter Metric HeegaardFloer FloerAnalysis SymplecticKhovanov

noncomputable section

namespace SeidelSmith

/-- The cut-off has values in the unit interval. -/
theorem poleCut_mem_Icc (c : ℝ × ℝ) (r : ℝ) (q : ℝ × ℝ) : poleCut c r q ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

namespace BlowDown

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {Tα Tβ : Set X} {x y : X} {r : ℝ}
  {u : ℕ → C(closedBall (0 : ℂ) 1, X)} {v : C(closedBall (0 : ℂ) 1, X)} {c : ℝ × ℝ}

/-- In a disc about the point off which holomorphic discs converge, their coordinates converge
uniformly. -/
theorem eventually_norm_sub_lt (B : BlowDown J O f e F) {t : ℝ × I}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J v)
    (hu : ∀ n, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J (u n))
    (hlim : TendstoOff u v (StripPath.stripPoint t)) (hr : 0 < r)
    (hint : ∀ q, StripRep.distFrom ((t.2 : ℝ), t.1) q ≤ r → q.1 ∈ Ioo (0 : ℝ) 1)
    (htimes : ∀ q, StripRep.distFrom ((t.2 : ℝ), t.1) q ≤ r → q.1 ∈ B.times)
    (hvs : ∀ q, StripRep.distFrom ((t.2 : ℝ), t.1) q ≤ r → stripForm v q ∈ B.source)
    (hus : ∀ᶠ n in atTop, ∀ q, StripRep.distFrom ((t.2 : ℝ), t.1) q ≤ r →
      stripForm (u n) q ∈ B.source) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ q, StripRep.distFrom ((t.2 : ℝ), t.1) q ≤ r →
      ‖B.toFun (stripForm (u n) q) - B.toFun (stripForm v q)‖ < ε := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ × ℝ, ((t.2 : ℝ), t.1) = c := ⟨_, rfl⟩
  rw [hc] at hint htimes hvs hus ⊢
  set a₀ := Complex.equivRealProdCLM.symm c with ha₀
  have hdist : ∀ z : ℂ, StripRep.distFrom c (Complex.equivRealProdCLM z) = dist z a₀ := fun z => by
    rw [distFrom_eq_dist, ContinuousLinearEquiv.symm_apply_apply]
  have hhol : ∀ {w : C(closedBall (0 : ℂ) 1, X)}, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w →
      (∀ q, StripRep.distFrom c q ≤ r → stripForm w q ∈ B.source) →
        DiffContOnCl ℂ (planeForm B.toFun (stripForm w)) (ball a₀ r) := fun hw hws =>
    DifferentiableOn.diffContOnCl fun z hz => by
      rw [closure_ball a₀ hr.ne', mem_closedBall, ← hdist] at hz
      exact (B.differentiableAt_planeForm hJ hw (hint _ hz) (htimes _ hz)
        (hws _ hz)).differentiableWithinAt
  have hK : IsCompact {q | StripRep.distFrom c q = r} :=
    (isCompact_distFrom_le c r).of_isClosed_subset (isClosed_eq (continuous_distFrom c)
      continuous_const) fun q hq => le_of_eq hq
  have hcK : ((t.2 : ℝ), t.1) ∉ {q | StripRep.distFrom c q = r} := fun h => hr.ne (by
    rw [mem_ofPred_eq, hc, StripRep.distFrom, sub_self, norm_zero] at h
    exact h)
  have h1 := hlim.eventually_forall hK (fun q hq => ⟨Ioo_subset_Icc_self (hint q (le_of_eq hq)),
    mem_univ _⟩) hcK (P := fun q x => ‖B.toFun x - B.toFun (stripForm v q)‖ < ε / 2) fun q hq => by
      have hqs : q ∈ openStrip := ⟨hint q (le_of_eq hq), mem_univ _⟩
      have h2 : ContinuousAt B.toFun (stripForm v q) :=
        B.contMDiffOn_toFun.continuousOn.continuousAt
          (B.isOpen_source.mem_nhds (hvs q (le_of_eq hq)))
      have h3 : ContinuousAt (stripForm v) q := (StripDisc.continuousOn_stripForm v).continuousAt
        (mem_of_superset (isOpen_openStrip.mem_nhds hqs) TR.openStrip_subset_strip)
      have h4 : ContinuousAt (fun a : (ℝ × ℝ) × X => B.toFun a.2) (q, stripForm v q) :=
        ContinuousAt.comp (f := Prod.snd) h2 continuousAt_snd
      have h5 : ContinuousAt (fun a : (ℝ × ℝ) × X => B.toFun (stripForm v a.1))
          (q, stripForm v q) := ContinuousAt.comp (f := Prod.fst) (g := B.toFun ∘ stripForm v)
        (ContinuousAt.comp h2 h3) continuousAt_fst
      exact (h4.sub h5).norm.eventually_lt continuousAt_const (by simpa using hε)
  filter_upwards [h1, hus] with n hn hns q hq
  have h2 := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((hhol (hu n) hns).sub (hhol hv hvs)) (C := ε / 2) (fun z hz => by
      rw [frontier_ball a₀ hr.ne', mem_sphere, ← hdist] at hz
      exact (hn _ hz).le) (z := Complex.equivRealProdCLM.symm q) (by
        rw [closure_ball a₀ hr.ne', mem_closedBall, ← hdist,
          ContinuousLinearEquiv.apply_symm_apply]
        exact hq)
  simp only [Pi.sub_apply, planeForm, Function.comp_apply,
    ContinuousLinearEquiv.apply_symm_apply] at h2
  exact h2.trans_lt (half_lt_self hε)

/-- After the removal of their poles discs that are near a disc in the coordinates of the blow-down
are near it in those with the slope. -/
theorem IsChart.exists_removal_near (hΘ : B.IsChart Θ) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J v) (hr : 0 < r)
    (hint : ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ Ioo (0 : ℝ) 1)
    (htimes : ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ B.times)
    (hmem : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm v q ∈ Θ.source)
    (hzero : ∀ q, StripRep.distFrom c q ≤ 3 * r → (B.fst (B.toFun (stripForm v q)) = 0 ↔ q = c))
    (hd : deriv (B.fst ∘ planeForm B.toFun (stripForm v)) (Complex.equivRealProdCLM.symm c) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ w : C(closedBall (0 : ℂ) 1, X),
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w →
      (∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm w q ∈ B.source ∧
        ‖B.toFun (stripForm w q) - B.toFun (stripForm v q)‖ < δ) →
      ∃ a : ℂ, StripRep.distFrom c (Complex.equivRealProdCLM a) < r ∧
        (∀ q, StripRep.distFrom c q ≤ 3 * r →
          (B.fst (B.toFun (stripForm w q)) = 0 ↔ q = Complex.equivRealProdCLM a)) ∧
        deriv (B.fst ∘ planeForm B.toFun (stripForm w)) a ≠ 0 ∧
        ‖B.snd (planeForm B.toFun (stripForm w) a)‖ < ε ∧
        ∀ q, StripRep.distFrom c q ≤ 3 * r →
          ‖B.removal c r (stripForm w) a q - Θ (stripForm v q)‖ < ε := by
  set a₀ := Complex.equivRealProdCLM.symm c with ha₀
  have hR : 0 < 3 * r := by linarith
  have hdist : ∀ z : ℂ, StripRep.distFrom c (Complex.equivRealProdCLM z) = dist z a₀ := fun z => by
    rw [distFrom_eq_dist, ContinuousLinearEquiv.symm_apply_apply]
  have hea₀ : Complex.equivRealProdCLM a₀ = c := Complex.equivRealProdCLM.apply_symm_apply c
  have hvs : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm v q ∈ B.source := fun q hq =>
    B.finite_subset (hΘ.subset (hmem q hq))
  have hhol : ∀ {w : C(closedBall (0 : ℂ) 1, X)}, IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w →
      (∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm w q ∈ B.source) → ∀ L : F →L[ℂ] ℂ,
        DiffContOnCl ℂ (L ∘ planeForm B.toFun (stripForm w)) (ball a₀ (3 * r)) :=
    fun hw hws L => DifferentiableOn.diffContOnCl fun z hz => by
      rw [closure_ball a₀ hR.ne', mem_closedBall, ← hdist] at hz
      exact (L.differentiableAt.comp z (B.differentiableAt_planeForm hJ hw (hint _ hz)
        (htimes _ hz) (hws _ hz))).differentiableWithinAt
  have hα := hhol hv hvs B.fst
  have hβ := hhol hv hvs B.snd
  -- the slope along the disc
  have hc₀ : ContinuousOn (planeForm B.slope (stripForm v)) (closedBall a₀ (3 * r)) := by
    intro z hz
    rw [mem_closedBall, ← hdist] at hz
    have h1 : ContinuousAt B.slope (stripForm v (Complex.equivRealProdCLM z)) :=
      B.contMDiffOn_slope.continuousOn.continuousAt (B.isOpen_finite.mem_nhds
        (hΘ.subset (hmem _ hz)))
    have h2 : ContinuousAt (stripForm v) (Complex.equivRealProdCLM z) :=
      (StripDisc.continuousOn_stripForm v).continuousAt (mem_of_superset
        (isOpen_openStrip.mem_nhds ⟨hint _ hz, mem_univ _⟩) TR.openStrip_subset_strip)
    exact (ContinuousAt.comp (f := Complex.equivRealProdCLM) (g := B.slope ∘ stripForm v)
      (ContinuousAt.comp h1 h2) Complex.equivRealProdCLM.continuous.continuousAt).continuousWithinAt
  -- the first coordinate off the crossing
  obtain ⟨k, hk, hkm⟩ : ∃ k, 0 < k ∧ ∀ q, r ≤ StripRep.distFrom c q →
      StripRep.distFrom c q ≤ 3 * r → k ≤ ‖B.fst (B.toFun (stripForm v q))‖ := by
    have hK : IsCompact ({q | StripRep.distFrom c q ≤ 3 * r} ∩ {q | r ≤ StripRep.distFrom c q}) :=
      (isCompact_distFrom_le c _).inter_right (isClosed_le continuous_const (continuous_distFrom c))
    have hcont : ContinuousOn (fun q => ‖B.fst (B.toFun (stripForm v q))‖)
        ({q | StripRep.distFrom c q ≤ 3 * r} ∩ {q | r ≤ StripRep.distFrom c q}) := fun q hq => by
      have h1 : ContinuousAt B.toFun (stripForm v q) :=
        B.contMDiffOn_toFun.continuousOn.continuousAt (B.isOpen_source.mem_nhds (hvs q hq.1))
      have h2 : ContinuousAt (stripForm v) q := (StripDisc.continuousOn_stripForm v).continuousAt
        (mem_of_superset (isOpen_openStrip.mem_nhds ⟨hint q hq.1, mem_univ _⟩)
          TR.openStrip_subset_strip)
      exact (ContinuousAt.comp B.fst.continuous.continuousAt
        (ContinuousAt.comp h1 h2)).norm.continuousWithinAt
    obtain ⟨k, hk, h⟩ := hK.exists_forall_le' hcont (a := 0) fun q hq => norm_pos_iff.2 fun h => by
      rw [(hzero q hq.1).1 h] at hq
      have := hq.2
      simp only [mem_ofPred_eq, StripRep.distFrom, sub_self, norm_zero] at this
      linarith
    exact ⟨k, hk, fun q hq hq' => h q ⟨hq', hq⟩⟩
  -- the constants
  set M := ‖B.vector‖ with hM
  have hM0 : 0 ≤ M := norm_nonneg _
  obtain ⟨ε₁, hε₁, hε₁r, hε₁ε, hε₁M⟩ : ∃ ε₁ > 0, ε₁ ≤ r ∧ ε₁ ≤ ε ∧
      ε₁ * (1 + 2 / k) * M ≤ ε / 3 := by
    refine ⟨min (min r ε) (ε / 3 / ((1 + 2 / k) * (M + 1))), by positivity,
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    have h1 := min_le_right (min r ε) (ε / 3 / ((1 + 2 / k) * (M + 1)))
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 < min (min r ε) (ε / 3 / ((1 + 2 / k) * (M + 1))) := by positivity
    have h3 : 0 < 1 + 2 / k := by positivity
    nlinarith [mul_pos h2 h3]
  obtain ⟨δ₀, hδ₀, hnear⟩ := exists_quotient_near hR hα hβ
    (m := deriv (B.fst ∘ planeForm B.toFun (stripForm v)) a₀)
    ((hα.differentiableAt isOpen_ball (mem_ball_self hR)).hasDerivAt) hd (fun z hz => by
      rw [mem_closedBall, ← hdist] at hz
      exact (hzero _ hz).trans (by rw [← hea₀, Complex.equivRealProdCLM.injective.eq_iff])) hc₀
    (fun z hz => by
      rw [mem_closedBall, ← hdist] at hz
      exact B.snd_eq _ (hΘ.subset (hmem _ hz))) hε₁
  obtain ⟨δ, hδ, hδf, hδs, hδk, hδε⟩ : ∃ δ > 0, ‖B.fst‖ * δ < δ₀ ∧ ‖B.snd‖ * δ < δ₀ ∧
      ‖B.fst‖ * δ ≤ k / 2 ∧ δ * (1 + ‖B.snd‖ * M) ≤ ε / 3 := by
    obtain ⟨m, hm, hm1, hm2, hm3⟩ : ∃ m > 0, m ≤ δ₀ ∧ m ≤ k ∧ m ≤ ε :=
      ⟨min δ₀ (min k ε), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    set D := 1 + ‖B.fst‖ + ‖B.snd‖ + ‖B.snd‖ * M with hD
    have h1 := norm_nonneg B.fst
    have h2 := norm_nonneg B.snd
    have h3 := mul_nonneg h2 hM0
    have h4 : 0 < m / (3 * D) := by positivity
    have h0 : D ≠ 0 := by positivity
    have h5 : D * (m / (3 * D)) = m / 3 := by field_simp
    have h6 : ∀ s, s ≤ D → s * (m / (3 * D)) ≤ m / 3 := fun s hs =>
      (mul_le_mul_of_nonneg_right hs h4.le).trans h5.le
    refine ⟨m / (3 * D), h4, (h6 _ (by linarith)).trans_lt (by linarith),
      (h6 _ (by linarith)).trans_lt (by linarith), (h6 _ (by linarith)).trans (by linarith), ?_⟩
    rw [mul_comm]
    exact (h6 _ (by linarith)).trans (by linarith)
  refine ⟨δ, hδ, fun w hw hclose => ?_⟩
  have hws := fun q hq => (hclose q hq).1
  have hL : ∀ L : F →L[ℂ] ℂ, ∀ q, StripRep.distFrom c q ≤ 3 * r →
      ‖L (B.toFun (stripForm w q)) - L (B.toFun (stripForm v q))‖ ≤ ‖L‖ * δ := fun L q hq => by
    rw [← map_sub]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hclose q hq).2.le (norm_nonneg _))
  obtain ⟨a, -, haε, hza, hda, hsa, -, hqa⟩ := hnear _ _ (hhol hw hws B.fst) (hhol hw hws B.snd)
    fun z hz => by
      rw [mem_closedBall, ← hdist] at hz
      exact ⟨(hL B.fst _ hz).trans_lt hδf, (hL B.snd _ hz).trans_lt hδs⟩
  refine ⟨a, ?_, fun q hq => ?_, hda, hsa.trans_le hε₁ε, fun q hq => ?_⟩
  · rw [hdist]
    exact (mem_ball.1 haε).trans_le hε₁r
  · have h1 := hza (Complex.equivRealProdCLM.symm q) (by
      rwa [mem_closedBall, ← hdist, ContinuousLinearEquiv.apply_symm_apply])
    simp only [planeForm, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] at h1
    rw [h1, ContinuousLinearEquiv.symm_apply_eq]
  · have h1 := hqa (Complex.equivRealProdCLM.symm q) (by
      rwa [mem_closedBall, ← hdist, ContinuousLinearEquiv.apply_symm_apply])
    have h2 : ‖(1 - poleCut c r q) * B.snd (planeForm B.toFun (stripForm w) a) /
        B.fst (B.toFun (stripForm w q))‖ ≤ ε₁ * (2 / k) := by
      rcases le_total (StripRep.distFrom c q) r with hqr | hqr
      · rw [poleCut_eq_one hr hqr]
        simpa using (by positivity : 0 ≤ ε₁ * (2 / k))
      · have h3 : k / 2 ≤ ‖B.fst (B.toFun (stripForm w q))‖ := by
          have h4 := hL B.fst q hq
          rw [norm_sub_rev] at h4
          linarith [hkm q hqr hq, norm_le_norm_add_norm_sub' (B.fst (B.toFun (stripForm v q)))
            (B.fst (B.toFun (stripForm w q)))]
        have h4 : ‖(1 - poleCut c r q : ℂ)‖ ≤ 1 := by
          have h5 := poleCut_mem_Icc c r q
          rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.2 h5.2)]
          linarith [h5.1]
        rw [norm_div, norm_mul, div_le_iff₀ (by linarith)]
        calc _ ≤ 1 * ε₁ := mul_le_mul h4 hsa.le (norm_nonneg _) zero_le_one
          _ = ε₁ * (2 / k) * (k / 2) := by field_simp
          _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have h3 := hL B.snd q hq
    have h4 := (hclose q hq).2
    rw [hΘ.apply_eq _ (hmem q hq), removal]
    have h5 : planeForm B.slope (stripForm v) (Complex.equivRealProdCLM.symm q) =
        B.slope (stripForm v q) := by simp [planeForm]
    rw [h5] at h1
    generalize dslope (B.snd ∘ planeForm B.toFun (stripForm w)) a
      (Complex.equivRealProdCLM.symm q) / dslope (B.fst ∘ planeForm B.toFun (stripForm w)) a
        (Complex.equivRealProdCLM.symm q) = Q at h1 ⊢
    generalize (1 - poleCut c r q) * B.snd (planeForm B.toFun (stripForm w) a) /
      B.fst (B.toFun (stripForm w q)) = P at h2 ⊢
    generalize B.toFun (stripForm w q) = y at h3 h4 ⊢
    generalize B.toFun (stripForm v q) = y' at h3 h4 ⊢
    generalize B.slope (stripForm v q) = S at h1 ⊢
    have h6 : y + (Q + P - B.snd y) • B.vector - (y' + (S - B.snd y') • B.vector) =
        (y - y') + ((Q - S) + P - (B.snd y - B.snd y')) • B.vector := by module
    rw [h6]
    have h7 : ‖(Q - S) + P - (B.snd y - B.snd y')‖ ≤ ε₁ + ε₁ * (2 / k) + ‖B.snd‖ * δ :=
      (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h1.le h2)) h3)
    have h8 := norm_add_le (y - y') (((Q - S) + P - (B.snd y - B.snd y')) • B.vector)
    rw [norm_smul] at h8
    have h9 := mul_le_mul_of_nonneg_right h7 hM0
    nlinarith

/-- At a pole of a disc at which the first coordinate has a simple zero the second one is not
zero. -/
theorem snd_ne_zero (B : BlowDown J O f e F) (hO : IsOpen O)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {w : C(closedBall (0 : ℂ) 1, X)}
    (hw : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J w) {a : ℂ} (ha : a.re ∈ Ioo (0 : ℝ) 1)
    (ht : a.re ∈ B.times) (hs : stripForm w (Complex.equivRealProdCLM a) ∈ B.source ∩ O)
    (hf : ContinuousAt f (stripForm w (Complex.equivRealProdCLM a)))
    (h0 : f (stripForm w (Complex.equivRealProdCLM a)) = 0)
    (hd : deriv (B.fst ∘ planeForm B.toFun (stripForm w)) a ≠ 0) :
    B.snd (planeForm B.toFun (stripForm w) a) ≠ 0 := by
  intro h
  refine hd (HasDerivAt.deriv ?_)
  have h1 : ContinuousAt (fun z => stripForm w (Complex.equivRealProdCLM z)) a :=
    ((StripDisc.continuousOn_stripForm w).continuousAt (mem_of_superset
      (isOpen_openStrip.mem_nhds ⟨ha, mem_univ _⟩) TR.openStrip_subset_strip)).comp
        Complex.equivRealProdCLM.continuous.continuousAt
  have h2 := (B.snd.differentiableAt.comp a
    (B.differentiableAt_planeForm hJ hw ha ht hs.1)).isBigO_sub
  have h3 : Tendsto (fun z => f (stripForm w (Complex.equivRealProdCLM z))) (𝓝 a) (𝓝 0) :=
    h0 ▸ hf.tendsto.comp h1
  have h4 : B.fst (planeForm B.toFun (stripForm w) a) = 0 := by
    rw [planeForm, Function.comp_apply, Function.comp_apply, ← B.mul_snd _ hs, h0, zero_mul]
  rw [hasDerivAt_iff_isLittleO]
  refine (((Asymptotics.isLittleO_one_iff ℂ).2 h3).mul_isBigO h2).congr' ?_ (by simp)
  filter_upwards [h1.eventually ((B.isOpen_source.inter hO).mem_nhds hs)] with z hz
  simp only [Function.comp_apply, h, h4, sub_zero, smul_zero]
  exact B.mul_snd _ hz

/-- **Removal of the poles of a sequence** of discs that converge off the crossing. -/
theorem IsChart.exists_removal_of_tendstoOff (hΘ : B.IsChart Θ)
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hv : IsDiscBetween Tα Tβ J x y v)
    (hu : ∀ n, IsDiscBetween Tα Tβ J x y (u n)) {t : ℝ × I}
    (hlim : TendstoOff u v (StripPath.stripPoint t)) (hc : ((t.2 : ℝ), t.1) = c) (hr : 0 < r)
    (hint : ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ Ioo (0 : ℝ) 1)
    (htimes : ∀ q, StripRep.distFrom c q ≤ 3 * r → q.1 ∈ B.times)
    (hmem : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm v q ∈ Θ.source)
    (hzero : ∀ q, StripRep.distFrom c q ≤ 3 * r → (B.fst (B.toFun (stripForm v q)) = 0 ↔ q = c))
    (hd : deriv (B.fst ∘ planeForm B.toFun (stripForm v)) (Complex.equivRealProdCLM.symm c) ≠ 0)
    (hO : IsOpen O) (hus : ∀ᶠ n in atTop,
      (∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm (u n) q ∈ B.source) ∧
      ∃ q, StripRep.distFrom c q ≤ 3 * r ∧ stripForm (u n) q ∈ O ∧
        ContinuousAt f (stripForm (u n) q) ∧ f (stripForm (u n) q) = 0) :
    ∃ (s : ℕ → ℂ) (w : ℕ → C(closedBall (0 : ℂ) 1, X)), Tendsto s atTop (𝓝 0) ∧
      Tendsto w atTop (𝓝 v) ∧ ∀ᶠ n in atTop, IsWhitneyDisk Tα Tβ x y (w n) ∧
        (∀ q, StripRep.distFrom c q < 3 * r →
          ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm (w n)) q) ∧
        B.IsPoleChange Θ c r (poleCut c r) (s n) (stripForm (w n)) (stripForm (u n)) ∧
        ∃ a, ∀ q, StripRep.distFrom c q ≤ 3 * r →
          B.fst (B.toFun (stripForm (u n) q)) = 0 → q = a := by
  have hR : 0 < 3 * r := by linarith
  have hvs : ∀ q, StripRep.distFrom c q ≤ 3 * r → stripForm v q ∈ B.source := fun q hq =>
    B.finite_subset (hΘ.subset (hmem q hq))
  -- the poles
  have hnear : ∀ ε > 0, ∀ᶠ n in atTop, ∃ a : ℂ,
      StripRep.distFrom c (Complex.equivRealProdCLM a) < r ∧
      (∀ q, StripRep.distFrom c q ≤ 3 * r →
        (B.fst (B.toFun (stripForm (u n) q)) = 0 ↔ q = Complex.equivRealProdCLM a)) ∧
      deriv (B.fst ∘ planeForm B.toFun (stripForm (u n))) a ≠ 0 ∧
      ‖B.snd (planeForm B.toFun (stripForm (u n)) a)‖ < ε ∧
      ∀ q, StripRep.distFrom c q ≤ 3 * r →
        ‖B.removal c r (stripForm (u n)) a q - Θ (stripForm v q)‖ < ε := fun ε hε => by
    obtain ⟨δ, hδ, h⟩ := hΘ.exists_removal_near hJ hv.isHolomorphicDisk hr hint htimes hmem
      hzero hd hε
    subst hc
    filter_upwards [hus, B.eventually_norm_sub_lt hJ hv.isHolomorphicDisk
      (fun n => (hu n).isHolomorphicDisk) hlim hR hint htimes hvs
        (hus.mono fun n hn => hn.1) hδ] with n h1 h2
    exact h _ (hu n).isHolomorphicDisk fun q hq => ⟨h1.1 q hq, h2 q hq⟩
  obtain ⟨a, ha⟩ := (hnear 1 one_pos).choice
  have hnear' : ∀ ε > 0, ∀ᶠ n in atTop, ‖B.snd (planeForm B.toFun (stripForm (u n)) (a n))‖ < ε ∧
      ∀ q, StripRep.distFrom c q ≤ 3 * r →
        ‖B.removal c r (stripForm (u n)) (a n) q - Θ (stripForm v q)‖ < ε := fun ε hε => by
    filter_upwards [ha, hnear ε hε] with n h1 ⟨b, h2⟩
    have h3 : a n = b := Complex.equivRealProdCLM.injective
      ((h2.2.1 _ (h1.1.le.trans (by linarith))).1 ((h1.2.1 _ (h1.1.le.trans (by linarith))).2 rfl))
    rw [h3]
    exact h2.2.2.2
  have hopen : ∀ S : Set (ℝ × ℝ), IsCompact S → (∀ q ∈ S, StripRep.distFrom c q ≤ 3 * r) →
      ∀ G : Set F, IsOpen G → (∀ q ∈ S, Θ (stripForm v q) ∈ G) →
        ∀ᶠ n in atTop, ∀ q ∈ S, B.removal c r (stripForm (u n)) (a n) q ∈ G := by
    intro S hS hSr G hG hSG
    have hcont : ContinuousOn (fun q => Θ (stripForm v q)) S := fun q hq => by
      have h1 : ContinuousAt Θ (stripForm v q) := Θ.continuousAt (hmem q (hSr q hq))
      have h2 : ContinuousAt (stripForm v) q := (StripDisc.continuousOn_stripForm v).continuousAt
        (mem_of_superset (isOpen_openStrip.mem_nhds ⟨hint q (hSr q hq), mem_univ _⟩)
          TR.openStrip_subset_strip)
      exact (ContinuousAt.comp h1 h2).continuousWithinAt
    obtain ⟨η, hη, hηG⟩ := (hS.image_of_continuousOn hcont).exists_thickening_subset_open hG (by
      rintro _ ⟨q, hq, rfl⟩
      exact hSG q hq)
    filter_upwards [hnear' η hη] with n hn q hq
    exact hηG (mem_thickening_iff.2 ⟨_, ⟨q, hq, rfl⟩, by
      rw [dist_eq_norm]
      exact hn.2 q (hSr q hq)⟩)
  have hw : ∀ᶠ n in atTop, ∃ w : C(closedBall (0 : ℂ) 1, X), IsWhitneyDisk Tα Tβ x y w ∧
      (∀ q ∈ HeegaardFloer.strip, 2 * r ≤ StripRep.distFrom c q →
        stripForm w q = stripForm (u n) q) ∧
      (∀ q, StripRep.distFrom c q < 3 * r →
        stripForm w q = Θ.symm (B.removal c r (stripForm (u n)) (a n) q) ∧
          ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ (stripForm w) q) ∧
      B.IsPoleChange Θ c r (poleCut c r) (B.snd (planeForm B.toFun (stripForm (u n)) (a n)))
        (stripForm w) (stripForm (u n)) := by
    filter_upwards [ha, hus, hopen _ (isCompact_distFrom_le c (3 * r)) (fun q hq => hq) Θ.target
      Θ.open_target fun q hq => Θ.map_source (hmem q hq)] with n h1 h2 h3
    obtain ⟨hs, q, hq, hqO, hqc, hq0⟩ := h2
    have h4 : q = Complex.equivRealProdCLM (a n) := (h1.2.1 q hq).1 (by
      rw [← B.mul_snd _ ⟨hs q hq, hqO⟩, hq0, zero_mul])
    subst h4
    exact hΘ.exists_removal hJ (hu n) hr hint htimes hs h1.1 h1.2.1 h1.2.2.1 (B.snd_ne_zero hO hJ
      (hu n).isHolomorphicDisk (hint _ hq) (htimes _ hq) ⟨hs _ hq, hqO⟩ hqc hq0 h1.2.2.1) h3
  obtain ⟨w, hw⟩ := hw.choice
  refine ⟨fun n => B.snd (planeForm B.toFun (stripForm (u n)) (a n)), w,
    Metric.tendsto_nhds.2 fun ε hε => ?_, ?_, ?_⟩
  · filter_upwards [hnear' ε hε] with n hn
    rw [dist_zero_right]
    exact hn.1
  · refine hlim.tendsto_of_change (mul_pos two_pos hr) ?_ fun S hS hSc hSr U hU hSU => ?_
    · filter_upwards [hw] with n hn
      exact ⟨(hn.1.1 _ rfl).trans ((hu n).isWhitneyDisk.1 _ rfl).symm,
        (hn.1.2.1 _ rfl).trans ((hu n).isWhitneyDisk.2.1 _ rfl).symm, hc ▸ hn.2.1⟩
    · rw [hc] at hSr
      have hSr' : ∀ q ∈ S, StripRep.distFrom c q < 3 * r := fun q hq =>
        (hSr q hq).trans_lt (by linarith)
      filter_upwards [hw, hopen S hSc (fun q hq => (hSr' q hq).le) _
        (Θ.isOpen_inter_preimage_symm hU) fun q hq => ⟨Θ.map_source (hmem q (hSr' q hq).le), by
          rw [mem_preimage, Θ.left_inv (hmem q (hSr' q hq).le)]
          exact hSU q hq⟩] with n h1 h2 q hq
      rw [(h1.2.2.1 q (hSr' q hq)).1]
      exact (h2 q hq).2
  · filter_upwards [ha, hw] with n h1 hn
    exact ⟨hn.1, fun q hq => (hn.2.2.1 q hq).2, hn.2.2.2, _, fun q hq => (h1.2.1 q hq).1⟩

end BlowDown

end SeidelSmith
