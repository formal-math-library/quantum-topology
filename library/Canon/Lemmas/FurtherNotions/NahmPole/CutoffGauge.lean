/-
The algebraic gauge of a window, cut off.
-/
import Canon.Lemmas.FurtherNotions.NahmPole.Deviation
import Canon.Lemmas.FurtherNotions.NahmPole.GaugeSize
import Canon.Lemmas.FurtherNotions.NahmPole.ThinCutoff

/-!
# The algebraic gauge of a window, cut off

The algebraic gauge of a window is a smooth function of the deviation of `y Φ` from the triple.  The
same function of the deviation times a cutoff is a gauge on the half space, equal to one outside a
compact subset of the window, and of size as small as desired when the cutoff is supported near the
boundary.  Where the cutoff is one the fields in it are polyhomogeneous near the boundary, and
elsewhere they stay so where they are.

## Main results

* `FurtherNotions.NahmPole.exists_cutoff_gauge`: the gauge.
-/

open Set Filter Topology Metric KapustinWitten KapustinWitten.StatementNotions
open scoped ContDiff Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

/-- Conjugation by elements near one moves little. -/
theorem norm_conj_sub_le {𝔸 : Type*} [NormedRing 𝔸] {k h X : 𝔸} {a N D : ℝ} (hk : ‖k - 1‖ ≤ a)
    (hh : ‖h - 1‖ ≤ a) (hN : ‖h‖ ≤ N) (hX : ‖X‖ ≤ D) : ‖k * X * h - X‖ ≤ a * D * (N + 1) := by
  have ha : 0 ≤ a := (norm_nonneg _).trans hk
  have hD : 0 ≤ D := (norm_nonneg _).trans hX
  rw [show k * X * h - X = (k - 1) * X * h + X * (h - 1) by noncomm_ring]
  calc ‖(k - 1) * X * h + X * (h - 1)‖ ≤ ‖k - 1‖ * ‖X‖ * ‖h‖ + ‖X‖ * ‖h - 1‖ :=
        (norm_add_le _ _).trans (add_le_add norm_mul₃_le (norm_mul_le _ _))
    _ ≤ a * D * N + D * a := by gcongr
    _ = _ := by ring

/-- A derivative of a function of a cut off function. -/
theorem norm_fderiv_comp_smul_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {χ : Coord → ℝ} {ψ : Coord → E} {f : E → F}
    {z v : Coord} {M a b : ℝ} (hχ : DifferentiableAt ℝ χ z) (hψ : DifferentiableAt ℝ ψ z)
    (hf : DifferentiableAt ℝ f (χ z • ψ z)) (hM : ‖fderiv ℝ f (χ z • ψ z)‖ ≤ M)
    (hχI : χ z ∈ Icc (0 : ℝ) 1) (ha : ‖fderiv ℝ ψ z v‖ ≤ a) (hb : ‖fderiv ℝ χ z v‖ * ‖ψ z‖ ≤ b) :
    ‖fderiv ℝ (fun w => f (χ w • ψ w)) z v‖ ≤ M * (a + b) := by
  have hd := hf.hasFDerivAt.comp z (hχ.hasFDerivAt.smul hψ.hasFDerivAt)
  rw [show fderiv ℝ (fun w => f (χ w • ψ w)) z = _ from hd.fderiv, ContinuousLinearMap.comp_apply]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hM ((norm_add_le _ _).trans
    (add_le_add ?_ ?_)) (norm_nonneg _) ((norm_nonneg _).trans hM))
  · show ‖χ z • fderiv ℝ ψ z v‖ ≤ a
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχI.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχI.2).trans ha
  · show ‖fderiv ℝ χ z v • ψ z‖ ≤ b
    rwa [norm_smul]

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {ε : ℝ} {Ω : Set Coord}
  {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A Φ : Coord → Fin 4 → Matrix n n ℂ}

/-- The fields of a window are `O(y⁻¹)`. -/
theorem exists_norm_le_inv (hw : IsPoleWindow G t ε Ω e A Φ) {K : Set Coord} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) : ∃ C, ∀ z ∈ K ∩ upperPart, z 3 ≤ 1 → ∀ μ,
      ‖A z μ‖ ≤ C * (z 3)⁻¹ ∧ ‖Φ z μ‖ ≤ C * (z 3)⁻¹ := by
  obtain ⟨C, hC⟩ := hw.bound K hK hKΩ
  have hp : ∀ μ, ContinuousOn (fun z => ∑ a : Fin 3, e z a.castSucc μ • t a) K := fun μ =>
    continuousOn_finsetSum _ fun a _ =>
      ((hw.coframe _ μ).continuousOn.mono hKΩ).smul continuousOn_const
  choose D hD using fun μ => hK.exists_bound_of_continuousOn (hp μ)
  refine ⟨|C| + ∑ μ, |D μ|, fun z hz hz1 μ => ?_⟩
  have hy : 0 < z 3 := hz.2
  have h1 : C * z 3 ^ (ε - 1) ≤ |C| * (z 3)⁻¹ := mul_le_mul (le_abs_self C) (by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hy hz1 (by linarith [hw.exponent]))
    (Real.rpow_nonneg hy.le _) (abs_nonneg _)
  have h2 : |D μ| ≤ ∑ μ, |D μ| :=
    Finset.single_le_sum (f := fun μ => |D μ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ μ)
  have h3 : ‖poleForm t e z μ‖ ≤ |D μ| * (z 3)⁻¹ := by
    rw [poleForm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hy), mul_comm]
    exact mul_le_mul_of_nonneg_right ((hD μ z hz.1).trans (le_abs_self _)) (inv_pos.2 hy).le
  have hi := (inv_pos.2 hy).le
  refine ⟨((hC z hz μ).1.trans h1).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right ((abs_nonneg _).trans h2)) hi), ?_⟩
  rw [← sub_add_cancel (Φ z μ) (poleForm t e z μ), add_mul]
  exact (norm_add_le _ _).trans (add_le_add ((hC z hz μ).2.trans h1)
    (h3.trans (mul_le_mul_of_nonneg_right h2 hi)))

/-- **The algebraic gauge of a window, cut off** to a given neighbourhood of a compact set of
boundary points, inside a compact subset of the window; its size is at most `r`. -/
theorem exists_cutoff_gauge (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hw : IsPoleWindow G t ε Ω e A Φ) {K O : Set Coord}
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hO : IsOpen O) (hKO : ∀ z ∈ K, z 3 = 0 → z ∈ O) :
    ∃ S₀, IsCompact S₀ ∧ S₀ ⊆ Ω ∧ ∀ r : ℝ, 0 < r →
      ∃ (S : Set Coord) (h k : Coord → Matrix n n ℂ) (A' Φ' : Coord → Fin 4 → Matrix n n ℂ)
        (ε' C : ℝ),
        (IsCompact S ∧ S ⊆ S₀ ∩ O ∧ ∀ z ∉ S, h z = 1 ∧ k z = 1) ∧
        (ContDiffOn ℝ ∞ h upperPart ∧ ContDiffOn ℝ ∞ k upperPart) ∧
        (∀ z ∈ upperPart, h z ∈ G ∧ k z ∈ G ∧ h z * k z = 1 ∧ k z * h z = 1) ∧
        (∀ z μ, A' z μ = k z * A z μ * h z + k z * fderiv ℝ h z (Pi.single μ 1)) ∧
        (∀ z μ, Φ' z μ = k z * Φ z μ * h z) ∧
        0 < ε' ∧ (∀ z ∈ upperPart, edgeSize h z ≤ C * z 3 ^ ε' ∧ edgeSize h z ≤ r) ∧
        (∀ z ∈ Ω ∩ upperPart, ∀ μ, ‖A' z μ - A z μ‖ ≤ C * z 3 ^ (ε' - 1) ∧
          ‖Φ' z μ - Φ z μ‖ ≤ C * z 3 ^ (ε' - 1)) ∧
        (∀ z ∈ K, z 3 = 0 → IsPolyhomogeneousAt A' z ∧ IsPolyhomogeneousAt Φ' z) ∧
        ∀ z ∈ Ω, z 3 = 0 → IsPolyhomogeneousAt A z → IsPolyhomogeneousAt Φ z →
          IsPolyhomogeneousAt A' z ∧ IsPolyhomogeneousAt Φ' z := by
  obtain ⟨δ, C₀, km, hm, U₀, K₀, R, hgm⟩ := exists_isGaugeMap hG ht
  have hδ := hgm.pos
  have hε := hw.exponent
  obtain ⟨K₁, hK₁, hKK₁, hK₁Ω⟩ := exists_compact_between hK hw.isOpen hKΩ
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_deviation_le hw hK₁ hK₁Ω
  set c := |C₀| * C₁
  have hc0 : 0 ≤ c := mul_nonneg (abs_nonneg _) hC₁0
  set ε' := min ε (1 / 2) / 2
  have hε'0 : 0 < ε' := half_pos (lt_min hε (by norm_num))
  have hε'ε : ε' ≤ ε := (half_le_self (lt_min hε (by norm_num)).le).trans (min_le_left _ _)
  have hsub : closedBall (0 : Fin 3 → Matrix n n ℂ) (δ / 2) ⊆ ball 0 δ :=
    closedBall_subset_ball (half_lt_self hδ)
  -- the bounds, which do not depend on the cutoff
  obtain ⟨M, hM⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn
    (((hgm.smooth.2.fderiv_of_isOpen isOpen_ball (m := ∞) le_rfl).continuousOn).mono hsub)
  obtain ⟨D, hD⟩ := exists_norm_le_inv hw hK₁ hK₁Ω
  choose C₂ hC₂ using fun μ => exists_norm_fderiv_le hG ht hw hK₁ hK₁Ω μ
  obtain ⟨B, hB0, hB⟩ := exists_thin_cutoff
    (hK.inter_right (isClosed_eq (continuous_apply (3 : Fin 4)) (continuous_const (y := (0 : ℝ)))))
    (isOpen_interior.inter hO) (fun z hz => ⟨hKK₁ hz.1, hKO z hz.1 hz.2⟩) fun z hz => hz.2
  set E := fun μ => |M| * (|C₂ μ| + B * C₁)
  have hE0 : ∀ μ, 0 ≤ E μ := fun μ => by positivity
  refine ⟨K₁, hK₁, hK₁Ω, fun r hr => ?_⟩
  obtain ⟨η, hη, hη1, hηδ⟩ : ∃ η > 0, η ≤ 1 ∧
      ∀ y : ℝ, 0 < y → y < η → C₁ * y ^ ε ≤ δ / 2 ∧ (c + ∑ μ, E μ) * y ^ ε' ≤ r := by
    have h : ∀ a b s : ℝ, 0 < s → 0 < b → ∀ᶠ y : ℝ in 𝓝 0, a * y ^ s < b := fun a b s hs hb =>
      ((Real.continuousAt_rpow_const 0 s (Or.inr hs.le)).const_mul a).eventually_lt_const
        (by simpa [Real.zero_rpow hs.ne'])
    obtain ⟨η, hη, hηδ⟩ := Metric.eventually_nhds_iff.1
      ((h C₁ _ ε hε (half_pos hδ)).and (h (c + ∑ μ, E μ) r ε' hε'0 hr))
    exact ⟨min η 1, lt_min hη one_pos, min_le_right _ _, fun y hy hy' => (hηδ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hy]
      exact hy'.trans_le (min_le_left _ _))).imp le_of_lt le_of_lt⟩
  obtain ⟨χ, hχ, hχc, hχO, hχI, ⟨V₁, hV₁, hKV₁, hχ1⟩, hχB⟩ := hB η hη
  set S := tsupport χ
  set ψ := deviation t e Φ
  set p : Coord → Fin 3 → Matrix n n ℂ := fun z => χ z • ψ z with hp
  have hp0 : ∀ z ∉ S, p z = 0 := fun z hz => by
    simp [p, image_eq_zero_of_notMem_tsupport hz]
  have hSK : ∀ z ∈ S ∩ upperPart, z ∈ K₁ ∩ upperPart ∧ z ∈ Ω ∩ upperPart ∧ z 3 < η := fun z hz =>
    ⟨⟨interior_subset (hχO hz.1).1.1, hz.2⟩, ⟨hK₁Ω (interior_subset (hχO hz.1).1.1), hz.2⟩,
      (le_abs_self _).trans_lt (hχO hz.1).2⟩
  have hpψ : ∀ z, ‖p z‖ ≤ ‖ψ z‖ := fun z => by
    rw [hp, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hχI z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχI z).2
  have hpδ : ∀ z ∈ upperPart, p z ∈ closedBall 0 (δ / 2) := fun z hz => by
    rw [mem_closedBall_zero_iff]
    by_cases hzS : z ∈ S
    · obtain ⟨h1, -, h3⟩ := hSK z ⟨hzS, hz⟩
      exact (hpψ z).trans ((hC₁ z h1).trans (hηδ _ hz h3).1)
    · rw [hp0 z hzS, norm_zero]; exact (half_pos hδ).le
  have hpL : ∀ z ∈ upperPart, ∀ a, p z a ∈ Submodule.span ℝ (Gauge.lieAlgebra G) :=
    fun z hz a => by
    by_cases hzS : z ∈ S
    · exact Submodule.smul_mem _ _ (deviation_mem (fun a => Submodule.subset_span (ht.1 a)) hw
        (hSK z ⟨hzS, hz⟩).2.1 a)
    · rw [hp0 z hzS]; exact zero_mem _
  have hps : ∀ z ∈ upperPart, ContDiffAt ℝ ∞ p z := fun z hz => by
    by_cases hzS : z ∈ S
    · exact hχ.contDiffAt.smul ((contDiffOn_deviation hw).contDiffAt
        ((hw.isOpen.inter isOpen_upperPart).mem_nhds (hSK z ⟨hzS, hz⟩).2.1))
    · exact (contDiffAt_const (c := 0)).congr_of_eventuallyEq
        (mem_of_superset ((isClosed_tsupport χ).isOpen_compl.mem_nhds hzS) hp0)
  have hspec := fun z (hz : z ∈ upperPart) => hgm.spec (p z) (hsub (hpδ z hz)) (hpL z hz)
  have h01 : km 0 = 1 ∧ hm 0 = 1 := by
    have h := (hgm.spec 0 (mem_ball_self hδ) fun a => zero_mem _).2.2.1
    simp only [norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h
  set N := ‖(1 : Matrix n n ℂ)‖ + c
  have hN0 : 0 ≤ N := add_nonneg (norm_nonneg _) hc0
  have hpow : ∀ z ∈ S ∩ upperPart, ∀ {s s' : ℝ}, s' ≤ s → z 3 ^ s ≤ z 3 ^ s' := fun z hz s s' hs =>
    Real.rpow_le_rpow_of_exponent_ge hz.2 ((hSK z hz).2.2.le.trans hη1) hs
  have hest : ∀ z ∈ S ∩ upperPart, (‖km (p z) - 1‖ ≤ c * z 3 ^ ε ∧ ‖hm (p z) - 1‖ ≤ c * z 3 ^ ε) ∧
      ‖km (p z)‖ ≤ N ∧ ‖hm (p z)‖ ≤ N := fun z hz => by
    have h1 : C₀ * ‖p z‖ ≤ c * z 3 ^ ε := by
      rw [mul_assoc]
      exact mul_le_mul (le_abs_self _) ((hpψ z).trans (hC₁ z (hSK z hz).1)) (norm_nonneg _)
        (abs_nonneg _)
    have h2 : c * z 3 ^ ε ≤ c := mul_le_of_le_one_right hc0
      ((hpow z hz hε.le).trans_eq (Real.rpow_zero _))
    have h3 := (hspec z hz.2).2.2.1
    refine ⟨⟨h3.1.trans h1, h3.2.trans h1⟩, ?_, ?_⟩
    · rw [← add_sub_cancel 1 (km (p z))]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((h3.1.trans h1).trans h2))
    · rw [← add_sub_cancel 1 (hm (p z))]
      exact (norm_add_le _ _).trans (add_le_add le_rfl ((h3.2.trans h1).trans h2))
  have hder : ∀ z ∈ S ∩ upperPart, ∀ μ, ‖fderiv ℝ (fun w => hm (p w)) z (Pi.single μ 1)‖ ≤
      E μ * z 3 ^ (ε' - 1) := fun z hz μ => by
    obtain ⟨h1, h2, -⟩ := hSK z hz
    have hy : 0 < z 3 := hz.2
    have hψd : DifferentiableAt ℝ ψ z := ((contDiffOn_deviation hw).contDiffAt
      ((hw.isOpen.inter isOpen_upperPart).mem_nhds h2)).differentiableAt (by simp)
    have hχd : DifferentiableAt ℝ χ z := hχ.contDiffAt.differentiableAt (by simp)
    have hmd : DifferentiableAt ℝ hm (p z) := (hgm.smooth.2.contDiffAt
      (isOpen_ball.mem_nhds (hsub (hpδ z hz.2)))).differentiableAt (by simp)
    have h3 : ‖fderiv ℝ χ z (Pi.single μ 1)‖ ≤ B * (z 3)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀' hy]
      simpa only [abs_of_pos hy] using hχB z μ
    rw [mul_assoc, add_mul]
    refine norm_fderiv_comp_smul_le hχd hψd hmd ((hM _ (hpδ z hz.2)).trans (le_abs_self _)) (hχI z)
      ((hC₂ μ z h1).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.rpow_nonneg (le_of_lt hz.2) _))) ?_
    calc _ ≤ B * (z 3)⁻¹ * (C₁ * z 3 ^ ε) :=
          mul_le_mul h3 (hC₁ z h1) (norm_nonneg _) (mul_nonneg hB0 (inv_pos.2 hy).le)
      _ = B * C₁ * z 3 ^ (ε - 1) := by rw [Real.rpow_sub_one hy.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow z hz (by linarith)) (mul_nonneg hB0 hC₁0)
  have hconj : ∀ z ∈ S ∩ upperPart, ∀ X, ‖X‖ ≤ D * (z 3)⁻¹ →
      ‖km (p z) * X * hm (p z) - X‖ ≤ c * |D| * (N + 1) * z 3 ^ (ε' - 1) := fun z hz X hX => by
    have hy : 0 < z 3 := hz.2
    obtain ⟨⟨h1, h2⟩, -, h3⟩ := hest z hz
    refine (norm_conj_sub_le h1 h2 h3 (hX.trans (mul_le_mul_of_nonneg_right (le_abs_self D)
      (inv_pos.2 hy).le))).trans ?_
    calc c * z 3 ^ ε * (|D| * (z 3)⁻¹) * (N + 1) = c * |D| * (N + 1) * z 3 ^ (ε - 1) := by
          rw [Real.rpow_sub_one hy.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow z hz (by linarith)) (by positivity)
  set T := fun μ => c * |D| * (N + 1) + (N + 1) * E μ
  have hT0 : ∀ μ, 0 ≤ T μ := fun μ => add_nonneg (by positivity)
    (mul_nonneg (by positivity) (hE0 μ))
  have hTμ : ∀ μ, T μ ≤ c + ∑ μ, T μ := fun μ =>
    (Finset.single_le_sum (fun μ _ => hT0 μ) (Finset.mem_univ μ)).trans (le_add_of_nonneg_left hc0)
  have h1S : ∀ z ∉ S, hm (p z) = 1 ∧ km (p z) = 1 := fun z hz => by rw [hp0 z hz]; exact h01.symm
  have hes : ∀ z ∉ S, (fun w => hm (p w)) =ᶠ[𝓝 z] fun _ => 1 := fun z hz => mem_of_superset
    ((isClosed_tsupport χ).isOpen_compl.mem_nhds hz) fun w hw => (h1S w hw).1
  have hET : c + ∑ μ, E μ ≤ c + ∑ μ, T μ := add_le_add le_rfl (Finset.sum_le_sum fun μ _ => by
    have h1 : 0 ≤ c * |D| * (N + 1) := by positivity
    nlinarith [mul_nonneg hN0 (hE0 μ)])
  have hsize : ∀ z ∈ S ∩ upperPart, edgeSize (fun w => hm (p w)) z ≤
      (c + ∑ μ, E μ) * z 3 ^ ε' := fun z hz => by
    have hy : 0 < z 3 := hz.2
    rw [add_mul]
    refine add_le_add ((hest z hz).1.2.trans (mul_le_mul_of_nonneg_left (hpow z hz hε'ε) hc0)) ?_
    calc _ ≤ z 3 * ∑ μ, E μ * z 3 ^ (ε' - 1) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun μ _ => hder z hz μ) hy.le
      _ = _ := by
          rw [← Finset.sum_mul, Real.rpow_sub_one hy.ne']
          field_simp
  refine ⟨S, fun z => hm (p z), fun z => km (p z), fun z μ => km (p z) * A z μ * hm (p z) +
      km (p z) * fderiv ℝ (fun w => hm (p w)) z (Pi.single μ 1),
    fun z μ => km (p z) * Φ z μ * hm (p z), ε', c + ∑ μ, T μ,
    ⟨hχc, fun z hz => ⟨interior_subset (hχO hz).1.1, (hχO hz).1.2⟩, h1S⟩,
    ⟨fun z hz => ((hgm.smooth.2.contDiffAt (isOpen_ball.mem_nhds (hsub (hpδ z hz)))).comp z
      (hps z hz)).contDiffWithinAt, fun z hz => ((hgm.smooth.1.contDiffAt
        (isOpen_ball.mem_nhds (hsub (hpδ z hz)))).comp z (hps z hz)).contDiffWithinAt⟩,
    fun z hz => ⟨(hspec z hz).1.2.1, (hspec z hz).1.1, (hspec z hz).1.2.2⟩, fun _ _ => rfl,
    fun _ _ => rfl, hε'0, fun z hz => ?_, fun z hz μ => ?_, fun z hz h0 => ?_,
    fun z hz h0 hA hΦ => ?_⟩
  · have hy : 0 ≤ z 3 ^ ε' := Real.rpow_nonneg (le_of_lt hz) _
    by_cases hzS : z ∈ S
    · have h1 := hsize z ⟨hzS, hz⟩
      exact ⟨h1.trans (mul_le_mul_of_nonneg_right hET hy),
        h1.trans (hηδ _ hz (hSK z ⟨hzS, hz⟩).2.2).2⟩
    · rw [edgeSize_eq_zero (hes z hzS)]
      exact ⟨mul_nonneg ((hT0 0).trans (hTμ 0)) hy, hr.le⟩
  · have hy := Real.rpow_nonneg (le_of_lt hz.2) (ε' - 1)
    show ‖km (p z) * A z μ * hm (p z) + km (p z) * fderiv ℝ (fun w => hm (p w)) z (Pi.single μ 1) -
      A z μ‖ ≤ _ ∧ ‖km (p z) * Φ z μ * hm (p z) - Φ z μ‖ ≤ _
    by_cases hzS : z ∈ S
    · obtain ⟨h1, -, h3⟩ := hSK z ⟨hzS, hz.2⟩
      obtain ⟨hA, hΦ⟩ := hD z h1 (h3.le.trans hη1) μ
      have hNE : 0 ≤ (N + 1) * E μ := mul_nonneg (by positivity) (hE0 μ)
      refine ⟨?_, (hconj z ⟨hzS, hz.2⟩ _ hΦ).trans (mul_le_mul_of_nonneg_right
        ((le_add_of_nonneg_right hNE).trans (hTμ μ)) hy)⟩
      rw [add_sub_right_comm]
      refine (norm_add_le _ _).trans ((add_le_add (hconj z ⟨hzS, hz.2⟩ _ hA)
        ((norm_mul_le _ _).trans (mul_le_mul ((hest z ⟨hzS, hz.2⟩).2.1.trans (by linarith))
          (hder z ⟨hzS, hz.2⟩ μ) (norm_nonneg _) (by positivity : 0 ≤ N + 1)))).trans ?_)
      rw [← mul_assoc (N + 1), ← add_mul]
      exact mul_le_mul_of_nonneg_right (hTμ μ) hy
    · have h0 : 0 ≤ (c + ∑ μ, T μ) * z 3 ^ (ε' - 1) := mul_nonneg ((hT0 μ).trans (hTμ μ)) hy
      rw [(hes z hzS).fderiv_eq, (h1S z hzS).1, (h1S z hzS).2]
      simpa using h0
  · have h := isPolyhomogeneousAt_algebraicGauge hG ht hgm hw (hKΩ hz) h0
    have hpe : ∀ w ∈ V₁, p w = ψ w := fun w hw => by rw [hp]; simp [hχ1 w hw]
    refine ⟨h.2.1.congr hV₁ (hKV₁ ⟨hz, h0⟩) fun w hw => ?_,
      h.2.2.congr hV₁ (hKV₁ ⟨hz, h0⟩) fun w hw => by rw [hpe w hw.1]⟩
    have he : (fun w => hm (p w)) =ᶠ[𝓝 w] fun w => hm (ψ w) :=
      mem_of_superset (hV₁.mem_nhds hw.1) fun v hv => congrArg hm (hpe v hv)
    rw [he.fderiv_eq, hpe w hw.1]
  · have hpp : IsPolyhomogeneousAt p z := (IsPolyhomogeneousAt.of_contDiffOn hw.isOpen hz
      hχ.contDiffOn).bilinear (.lsmul ℝ ℝ) (isPolyhomogeneousAt_deviation hw hz hΦ)
    have hcomp : ∀ {f : (Fin 3 → Matrix n n ℂ) → Matrix n n ℂ}, ContDiffOn ℝ ∞ f (ball 0 δ) →
        IsPolyhomogeneousAt (fun w => f (p w)) z := fun hf =>
      hpp.comp h0 hw.isOpen hz hε (fun K' hK' hK'Ω => by
        obtain ⟨C, -, hC⟩ := exists_norm_deviation_le hw hK' hK'Ω
        exact ⟨C, fun w hw => (hpψ w).trans (hC w hw)⟩) isOpen_ball (isCompact_closedBall _ _) hsub
        (fun w hw => hpδ w hw.2) hf
    have hh := hcomp hgm.smooth.2
    have hk := hcomp hgm.smooth.1
    have hμ : ∀ {X : Coord → Fin 4 → Matrix n n ℂ}, IsPolyhomogeneousAt X z → ∀ μ,
        IsPolyhomogeneousAt (fun w => km (p w) * X w μ * hm (p w)) z := fun hX μ =>
      (hk.bilinear (.mul ℝ _) (hX.clm
        (.proj (R := ℝ) (φ := fun _ : Fin 4 => Matrix n n ℂ) μ))).bilinear (.mul ℝ _) hh
    exact ⟨.pi fun μ => (hμ hA μ).add (hk.bilinear (.mul ℝ _) (hh.fderiv μ)), .pi (hμ hΦ)⟩

end FurtherNotions.NahmPole

end
