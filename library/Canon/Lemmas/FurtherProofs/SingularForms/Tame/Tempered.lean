/-
Families of systems of closed curves over the complement of a link are tempered.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.Tempered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Uniform.TimeCut
import Canon.Lemmas.FurtherProofs.SingularForms.Loops
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.Spread
import Canon.Lemmas.FurtherProofs.SingularForms.Tame.Volume

/-!
# Tempered families of closed curves

Systems of loops over the complement of a link whose sizes of all orders lie in a growth class are a
tempered family.  Their solid tori are covered by tempered boxes, and the number of the boxes lies
in the growth class, too.

## Main results

* `FurtherProofs.InstantonKnot.LoopSystem.isTempered_of_hasSize`: the systems.
* `FurtherProofs.InstantonKnot.LoopSystem.isTemperedBox_of_hasSize`,
  `FurtherProofs.InstantonKnot.LoopSystem.exists_isTemperedBox`: the boxes.
-/

open scoped Manifold ContDiff Quaternion NNReal
open SingularInstanton Set Manifold MeasureTheory Metric

noncomputable section

namespace FurtherProofs.InstantonKnot.LoopSystem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {T : MetricFrame I N 3} {V : Set ℍ[ℝ]} {G R : Gram} {A₀ : Form}
  {F : QuaternionBundle T} {p : N → ℍ[ℝ]}

/-- The monodromies lie in the unit ball. -/
theorem IsStandard.norm_monodromy_le {ι : Type} {S : LoopSystem F ι} {r : ℝ}
    (hS : S.IsStandard V A₀ p r) (h : IsReading V G A₀ R F p) (hA : ∀ a, SmoothOn (A₀ a) V)
    (h0 : ∀ a, ∀ x ∈ V, (A₀ a x).re = 0) (j : ι) (y : Plane) : ‖S.monodromy j y‖ ≤ 1 := by
  let α : ℝ × Plane → ℍ[ℝ] := fun z => alongCurve A₀ (fun t => p (S.loop j (t, z.2))) z.1
  have h1 : ContDiff ℝ ∞ α := h.contDiff_alongCurve hA (q := fun z : ℝ × Plane => p (S.loop j z))
    (contMDiff_iff_contDiff.1 (h.contMDiff.comp (S.contMDiff_loop j)))
    fun z => ⟨hS.mem j z, S.loop j z, rfl⟩
  have h2 : PropertyP.IsImaginaryPath fun t => α (t, y) :=
    ⟨h1.continuous.comp (Continuous.prodMk_left y), fun t => by
      simp [α, alongCurve, h0 _ _ (hS.mem j (t, y))]⟩
  rw [hS.monodromy_eq, norm_smul, discCut, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (norm_nonneg _) (h2.norm_transport _).le

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N]
  [BorelSpace N] [T2Space N] [BoundarylessManifold I N] {Λ : Type*} {ι : Λ → Type}
  {D : Subalgebra ℝ≥0 (Λ → ℝ≥0)} {S : ∀ α, LoopSystem F (ι α)} (h : IsReading V G A₀ R F p)
  (hA : ∀ a, SmoothOn (A₀ a) V) (h0 : ∀ a, ∀ x ∈ V, (A₀ a x).re = 0)
  (hS : ∀ m, ∃ s ∈ D, ∀ α, (S α).HasSize V G A₀ p m (s α))
include h hA h0 hS

/-- **Families of systems of closed curves** are tempered. -/
theorem isTempered_of_hasSize [∀ α, Fintype (ι α)] {f : ∀ α, (ι α → ℍ[ℝ]) → ℝ}
    (hf : ∀ α, ContDiff ℝ ∞ (f α))
    (hc : ∀ α (u : ℍ[ℝ]), ‖u‖ = 1 → ∀ x, f α (fun j => u * x j * star u) = f α x)
    (hfD : ∀ m, ∃ C ∈ D, ∀ (α : Λ) (x : ι α → ℍ[ℝ]), ‖x‖ ≤ 1 →
      ‖iteratedFDeriv ℝ m (f α) x‖₊ ≤ C α)
    (hι : (fun α => (Fintype.card (ι α) : ℝ≥0)) ∈ D) : IsTempered D S f where
  contDiff := hf
  apply_conj := hc
  card_mem := hι
  exists_function_le := hfD
  norm_monodromy_le α j y := by
    obtain ⟨s, -, h1⟩ := hS 0
    obtain ⟨r, hr, -⟩ := (h1 α).exists_isStandard
    exact hr.norm_monodromy_le h hA h0 j y
  exists_monodromy_le m := by
    obtain ⟨C, n, h1⟩ := exists_norm_iteratedFDeriv_monodromy_le h hA h0 m
    obtain ⟨s, hs, h2⟩ := hS (m + 1)
    exact ⟨_, D.smul_mem (D.pow_mem hs n) C, fun α => h1 (S α) (s α) (h2 α)⟩
  exists_form_le m := by
    obtain ⟨C, n, h1⟩ := exists_enorm_iteratedFDeriv_form_le h hA h0 m
    obtain ⟨s, hs, h2⟩ := hS (m + 2)
    exact ⟨_, D.smul_mem (D.pow_mem hs n) C, fun α => h1 (S α) (s α) (h2 α)⟩
  exists_map_le := by
    obtain ⟨C, n, h1⟩ := exists_map_loop_le h
    obtain ⟨s, hs, h2⟩ := hS 2
    exact ⟨_, D.smul_mem (D.pow_mem hs n) C, fun α => h1 (S α) (s α) (h2 α)⟩
  exists_mfderiv_le := by
    obtain ⟨C, n, h1⟩ := exists_mfderiv_loop_eq h
    obtain ⟨s, hs, h2⟩ := hS 1
    exact ⟨_, D.smul_mem (D.pow_mem hs n) C, fun α j p hp v =>
      h1 (S α) (s α) (h2 α) j p v (mem_closedBall_zero_iff.1 hp.2)⟩
  exists_core_le := by
    obtain ⟨s, hs, h1⟩ := hS 0
    refine ⟨s, hs, fun α y hy => ?_⟩
    obtain ⟨r, hr, -, h2⟩ := (h1 α).exists_isStandard
    rw [hr.core_eq, mem_closedBall_zero_iff] at hy
    exact h2.trans (mul_le_mul_of_nonneg_left (by linarith) (s α).2)

/-- **Boxes of closed curves** are tempered. -/
theorem isTemperedBox_of_hasSize {k : ∀ α, ι α} {b : ∀ α, Box T ((S α).loop (k α))}
    {χ : Λ → ℝ × Plane → ℝ} (hχ : ∀ n, HasUniformDerivs D n χ)
    (hb : ∀ α, tsupport (χ α) ⊆ (b α).map.source)
    (hc : ∀ α, tsupport (χ α) ⊆ Icc Real.pi (4 * Real.pi + (S α).width) ×ˢ (S α).core) :
    IsTemperedBox D b χ := by
  have h1 (α) : ContDiff ℝ ∞ (χ α) := contDiff_infty.2 fun n => (hχ n).contDiff α
  have h2 (α) : tsupport (χ α) ⊆ Icc 0 (5 * Real.pi) ×ˢ ball 0 1 := fun z hz =>
    ⟨⟨Real.pi_pos.le.trans (hc α hz).1.1, (hc α hz).1.2.trans (by linarith [(S α).width_le])⟩,
      mem_ball_zero_iff.2 ((S α).norm_lt (hc α hz).2)⟩
  have h3 (α) : HasCompactSupport (χ α) :=
    (isCompact_Icc.prod (isCompact_closedBall 0 1)).of_isClosed_subset (isClosed_tsupport _)
      ((h2 α).trans (prod_mono_right ball_subset_closedBall))
  have h4 (α) : tsupport (χ α) ⊆ univ ×ˢ ball 0 1 := (h2 α).trans (prod_mono_left (subset_univ _))
  exact {
    contDiff := h1
    hasCompactSupport := h3
    tsupport_subset := hb
    mem_Icc := fun α _ hz => (hc α hz).1
    mem_core := fun α _ hz => (hc α hz).2
    exists_spread_le := by
      obtain ⟨C, n, h5⟩ := exists_enorm_spread_le_of_hasSize h
      obtain ⟨s, hs, h6⟩ := hS 1
      obtain ⟨B, hB, h7⟩ := hχ 0
      exact ⟨_, D.mul_mem (D.smul_mem (D.pow_mem hs n) C) hB, fun α => h5 _ _ (h6 α) _ (b α) (χ α)
        (B α) (hb α) (h4 α) (h7 α).nnnorm_apply_le⟩
    exists_orderSize_spread_le := fun m => by
      obtain ⟨C, n, h5⟩ := exists_orderSize_spread_le_of_hasSize h hA h0 m
      obtain ⟨s, hs, h6⟩ := hS (m + 2)
      obtain ⟨B, hB, h7⟩ := hχ m
      exact ⟨_, D.mul_mem (D.smul_mem (D.pow_mem hs n) C) hB, fun α => h5 _ _ (h6 α) _ (b α) (χ α)
        (B α) (h1 α) (h3 α) (hb α) (h2 α) fun k hk => (h7 α).nnnorm_le hk⟩
    exists_volume_le := by
      obtain ⟨C, n, h5⟩ := exists_restrict_volume_le h
      obtain ⟨s, hs, h6⟩ := hS 1
      exact ⟨_, D.smul_mem (D.pow_mem hs n) C, fun α =>
        h5 _ _ (h6 α) _ (b α) _ (hb α) (h3 α) (h4 α)⟩ }

/-- **The solid tori** are covered by tempered boxes. -/
theorem exists_isTemperedBox {ψ : Λ → Plane → ℝ} (hψ : ∀ α, ContDiff ℝ ∞ (ψ α))
    (hψS : ∀ α, tsupport (ψ α) ⊆ (S α).core)
    (hψD : ∀ m, ∃ C ∈ D, ∀ α y, ‖iteratedFDeriv ℝ m (ψ α) y‖₊ ≤ C α) :
    ∃ (κ : (Σ α, ι α) → Type) (_ : ∀ i, Fintype (κ i))
      (b : ∀ i : Σ i, κ i, Box T ((S i.1.1).loop i.1.2)) (χ : (Σ i, κ i) → ℝ × Plane → ℝ),
      (fun i => (Fintype.card (κ i) : ℝ≥0)) ∈ growthSigma D ι ∧
        IsTemperedBox (growthSigma (growthSigma D ι) κ) (S := fun i : Σ i, κ i => S i.1.1) b χ ∧
          ∀ i p, ∑ j, χ ⟨i, j⟩ p =
            GaugeAnalysis.timeCut (S i.1).width (p.1 - 2 * Real.pi) * ψ i.1 p.2 := by
  obtain ⟨C₁, n₁, h1⟩ := exists_injOn_loop h
  obtain ⟨s, hs, h2⟩ := hS 2
  let A : Λ → ℝ≥0 := (C₁ + 1) • s ^ n₁
  have hA1 (α : Λ) : 1 ≤ A α :=
    one_le_mul le_add_self (one_le_pow_of_one_le' (h2 α).one_le n₁)
  have hA2 (α : Λ) (m : ℕ) : 0 < A α ^ m := pow_pos (one_pos.trans_le (hA1 α)) m
  have hAD : A ∈ D := D.smul_mem (D.pow_mem hs n₁) _
  obtain ⟨K, hK⟩ := exists_small_partition
  choose κ hκ c e hcard he hem hsum using fun α : Λ => hK (A α)⁻¹
    (inv_pos.2 (one_pos.trans_le (hA1 α))) (inv_le_one_of_one_le₀ (hA1 α))
  have hb (i : Σ i : (Σ α, ι α), κ i.1) : ∃ b : Box T ((S i.1.1).loop i.1.2),
      b.map.source = ball (c i.1.1 i.2) ((A i.1.1)⁻¹ : ℝ≥0) ∩ {z | ‖z.2‖ < 1} := by
    have : (volume : Measure (ℝ × Plane)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
    refine exists_box_of_injOn ((S i.1.1).contMDiff_loop i.1.2) ?_ (isOpen_ball.inter (isOpen_lt
      (continuous_norm.comp continuous_snd) continuous_const)) (h1 _ _ (h2 i.1.1) _ _ _ ?_)
      fun z hz => (S i.1.1).injective_mfderiv i.1.2 (le_of_lt hz.2)
    · let x := (S i.1.1).loop i.1.2 0
      have h3 := Module.finrank_eq_card_basis
        ((T.isLocalFrameOn (T.index x)).toBasisAt (T.mem_source_index x))
      rw [Fintype.card_fin] at h3
      rw [Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
      exact h3.symm
    · have h3 : C₁ * s i.1.1 ^ n₁ ≤ A i.1.1 := mul_le_mul_left le_self_add _
      exact (mul_le_mul_left h3 _).trans_eq (mul_inv_cancel₀ (one_pos.trans_le (hA1 _)).ne')
  choose b hb using hb
  let φ (α : Λ) (z : ℝ × Plane) : ℝ :=
    GaugeAnalysis.timeCut (S α).width (z.1 - 2 * Real.pi) * ψ α z.2
  have hφS (α : Λ) : tsupport (φ α) ⊆ Icc Real.pi (4 * Real.pi + (S α).width) ×ˢ (S α).core := by
    refine fun z hz => ⟨?_, hψS α (tsupport_comp_subset_preimage (ψ α) continuous_snd
      (tsupport_mul_subset_right hz))⟩
    refine closure_minimal (t := Prod.fst ⁻¹' Icc Real.pi (4 * Real.pi + (S α).width))
      (fun z hz => ?_) (isClosed_Icc.preimage continuous_fst) (tsupport_mul_subset_left hz)
    have h3 := not_imp_comm.1 (GaugeAnalysis.timeCut_eq_zero (S α).width_pos) hz
    exact ⟨by linarith [h3.1, (S α).width_le], by linarith [h3.2]⟩
  have hφD (n : ℕ) : HasUniformDerivs D n φ := by
    refine .bilinear (B := fun _ => ContinuousLinearMap.mul ℝ ℝ) ⟨1, D.one_mem, fun _ => by simp⟩
      (.comp_clm (L := fun _ => ContinuousLinearMap.fst ℝ ℝ Plane)
        (hasUniformDerivs_timeCut ⟨_, D.smul_mem hs 2, fun α => ?_⟩ (-(2 * Real.pi)))
          ⟨1, D.one_mem, fun _ => ContinuousLinearMap.norm_fst_le _ _ _⟩)
      (.comp_clm (L := fun _ => ContinuousLinearMap.snd ℝ ℝ Plane)
        (.of_forall (fun α => (hψ α).of_le (mod_cast le_top)) hψD)
          ⟨1, D.one_mem, fun _ => ContinuousLinearMap.norm_snd_le _ _ _⟩)
    obtain ⟨r, hr, -, h3⟩ := (h2 α).exists_isStandard
    have h4 : 0 < r := pos_of_mul_pos_right (one_pos.trans_le h3) (s α).2
    rw [hr.width_eq, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (by positivity),
      inv_div, div_le_iff₀ h4]
    simpa [mul_assoc] using h3
  let D' := growthSigma (growthSigma D ι) fun i => κ i.1
  have hl {C : Λ → ℝ≥0} (hC : C ∈ D) : (fun i => C i.1.1) ∈ D' :=
    ⟨fun i => C i.1, ⟨C, hC, fun _ => le_rfl⟩, fun _ => le_rfl⟩
  have heD (n : ℕ) : HasUniformDerivs D' n fun i => e i.1.1 i.2 := by
    refine .of_forall (fun i => (he _ _).1.of_le (mod_cast le_top)) fun m =>
      ⟨_, hl (D.mul_mem (const_mem_growth (K m)) (D.pow_mem hAD m)), fun i z => ?_⟩
    have h3 := hem i.1.1 i.2 m z
    rw [inv_pow] at h3
    exact (mul_inv_le_iff₀ (hA2 _ _)).1 h3
  refine ⟨fun i => κ i.1, fun i => hκ i.1, b, fun i z => e i.1.1 i.2 z * φ i.1.1 z, ?_, ?_, ?_⟩
  · refine ⟨(fun _ => K 0) * A ^ 3, D.mul_mem (const_mem_growth _) (D.pow_mem hAD 3), fun i => ?_⟩
    have h3 := hcard i.1
    rw [inv_pow] at h3
    exact (mul_inv_le_iff₀ (hA2 _ _)).1 h3
  · refine isTemperedBox_of_hasSize h hA h0 (fun m => ?_) (fun n =>
      (heD n).bilinear (B := fun _ => ContinuousLinearMap.mul ℝ ℝ) ⟨1, D'.one_mem, fun _ => by simp⟩
        (((hφD n).sigma ι).sigma _)) (fun i z hz => ?_)
          fun i => tsupport_mul_subset_right.trans (hφS _)
    · obtain ⟨s, hs, h3⟩ := hS m
      exact ⟨_, hl hs, fun i => h3 _⟩
    · rw [hb]
      exact ⟨(he _ _).2 (tsupport_mul_subset_left hz),
        (S _).norm_lt (hφS _ (tsupport_mul_subset_right hz)).2⟩
  · refine fun i z => (Finset.sum_mul _ (fun j => e i.1 j z) (φ i.1 z)).symm.trans ?_
    by_cases hz : φ i.1 z = 0
    · exact (mul_eq_zero_of_right _ hz).trans hz.symm
    · have h3 := hφS i.1 (subset_tsupport _ hz)
      rw [hsum i.1 z ⟨⟨Real.pi_pos.le.trans h3.1.1, h3.1.2.trans (by linarith [(S i.1).width_le])⟩,
        mem_closedBall_zero_iff.2 ((S i.1).norm_lt h3.2).le⟩, one_mul]

end FurtherProofs.InstantonKnot.LoopSystem
