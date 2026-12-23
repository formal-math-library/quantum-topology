/-
Filling in bubbles along a family of connections over an orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Limits
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.ChangeError
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.CutCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.OuterExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.OuterGauge
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.SmallCutoff
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.CurvatureForm
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.RestrictLimit

/-!
# Filling in bubbles over orbifolds

The energy of a family of connections concentrates at finitely many points. The connections are
changed near these points, so that little energy is left there.

## Main results

* `FurtherProofs.Orbifold.IsLinearChart.exists_cutoff`: the cut-offs on small shells.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isConnection_of_hole`: the connection which is
  cut off.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_hole`: the connections which are cut off are
  small.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isCut_near`: one point.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_isCut_of_finite`: all points.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Metric MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] [I.Boundaryless] [T2Space X] {T : MetricFrame I X 4}
  {k : T.cover.Index} {p : EuclideanSpace ℝ (Fin 4) → T.cover.piece k}
  {r : T.cover.piece k → EuclideanSpace ℝ (Fin 4)} {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4)}

/-- **Cut-offs on small shells** about a point of an orbifold. -/
theorem IsLinearChart.exists_cutoff (h : IsLinearChart T k p r R θ s L) (hθ : θ ≤ 1 / 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ, 0 < ρ → ρ < R → ∃ χ : X → ℝ, IsSmoothFunction I χ ∧
      (∀ x, χ x ∈ Icc 0 1) ∧ (∀ y, ‖y‖ ≤ 3 / 5 * ρ → χ (proj (p y : Cover I X)) = 0) ∧
      (∀ x ∉ (fun y => proj (p y : Cover I X)) '' closedBall 0 (7 / 10 * ρ), χ x = 1) ∧
      ∀ x i, |T.frameDeriv i χ x| ≤ C / ρ := by
  obtain ⟨C, hC, hcut⟩ := T.cover.exists_cutoff_ball h.toIsFrameChart hθ
    (by norm_num : (0 : ℝ) < 3 / 5) (by norm_num : (3 / 5 : ℝ) < 7 / 10)
  refine ⟨16 * C, by positivity, fun ρ hρ hρR => ?_⟩
  obtain ⟨ψ, hψ, hψ1, hψ2, hψs, hψd⟩ := hcut ρ hρ (by linarith)
  have hcb : closedBall (0 : EuclideanSpace ℝ (Fin 4)) (7 / 10 * ρ) ⊆ ball 0 R :=
    closedBall_subset_ball (by linarith)
  have hc : HasCompactSupport ψ := (((isCompact_closedBall _ _).image_of_continuousOn
    (continuous_subtype_val.comp_continuousOn (h.contMDiffOn.continuousOn.mono hcb))
      ).of_isClosed_subset (isClosed_tsupport _) hψs)
  obtain ⟨f, hf, hfW, hfs, hfd⟩ := T.exists_mean h.isUniformized hψ hc
    (hψs.trans (image_mono hcb)) (S := univ) (div_pos hC hρ).le
    fun u i => by simpa using hψd u i
  have hf1 (x : X) : f x ∈ Icc 0 1 := by
    by_cases hx : x ∈ Function.support f
    · obtain ⟨u, hu, rfl⟩ := hfs hx
      have hu' := image_mono hcb (hψs (subset_tsupport _ hu))
      have hs0 : (0 : ℝ) < s.card := by
        obtain ⟨m, hm, -⟩ := h.isUniformized.surjOn hu' ⟨hu', rfl⟩
        exact Nat.cast_pos.2 (Finset.card_pos.2 ⟨m, hm⟩)
      rw [hfW u hu']
      refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => (hψ1 _).1), ?_⟩
      rw [inv_mul_le_iff₀ hs0, mul_one]
      exact (Finset.sum_le_card_nsmul _ _ 1 fun m _ => (hψ1 _).2).trans_eq (by simp)
    · rw [Function.notMem_support.1 hx]
      exact ⟨le_rfl, zero_le_one⟩
  have hχ : IsSmoothFunction I fun x => 1 - f x := contMDiff_const.sub hf
  refine ⟨fun x => 1 - f x, hχ, fun x => ⟨sub_nonneg.2 (hf1 x).2, sub_le_self _ (hf1 x).1⟩,
    fun y hy => ?_, fun x hx => sub_eq_self.2 (Function.notMem_support.1 fun hx' => hx ?_),
    fun x i => ?_⟩
  · have hyR : y ∈ ball 0 R := mem_ball_zero_iff.2 (by linarith)
    have hyW := mem_image_of_mem (fun y => (p y : Cover I X)) hyR
    have hs0 : (s.card : ℝ) ≠ 0 := by
      obtain ⟨m, hm, -⟩ := h.isUniformized.surjOn hyW ⟨hyW, rfl⟩
      exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm)
    refine sub_eq_zero.2 (((hfW _ hyW).trans ?_).symm)
    rw [Finset.sum_congr rfl fun m hm => by
      rw [← h.apply_isometry hm hyR, hψ2 _ (by simpa using hy)], Finset.sum_const, nsmul_one,
      inv_mul_cancel₀ hs0]
  · obtain ⟨u, hu, rfl⟩ := hfs hx'
    obtain ⟨y, hy, rfl⟩ := hψs (subset_tsupport _ hu)
    exact ⟨y, hy, rfl⟩
  · have h1 := T.frameDeriv_fun_add i (f := fun x => 1 - f x) (g := f) (x := x)
      (hχ.isDiffFunctionAt _) (hf.isDiffFunctionAt _)
    simp only [sub_add_cancel, T.frameDeriv_fun_const] at h1
    rw [eq_neg_of_add_eq_zero_left h1.symm, abs_neg]
    refine (hfd x i).trans ((indicator_le_self' (fun _ _ => by positivity) x).trans_eq ?_)
    norm_num [mul_div_assoc]

section Radius

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

omit [T2Space X] in
/-- **Small balls in an orbifold** on which the errors of a cut-off are small. -/
private theorem IsLinearChart.exists_radius (h : IsLinearChart T k p r R θ s L) {W : Set X}
    (hW : W ∈ 𝓝 (proj (p 0 : Cover I X))) {b C K ρ₀ γ : ℝ} (hb : 0 ≤ b) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hρ₀ : 0 < ρ₀) (hγ : 0 < γ) :
    ∃ ρ ∈ Ioo 0 ρ₀, ρ < R ∧ (∀ y ∈ ball 0 ρ, proj (p y : Cover I X) ∈ W) ∧
      T.volume ((fun y => proj (p y : Cover I X)) '' ball 0 ρ) ≤ 1 ∧
      ENNReal.ofReal b * T.volume ((fun y => proj (p y : Cover I X)) '' ball 0 ρ) ^ (2 / 5 : ℝ) +
        (ENNReal.ofReal (C / ρ) * (ENNReal.ofReal (K * ρ ^ (3 / 10 : ℝ)) *
          T.volume ((fun y => proj (p y : Cover I X)) '' ball 0 ρ) ^ (1 / 5 : ℝ)) +
            ENNReal.ofReal (K * ρ ^ (3 / 10 : ℝ)) ^ 2) ≤ ENNReal.ofReal γ := by
  set c : ℝ := (2 * volume (ball (0 : EuclideanSpace ℝ (Fin 4)) 1)).toReal with hc
  have hvol {ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R) :
      T.volume ((fun y => proj (p y : Cover I X)) '' ball 0 ρ) ≤ ENNReal.ofReal (c * ρ ^ 4) := by
    have h1 : IsOpen ((fun y => (p y : Cover I X)) '' ball 0 ρ) :=
      h.isOpen_image_val isOpen_ball (ball_subset_ball hρR.le)
    have h2 : (fun y => proj (p y : Cover I X)) '' ball 0 ρ =
        proj '' ((fun y => (p y : Cover I X)) '' ball 0 ρ) := by rw [image_image]
    rw [h2]
    refine (T.volume_image_le h1.measurableSet (isOpenMap_proj _ h1).measurableSet).trans
      ((h.volume_image_val_le measurableSet_ball (ball_subset_ball hρR.le)).trans_eq ?_)
    rw [Measure.addHaar_ball_of_pos _ _ hρ, finrank_euclideanSpace_fin,
      ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (by finiteness)]
    ring
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  -- the error as a real function of the radius
  set Q : ℝ → ℝ := fun ρ => b * c ^ (2 / 5 : ℝ) * ρ ^ (8 / 5 : ℝ) +
    (C * K * c ^ (1 / 5 : ℝ) * ρ ^ (1 / 10 : ℝ) + K ^ 2 * ρ ^ (3 / 5 : ℝ)) with hQ
  have hQ0 : ∀ᶠ ρ : ℝ in 𝓝 0, Q ρ < γ := by
    have h1 (e a : ℝ) (he : 0 < e) : ContinuousAt (fun ρ : ℝ => a * ρ ^ e) 0 :=
      continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (.inr he.le))
    have h2 : ContinuousAt Q 0 := (h1 _ _ (by norm_num)).add
      ((h1 _ _ (by norm_num)).add (h1 _ _ (by norm_num)))
    refine h2.eventually_lt continuousAt_const ?_
    rw [hQ]
    dsimp only
    rw [Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    simpa using hγ
  have hc1 : ∀ᶠ ρ : ℝ in 𝓝 0, c * ρ ^ 4 < 1 := by
    have h2 : ContinuousAt (fun ρ : ℝ => c * ρ ^ 4) 0 := by fun_prop
    exact h2.eventually_lt continuousAt_const (by simp)
  have hpW : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin 4)), proj (p y : Cover I X) ∈ W :=
    (continuous_proj.continuousAt.comp (h.contMDiffAt_val (mem_ball_self h.pos)).continuousAt) hW
  obtain ⟨ρ₁, hρ₁, h1⟩ := Metric.eventually_nhds_iff_ball.1 hpW
  obtain ⟨ρ, ⟨h2, h3⟩, hρ, hρρ⟩ := (((hQ0.and hc1).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT (lt_min hρ₀ (lt_min h.pos hρ₁)))).exists
  rw [lt_min_iff, lt_min_iff] at hρρ
  have h4 := hvol hρ hρρ.2.1
  refine ⟨ρ, ⟨hρ, hρρ.1⟩, hρρ.2.1, fun y hy => h1 y (ball_subset_ball hρρ.2.2.le hy),
    h4.trans (ENNReal.ofReal_le_one.2 h3.le), le_trans ?_ (ENNReal.ofReal_le_ofReal h2.le)⟩
  have h5 {e : ℝ} (he : 0 < e) :
      T.volume ((fun y => proj (p y : Cover I X)) '' ball 0 ρ) ^ e ≤
        ENNReal.ofReal (c ^ e * ρ ^ (4 * e)) := by
    refine (ENNReal.rpow_le_rpow h4 he.le).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) he.le, Real.mul_rpow hc0 (by positivity),
      Real.rpow_mul hρ.le]
    norm_cast
  refine (add_le_add (mul_le_mul' le_rfl (h5 (by norm_num))) (add_le_add (mul_le_mul' le_rfl
    (mul_le_mul' le_rfl (h5 (by norm_num)))) le_rfl)).trans_eq ?_
  rw [← ENNReal.ofReal_mul hb, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  have h6 : ρ ^ (3 / 10 : ℝ) * ρ ^ (4 * (1 / 5) : ℝ) = ρ ^ (1 / 10 : ℝ) * ρ := by
    rw [← Real.rpow_add hρ, ← Real.rpow_add_one hρ.ne']
    norm_num
  have h7 : (ρ ^ (3 / 10 : ℝ)) ^ 2 = ρ ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ.le]
    norm_num
  have h8 : ρ ^ (4 * (2 / 5) : ℝ) = ρ ^ (8 / 5 : ℝ) := by norm_num
  have h9 : C / ρ * (K * ρ ^ (3 / 10 : ℝ) * (c ^ (1 / 5 : ℝ) * ρ ^ (4 * (1 / 5) : ℝ))) =
      C * K * c ^ (1 / 5 : ℝ) * ρ ^ (1 / 10 : ℝ) := by
    rw [show ∀ a a' b' : ℝ, C / ρ * (K * a * (a' * b')) = C * K * a' * (a * b') / ρ from
      fun _ _ _ => by ring, h6, ← mul_assoc, mul_div_cancel_right₀ _ hρ.ne']
  rw [hQ, h9, h8, mul_pow, h7]
  ring

end Radius

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A A' : X → FormSpace} {v u V g : X → ℍ[ℝ]} {χ : X → ℝ}
  {N B D K : Set X}

omit [T2Space X] in
/-- **A connection is changed in a hole**, where another one is cut off in a gauge. -/
theorem exists_isConnection_of_hole (hA' : F.IsConnection A')
    (hN : IsOpen N) (hB : IsOpen B) (hBN : B ⊆ N) (hDB : D ⊆ B) (hD : IsClosed D) (hKD : K ⊆ D)
    (hK : IsClosed K) (hu : ∀ x ∈ N, F.IsSmoothAt u x ∧ ‖u x‖ = 1)
    (huA : ∀ x ∈ N, A' x = F.gaugeTransform u A x)
    (hv : ∀ x ∈ N \ K, F.IsSmoothAt v x ∧ ‖v x‖ = 1) (hχ : IsSmoothFunction I χ)
    (hχK : ∀ x ∈ K, χ =ᶠ[𝓝 x] 0) (hχD : ∀ x ∉ D, χ x = 1)
    (hV : ∀ x ∉ K, F.IsSmoothAt V x ∧ ‖V x‖ = 1) (hg : ∀ x ∈ B, F.IsSmoothAt g x ∧ ‖g x‖ = 1)
    (hVg : ∀ x ∈ B \ K, V x = (u x)⁻¹ * v x * g x) :
    ∃ A'', F.IsConnection A'' ∧ (∀ x ∉ D, A'' x = F.gaugeTransform V A' x) ∧
      ∀ x ∈ B, A'' x = F.gaugeTransform g (fun z => χ z • F.gaugeTransform v A z) x := by
  have h0 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q ≠ 0 := norm_ne_zero_iff.1 (by simp [hq])
  have hpt (g : X → ℍ[ℝ]) {a a' : X → FormSpace} {x : X} (h : a x = a' x) :
      F.gaugeTransform g a x = F.gaugeTransform g a' x := PiLp.ext fun i => by
    simp only [gaugeTransform_apply, h]
  -- the two transforms
  have key {x : X} (hx : x ∈ B \ K) :
      F.gaugeTransform V A' x = F.gaugeTransform g (F.gaugeTransform v A) x := by
    have hxu := hu x (hBN hx.1)
    have hxv := hv x ⟨hBN hx.1, hx.2⟩
    have hui : F.IsSmoothAt (fun z => (u z)⁻¹) x := isSmoothAt_inv hxu.1 (h0 hxu.2)
    have huv : F.IsDiffAt ((fun z => (u z)⁻¹) * v) x := (isSmoothAt_mul hui hxv.1).isDiffAt
    have h1 : V =ᶠ[𝓝 x] (fun z => (u z)⁻¹) * v * g := by
      filter_upwards [(hB.sdiff hK).mem_nhds hx] with z hz using hVg z hz
    rw [gaugeTransform_congr h1, gaugeTransform_mul_apply huv (hg x hx.1).1.isDiffAt
      (mul_ne_zero (inv_ne_zero (h0 hxu.2)) (h0 hxv.2))]
    refine hpt g ?_
    rw [gaugeTransform_mul_apply hui.isDiffAt hxv.1.isDiffAt (inv_ne_zero (h0 hxu.2))]
    refine hpt v ?_
    rw [hpt _ (huA x (hBN hx.1)), ← gaugeTransform_mul_apply hxu.1.isDiffAt hui.isDiffAt
      (h0 hxu.2), gaugeTransform_congr (v := u * fun z => (u z)⁻¹) (w := 1), gaugeTransform_one]
    filter_upwards [hN.mem_nhds (hBN hx.1)] with z hz using mul_inv_cancel₀ (h0 (hu z hz).2)
  have hZ : F.IsConnection (0 : X → FormSpace) := isConnection_zero
  have hVs {x : X} (hx : x ∉ K) := hA'.isSmoothAt_gaugeTransform (u := V)
    (eventually_of_mem (hK.isOpen_compl.mem_nhds hx) hV)
  have hgs {x : X} (hx : x ∈ B) := hZ.isSmoothAt_gaugeTransform (u := g)
    (eventually_of_mem (hB.mem_nhds hx) hg)
  have hχ' : IsSmoothFunction I fun x => 1 - χ x := contMDiff_const.sub hχ
  have hD1 {x : X} (hx : x ∉ D) : χ x • F.gaugeTransform V A' x +
      (1 - χ x) • F.gaugeTransform g 0 x = F.gaugeTransform V A' x := by
    rw [hχD x hx, one_smul, sub_self, zero_smul, add_zero]
  refine ⟨fun x => χ x • F.gaugeTransform V A' x + (1 - χ x) • F.gaugeTransform g 0 x,
    ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩, fun x hx => hD1 hx, fun x hx => ?_⟩
  · by_cases hxD : x ∈ D
    · by_cases hxK : x ∈ K
      · refine (hgs (hDB hxD)).1.congr_of_eventuallyEq ((hχK x hxK).mono fun z hz => ?_)
        simp only [hz, Pi.zero_apply, zero_smul, zero_add, sub_zero, one_smul]
      · exact ((hVs hxK).1.smul (isSmoothFunction_iff.1 hχ x)).add
          ((hgs (hDB hxD)).1.smul (isSmoothFunction_iff.1 hχ' x))
    · exact (hVs fun h => hxD (hKD h)).1.congr_of_eventuallyEq
        (eventually_of_mem (hD.isOpen_compl.mem_nhds hxD) fun z hz => hD1 hz)
  · by_cases hxD : x ∈ D
    · by_cases hxK : x ∈ K
      · simp [(hχK x hxK).self_of_nhds, (hgs (hDB hxD)).2 i]
      · simp [(hVs hxK).2 i, (hgs (hDB hxD)).2 i]
    · exact (congrArg (fun a : FormSpace => (a i).re) (hD1 hxD)).trans
        ((hVs fun h => hxD (hKD h)).2 i)
  · have h1 : χ x • F.gaugeTransform V A' x =
        χ x • F.gaugeTransform g (F.gaugeTransform v A) x := by
      by_cases hxK : x ∈ K
      · simp [(hχK x hxK).self_of_nhds]
      · rw [key ⟨hx, hxK⟩]
    dsimp only
    rw [h1]
    refine PiLp.ext fun i => ?_
    simp only [gaugeTransform_apply, PiLp.add_apply, PiLp.smul_apply, Pi.zero_apply,
      PiLp.zero_apply, mul_smul_comm, smul_mul_assoc, zero_mul, mul_zero]
    module

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]

/-- **Connections are cut off in small holes**, in gauges outside of still smaller holes. -/
theorem exists_hole (P : Perturbation F) {κ : Type*} {l : Filter κ} {A : κ → X → FormSpace}
    (hA : ∀ n, F.IsConnection (A n)) {x : X} (hx : ¬IsClopenOnStrata I {x})
    (hann : ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hΛ : ∀ ν > 0, ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l, ∀ z ∈ V \ W, ∀ i,
      ‖F.selfDualCurvature (A n) i z‖ ≤ Λ + ν * √(F.energyDensity (A n) z))
    (hΦ : ∀ᶠ y in 𝓝[≠] x, ∃ V ∈ 𝓝 y, ∀ p ∈ errorExponents, Tendsto (fun n =>
      eLpNorm (selfDualForm (F.selfDualCurvature (A n)) + P.toFun (A n)) p
        (T.volume.restrict V)) l (𝓝 0))
    {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ N' ⊆ N, IsOpen N' ∧ x ∈ N' ∧ ∀ B ∈ 𝓝 x, ∀ η : ℝ≥0∞, 0 < η → ∃ (K D : Set X) (χ : X → ℝ),
      K ∈ 𝓝 x ∧ IsClosed K ∧ K ⊆ D ∧ IsClosed D ∧ D ⊆ B ∧ IsSmoothFunction I χ ∧
        (∀ z ∈ K, χ =ᶠ[𝓝 z] 0) ∧ (∀ z ∉ D, χ z = 1) ∧ ∀ᶠ n in l, ∃ v : X → ℍ[ℝ],
          (∀ z ∈ N' \ K, F.IsSmoothAt v z ∧ ‖v z‖ = 1) ∧
          ∫⁻ z in D, ENNReal.ofReal (F.energyDensity (fun z => χ z • F.gaugeTransform v (A n) z) z)
            ∂T.volume ≤ η ∧
          ∀ q ∈ errorExponents, eLpNorm (selfDualForm (F.selfDualCurvature fun z =>
            χ z • F.gaugeTransform v (A n) z)) q (T.volume.restrict D) ≤ η := by
  obtain ⟨k, p, r, R, θ, s, L, h, hθ, hp0, hpN, K₀, ρ₀, hρ₀, hρR₀, hgauge⟩ :=
    exists_gauge_hole hx hN hA hann hΛ
  have hpx : proj (p 0 : Cover I X) = x := by rw [hp0, proj_lift]
  set J : EuclideanSpace ℝ (Fin 4) → X := fun y => proj (p y : Cover I X) with hJ
  have hJo {S : Set (EuclideanSpace ℝ (Fin 4))} (hS : IsOpen S) (hSR : S ⊆ ball 0 R) :
      IsOpen (J '' S) := by
    rw [hJ, ← image_image proj fun y => (p y : Cover I X)]
    exact isOpenMap_proj _ (h.isOpen_image_val hS hSR)
  have hJc {S : Set (EuclideanSpace ℝ (Fin 4))} (hS : IsCompact S) (hSR : S ⊆ ball 0 R) :
      IsCompact (J '' S) := hS.image_of_continuousOn fun y hy =>
    (continuous_proj.continuousAt.comp (h.contMDiffAt_val (hSR hy)).continuousAt).continuousWithinAt
  refine ⟨J '' ball 0 R, image_subset_iff.2 hpN, hJo isOpen_ball le_rfl,
    ⟨0, mem_ball_self h.pos, hpx⟩, fun B hB η hη => ?_⟩
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 ≤ b ∧ ∀ᶠ y in 𝓝 x, ∀ i j, ‖F.curvature 0 i j y‖ ≤ b := by
    have h1 := (isSmooth_curvatureForm (F := F) MetricBundle.isSmooth_zero).isSmoothAt x
    refine ⟨‖F.curvatureForm 0 x‖ + 1, by positivity, ?_⟩
    filter_upwards [h1.continuousAt_norm.eventually_lt continuousAt_const (lt_add_one _)]
      with y hy i j
    exact ((PiLp.norm_apply_le (F.curvatureForm 0 y i) j).trans
      (PiLp.norm_apply_le (F.curvatureForm 0 y) i)).trans hy.le
  obtain ⟨C, hC, hcut⟩ := h.exists_cutoff hθ
  obtain ⟨γ, hγ, hγη⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1
    (lt_min (ENNReal.div_pos hη.ne' (by simp)) one_pos : 0 < min (η / 64) 1)
  rw [ENNReal.coe_pos] at hγ
  rw [lt_min_iff] at hγη
  have hγ64 : (γ : ℝ≥0∞) * 64 ≤ η := ENNReal.mul_le_of_le_div hγη.1.le
  -- the radius
  obtain ⟨V₀, hV₀, hV₀n⟩ := hann γ hγ
  rw [eventually_nhdsWithin_iff] at hΦ
  have hW : ∀ᶠ y in 𝓝 x, (y ∈ B ∧ y ∈ V₀) ∧ (∀ i j, ‖F.curvature 0 i j y‖ ≤ b) ∧
      (y ∈ ({x}ᶜ : Set X) → ∃ V ∈ 𝓝 y, ∀ p ∈ errorExponents,
        Tendsto (fun n => eLpNorm (selfDualForm (F.selfDualCurvature (A n)) + P.toFun (A n)) p
          (T.volume.restrict V)) l (𝓝 0)) :=
    (Filter.Eventually.and hB hV₀).and (hb.and hΦ)
  obtain ⟨ρ, ⟨hρ, hρρ⟩, hρR, hJW, hvol, hρerr⟩ := h.exists_radius (hpx ▸ hW) (b := b + P.bound)
    (by positivity) hC.le (abs_nonneg K₀) hρ₀ (NNReal.coe_pos.2 hγ)
  obtain ⟨χ, hχ, hχ1, hχ0, hχD, hχd⟩ := hcut ρ hρ hρR
  set K := J '' closedBall 0 (ρ / 2) with hK
  set D := J '' closedBall 0 (7 / 10 * ρ) with hD
  set S := J '' {y | ρ / 2 < ‖y‖ ∧ ‖y‖ < 3 * ρ / 4} with hS
  have hRball {y : EuclideanSpace ℝ (Fin 4)} (hy : ‖y‖ ≤ 3 * ρ / 4) : y ∈ ball 0 ρ :=
    mem_ball_zero_iff.2 (by linarith)
  have hnorm {y y' : EuclideanSpace ℝ (Fin 4)} (hy : y ∈ ball 0 R) (hy' : y' ∈ ball 0 R)
      (hyy : J y = J y') : ‖y‖ = ‖y'‖ := by
    obtain ⟨m, hm, hmy⟩ := h.isUniformized.surjOn (mem_image_of_mem (fun y => (p y : Cover I X)) hy)
      ⟨mem_image_of_mem (fun y => (p y : Cover I X)) hy', hyy.symm⟩
    have h1 : p (L m y) = p y' := Subtype.ext ((h.apply_isometry hm hy).trans hmy)
    have h2 := congrArg r h1
    rw [h.left_inv _ (by simpa using hy), h.left_inv _ hy'] at h2
    rw [← h2, LinearIsometryEquiv.norm_map]
  have hDρ : D ⊆ J '' ball 0 ρ := image_mono fun y hy =>
    hRball ((mem_closedBall_zero_iff.1 hy).trans (by linarith))
  have hSρ : S ⊆ J '' ball 0 ρ := image_mono fun y hy => hRball hy.2.le
  have hKD : K ⊆ D := image_mono (closedBall_subset_closedBall (by linarith))
  have hKc : IsClosed K :=
    (hJc (isCompact_closedBall _ _) (closedBall_subset_ball (by linarith))).isClosed
  have hDc : IsClosed D :=
    (hJc (isCompact_closedBall _ _) (closedBall_subset_ball (by linarith))).isClosed
  have hSo : IsOpen S := hJo ((isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)) fun y hy =>
      ball_subset_ball hρR.le (hRball hy.2.le)
  have hχK (z : X) (hz : z ∈ K) : χ =ᶠ[𝓝 z] 0 := by
    have h1 : J '' ball 0 (3 / 5 * ρ) ∈ 𝓝 z :=
      (hJo isOpen_ball (ball_subset_ball (by linarith))).mem_nhds
        (image_mono (closedBall_subset_ball (by linarith)) hz)
    filter_upwards [h1]
    rintro _ ⟨y, hy, rfl⟩
    exact hχ0 y (mem_ball_zero_iff.1 hy).le
  have hχS (z : X) (hz : z ∈ D \ S) : χ =ᶠ[𝓝 z] 0 := by
    obtain ⟨⟨y, hy, rfl⟩, hyS⟩ := hz
    rw [mem_closedBall_zero_iff] at hy
    refine hχK _ ⟨y, mem_closedBall_zero_iff.2 (not_lt.1 fun h1 => hyS ⟨y, ⟨h1, ?_⟩, rfl⟩), rfl⟩
    linarith
  have hKx : K ∈ 𝓝 x := Filter.mem_of_superset
    ((hJo isOpen_ball (ball_subset_ball (by linarith))).mem_nhds
      ⟨0, mem_ball_self (half_pos hρ), hpx⟩) (image_mono ball_subset_closedBall)
  -- the equation on the shell
  have hΦn (q : ℝ≥0∞) (hq : q ∈ errorExponents) : ∀ᶠ n in l, eLpNorm
      (selfDualForm (F.selfDualCurvature (A n)) + P.toFun (A n)) q (T.volume.restrict S) ≤ γ := by
    have h1 : IsCompact (J '' (closedBall 0 (3 * ρ / 4) \ ball 0 (ρ / 2))) :=
      hJc ((isCompact_closedBall _ _).diff isOpen_ball)
        (sdiff_subset.trans (closedBall_subset_ball (by linarith)))
    have h2 := tendsto_eLpNorm_restrict (μ := T.volume) (one_le_and_ne_top hq).1
      (one_le_and_ne_top hq).2 (l := l)
      (f := fun n => selfDualForm (F.selfDualCurvature (A n)) + P.toFun (A n)) h1 fun z hz => by
        obtain ⟨y, hy, rfl⟩ := hz
        have hyρ := hRball (mem_closedBall_zero_iff.1 hy.1)
        obtain ⟨V, hV, hVq⟩ := (hJW y hyρ).2.2 fun hyx => by
          have h3 := hnorm (ball_subset_ball hρR.le hyρ) (mem_ball_self h.pos)
            (mem_singleton_iff.1 hyx)
          rw [norm_zero] at h3
          exact hy.2 (mem_ball_zero_iff.2 (by linarith))
        exact ⟨V, hV, hVq q hq⟩
    filter_upwards [ENNReal.tendsto_nhds_zero.1 h2 γ (by simpa using hγ)] with n hn
    refine (eLpNorm_mono_measure _ (Measure.restrict_mono (image_mono fun y hy => ?_) le_rfl)).trans
      hn
    exact ⟨mem_closedBall_zero_iff.2 hy.2.le, fun h => hy.1.not_gt (mem_ball_zero_iff.1 h)⟩
  refine ⟨K, D, χ, hKx, hKc, hKD, hDc, fun z hz => ?_, hχ, hχK, hχD, ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hDρ hz
    exact (hJW y hy).1.1
  filter_upwards [hgauge ρ ⟨hρ, hρρ⟩, hV₀n K hKx,
    (eventually_all_finite finite_errorExponents).2 hΦn] with n ⟨v, hv, hvn⟩ hEn hΦn
  refine ⟨v, fun z hz => ?_, ?_⟩
  · obtain ⟨⟨y, hy, rfl⟩, hyK⟩ := hz
    exact hv y hy (not_le.1 fun h => hyK ⟨y, mem_closedBall_zero_iff.2 h, rfl⟩)
  have hvolD := measure_mono (μ := T.volume) hDρ
  have hvolS := measure_mono (μ := T.volume) hSρ
  have hbP : ENNReal.ofReal b + P.bound = ENNReal.ofReal (b + P.bound) := by
    rw [ENNReal.ofReal_add hb0 P.bound.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  obtain ⟨hcut1, hcut2⟩ := eLpNorm_cutoff_le (hA n) hSo hDc.measurableSet (hvolD.trans hvol)
    (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := hz
      exact hv y (ball_subset_ball hρR.le (hRball hy.2.le)) hy.1) hχ hχ1 hχS (by positivity) hχd hb0
    (fun z hz => by
      obtain ⟨y, hy, rfl⟩ := hDρ hz
      exact (hJW y hy).2.1) (δ := γ) (by
      refine le_trans ?_ (hρerr.trans_eq (ENNReal.ofReal_coe_nnreal))
      have hvn' := hvn.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self K₀)
        (by positivity : 0 ≤ ρ ^ (3 / 10 : ℝ))))
      rw [← hbP]
      gcongr
      exact le_self_add)
  refine ⟨hcut2.trans ?_, fun q hq => ?_⟩
  · have h1 : ∫⁻ z in S, ENNReal.ofReal (F.energyDensity (A n) z) ∂T.volume ≤ γ := by
      refine (lintegral_mono_set fun z hz => ?_).trans (hEn.trans_eq ENNReal.ofReal_coe_nnreal)
      obtain ⟨y, hy, rfl⟩ := hz
      have hyρ := hRball hy.2.le
      refine ⟨(hJW y hyρ).1.2, fun ⟨y', hy', hyy⟩ => ?_⟩
      rw [mem_closedBall_zero_iff] at hy'
      have h2 := hnorm (mem_ball_zero_iff.2 (by linarith)) (ball_subset_ball hρR.le hyρ) hyy
      linarith [hy.1]
    have h2 : (γ : ℝ≥0∞) ^ 2 ≤ γ := by
      rw [sq]
      exact mul_le_of_le_one_left zero_le hγη.2.le
    calc _ ≤ 2 * (γ : ℝ≥0∞) + 48 * γ := add_le_add (mul_le_mul' le_rfl h1) (mul_le_mul' le_rfl h2)
      _ = γ * 50 := by ring
      _ ≤ γ * 64 := mul_le_mul' le_rfl (by norm_num)
      _ ≤ η := hγ64
  · have hq1 := one_le_and_ne_top hq
    have hq2 := le_of_mem_errorExponents hq
    have hP : eLpNorm (P.toFun (A n)) q (T.volume.restrict S) ≤ γ := by
      refine (eLpNorm_le_of_ae_enorm_bound (ae_of_all _ fun z => P.enorm_le z (hA n))).trans
        (le_trans ?_ (hρerr.trans_eq ENNReal.ofReal_coe_nnreal))
      rw [Measure.restrict_apply_univ, smul_eq_mul]
      refine le_trans ?_ le_self_add
      rw [← hbP]
      refine mul_le_mul' le_add_self ((ENNReal.rpow_le_rpow hvolS (by positivity)).trans
        (ENNReal.rpow_le_rpow_of_exponent_ge hvol ?_))
      have h1 : q.toReal ≤ 5 / 2 :=
        (ENNReal.toReal_mono (by finiteness) hq2).trans_eq (by simp [ENNReal.toReal_div])
      have h2 : 0 < q.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hq1.1).ne' hq1.2
      rw [le_inv_comm₀ (by norm_num) h2]
      exact h1.trans (by norm_num)
    refine (hcut1 q hq1.1 hq2).trans ?_
    have h2 : selfDualForm (F.selfDualCurvature (A n)) =
        selfDualForm (F.selfDualCurvature (A n)) + P.toFun (A n) - P.toFun (A n) :=
      (add_sub_cancel_right _ _).symm
    have h3 : eLpNorm (selfDualForm (F.selfDualCurvature (A n))) q (T.volume.restrict S) ≤
        γ + γ := by
      rw [h2]
      refine (eLpNorm_sub_le ?_ ?_ hq1.1).trans (add_le_add (hΦn q hq) hP)
      · exact ((isSmooth_selfDualCurvature (hA n).1).stronglyMeasurable.add
          (P.isSmooth (hA n)).stronglyMeasurable).aestronglyMeasurable
      · exact (P.isSmooth (hA n)).stronglyMeasurable.aestronglyMeasurable
    calc _ ≤ (γ : ℝ≥0∞) + γ + 12 * γ := add_le_add h3 le_rfl
      _ = γ * 14 := by ring
      _ ≤ γ * 64 := mul_le_mul' le_rfl (by norm_num)
      _ ≤ η := hγ64

/-- **Filling in the bubble at a point.** -/
theorem exists_isCut_near (P : Perturbation F) {𝓔 : (X → FormSpace) → X → ℝ≥0∞}
    (h𝓔 : F.IsEnergyPart 𝓔) {κ : Type*} {l : Filter κ} {A : κ → X → FormSpace}
    (hA : ∀ n, F.IsConnection (A n)) {x : X} (hx : F.HasOuterExtension x)
    (hann : ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hΛ : ∀ ν > 0, ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ z ∈ V, ∀ i,
      ‖F.selfDualCurvature (A n) i z‖ ≤ Λ + ν * √(F.energyDensity (A n) z))
    (hΦ : ∀ᶠ y in 𝓝[≠] x, ∃ V ∈ 𝓝 y, ∀ p ∈ errorExponents, Tendsto (fun n =>
      eLpNorm (selfDualForm (F.selfDualCurvature (A n)) + P.toFun (A n)) p
        (T.volume.restrict V)) l (𝓝 0))
    {N : Set X} (hN : N ∈ 𝓝 x) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ D ∈ 𝓝 x, D ⊆ N ∧ ∀ᶠ n in l, ∀ (A' : X → FormSpace) (u : X → ℍ[ℝ]), F.IsConnection A' →
      (∀ y ∈ N, (F.IsSmoothAt u y ∧ ‖u y‖ = 1) ∧ A' y = F.gaugeTransform u (A n) y) →
      ∃ A'', F.IsCut 𝓔 (fun A => selfDualForm (F.selfDualCurvature A) + P.toFun A) A' A'' D η := by
  obtain ⟨N', hNN, hN', hxN', hhole⟩ := exists_hole P hA hx.not_isClopenOnStrata hann
    (fun ν hν => (hΛ ν hν).imp fun _ ⟨V, hV, h⟩ => ⟨V, hV, fun _ _ => h.mono fun _ hn z hz =>
      hn z hz.1⟩) hΦ hN
  -- the neighbourhood on which gauges extend
  obtain ⟨B, hB, hBN, hext⟩ := hx.exists_extension _ (hN'.mem_nhds hxN')
  set ε : ℝ≥0∞ := η / 2 / (2 * (P.bound + P.majorant.bound) + 1)
  have hε : 0 < ε := ENNReal.div_pos (ENNReal.div_pos hη.ne' (by simp)).ne' (by finiteness)
  obtain ⟨Y, S', c', hY, hYx, hS', hSB, hYS, hc', hYd, hSε⟩ :=
    T.exists_small_cutoff (interior_mem_nhds.2 hB) hε
  obtain ⟨K, D, χ, hKx, hKc, hKD, hDc, hDY, hχ, hχK, hχD, hn⟩ := hhole _
    (inter_mem (interior_mem_nhds.2 hB) hYx.eventually_nhds) _ (ENNReal.half_pos hη.ne')
  have hDB : D ⊆ interior B := fun z hz => (hDY hz).1
  refine ⟨D, mem_of_superset hKx hKD, fun z hz => hNN (hBN (interior_subset (hDB hz))), ?_⟩
  filter_upwards [hn] with n ⟨v, hv, hE, hΦ⟩ A' u hA' hu
  have hu' (z : X) (hz : z ∈ N') := hu z (hNN hz)
  obtain ⟨V, g, hV, hg, hVg⟩ := hext K (hKD.trans (hDB.trans interior_subset))
    (fun z => (u z)⁻¹ * v z) fun z hz => by
      obtain ⟨⟨h1, h2⟩, -⟩ := hu' z hz.1
      exact ⟨isSmoothAt_mul (isSmoothAt_inv h1 (norm_ne_zero_iff.1 (by simp [h2]))) (hv z hz).1,
        by simp [h2, (hv z hz).2]⟩
  obtain ⟨A'', hA'', hAV, hAg⟩ := exists_isConnection_of_hole (A := A n) (χ := χ) hA' hN'
    isOpen_interior (interior_subset.trans hBN) hDB hDc hKD hKc (fun z hz => (hu' z hz).1)
    (fun z hz => (hu' z hz).2) hv hχ hχK hχD hV (fun z hz => hg z (interior_subset hz))
    fun z hz => hVg z ⟨interior_subset hz.1, hz.2⟩
  -- the curvature in the hole
  have hcurv {z : X} (hz : z ∈ D) := by
    have h1 : F.forms.IsDiffAt (fun z => χ z • F.gaugeTransform v (A n) z) z := by
      by_cases hzK : z ∈ K
      · refine ((MetricBundle.isSmooth_zero (F := F.forms)).isSmoothAt z |>.congr_of_eventuallyEq
          ((hχK z hzK).mono fun y hy => ?_)).isDiffAt
        simp only [hy, Pi.zero_apply, zero_smul]
      · exact (((hA n).isSmoothAt_gaugeTransform (eventually_of_mem ((hN'.sdiff hKc).mem_nhds
          ⟨hBN (interior_subset (hDB hz)), hzK⟩) hv)).1.smul
            (isSmoothFunction_iff.1 hχ z)).isDiffAt
    have h2 := hg z (interior_subset (hDB hz))
    exact norm_eq_of_curvature_eq (F := F) (B := A'') h2.2 fun i j =>
      (curvature_congr (eventually_of_mem (isOpen_interior.mem_nhds (hDB hz)) hAg) i j).trans
        (curvature_gaugeTransform h1 h2.1 (norm_ne_zero_iff.1 (by simp [h2.2])) i j)
  have hcut (z) (hz : z ∉ D) := And.intro (hV z fun h => hz (hKD h)) (hAV z hz)
  refine ⟨A'', hA'', hDc, ⟨V, hcut⟩, ?_, fun q hq U => ?_⟩
  · refine (lintegral_mono fun y => h𝓔.le A'' y).trans ?_
    rw [setLIntegral_congr_fun hDc.measurableSet fun z hz =>
      congrArg ENNReal.ofReal (hcurv hz).2]
    exact hE.trans ENNReal.half_le_self
  · have h1 : eLpNorm (D.indicator (selfDualForm (F.selfDualCurvature A''))) q T.volume ≤
        η / 2 := by
      rw [eLpNorm_indicator_eq_eLpNorm_restrict hDc.measurableSet,
        eLpNorm_congr_norm_ae
          (ae_restrict_of_forall_mem hDc.measurableSet fun z hz => (hcurv hz).1)]
      exact hΦ q hq
    refine (eLpNorm_perturbed_le P hA' hA'' hDc hcut hY (fun z hz => (hDY hz).2) hYd hYS hc' hS'
      (one_le_and_ne_top hq).1 h1 (hSε q hq) U).trans (add_le_add le_rfl ?_)
    have h2 : 2 * (P.bound + P.majorant.bound) * ε ≤ η / 2 :=
      (mul_le_mul_left le_self_add ε).trans ENNReal.mul_div_le
    exact (add_le_add le_rfl h2).trans_eq (ENNReal.add_halves η)

/-- **Filling in all bubbles.** -/
theorem exists_isCut_of_finite (P : Perturbation F) {𝓔 : (X → FormSpace) → X → ℝ≥0∞}
    (h𝓔 : F.IsEnergyPart 𝓔) {κ : Type*} {l : Filter κ} {A : κ → X → FormSpace}
    (hA : ∀ n, F.IsConnection (A n)) {S : Set X} (hS : S.Finite)
    (hx : ∀ x ∈ S, F.HasOuterExtension x)
    (hann : ∀ x ∈ S, ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hΛ : ∀ x ∈ S, ∀ ν > 0, ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ z ∈ V, ∀ i,
      ‖F.selfDualCurvature (A n) i z‖ ≤ Λ + ν * √(F.energyDensity (A n) z))
    (hΦ : ∀ᶠ x in 𝓝ˢ S, x ∉ S → ∃ V ∈ 𝓝 x, ∀ p ∈ errorExponents, Tendsto (fun n =>
      eLpNorm (selfDualForm (F.selfDualCurvature (A n)) + P.toFun (A n)) p
        (T.volume.restrict V)) l (𝓝 0))
    {η : ℝ≥0∞} (hη : 0 < η) {W : Set X} (hW : W ∈ 𝓝ˢ S) :
    ∃ Z, S ⊆ interior Z ∧ Z ⊆ W ∧ ∀ᶠ n in l, ∃ A',
      F.IsCut 𝓔 (fun A => selfDualForm (F.selfDualCurvature A) + P.toFun A) (A n) A' Z η := by
  obtain ⟨V, hV, hVd⟩ := hS.t2_separation
  set N : X → Set X := fun x => V x ∩ W with hNdef
  have hN (x) (hxS : x ∈ S) : N x ∈ 𝓝 x :=
    inter_mem ((hV x).2.mem_nhds (hV x).1) (mem_nhdsSet_iff_forall.1 hW x hxS)
  suffices h : ∀ η : ℝ≥0∞, 0 < η → ∃ Z, S ⊆ interior Z ∧ Z ⊆ ⋃ x ∈ S, N x ∧ ∀ᶠ n in l, ∃ A',
      F.IsCut 𝓔 (fun A => selfDualForm (F.selfDualCurvature A) + P.toFun A) (A n) A' Z η by
    obtain ⟨Z, h1, h2, h3⟩ := h η hη
    exact ⟨Z, h1, h2.trans (iUnion₂_subset fun x _ y hy => hy.2), h3⟩
  refine Set.Finite.induction_on_subset (motive := fun t _ => ∀ η : ℝ≥0∞, 0 < η → ∃ Z,
    t ⊆ interior Z ∧ Z ⊆ ⋃ x ∈ t, N x ∧ ∀ᶠ n in l, ∃ A', F.IsCut 𝓔
      (fun A => selfDualForm (F.selfDualCurvature A) + P.toFun A) (A n) A' Z η) S hS
    (fun η _ => ⟨∅, empty_subset _, empty_subset _, .of_forall fun n =>
      ⟨A n, (IsCut.refl (hA n)).mono zero_le⟩⟩) fun {x t} hxS htS hxt ih η hη => ?_
  obtain ⟨Z, htZ, hZN, hZ⟩ := ih (η / 2) (ENNReal.half_pos hη.ne')
  have hΦx : ∀ᶠ y in 𝓝[≠] x, ∃ V ∈ 𝓝 y, ∀ p ∈ errorExponents, Tendsto (fun n =>
      eLpNorm (selfDualForm (F.selfDualCurvature (A n)) + P.toFun (A n)) p
        (T.volume.restrict V)) l (𝓝 0) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [(hS.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
      (by simp : x ∈ (S \ {x})ᶜ), hΦ.filter_mono (nhds_le_nhdsSet hxS)] with y hy hΦ hyx
    exact hΦ fun hyS => hy ⟨hyS, hyx⟩
  obtain ⟨D, hD, hDN, hcut⟩ := exists_isCut_near P h𝓔 hA (hx x hxS) (hann x hxS) (hΛ x hxS) hΦx
    (hN x hxS) (ENNReal.half_pos hη.ne')
  refine ⟨Z ∪ D, ?_, ?_, ?_⟩
  · refine insert_subset (interior_mono subset_union_right (mem_interior_iff_mem_nhds.2 hD))
      (htZ.trans (interior_mono subset_union_left))
  · rw [biUnion_insert, union_comm]
    exact union_subset_union hDN hZN
  filter_upwards [hZ, hcut] with n ⟨A', hA'⟩ hn
  obtain ⟨u, hu⟩ := hA'.exists_gauge
  obtain ⟨A'', hA''⟩ := hn A' u hA'.isConnection fun y hy => hu y fun hyZ => by
    obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hZN hyZ)
    exact (hVd hxS (htS hz) fun h => hxt (h ▸ hz)).le_bot ⟨hy.1, hyz.1⟩
  exact ⟨A'', (hA'.trans h𝓔 hA'').mono (ENNReal.add_halves η).le⟩

end QuaternionBundle

end FurtherProofs.Orbifold
