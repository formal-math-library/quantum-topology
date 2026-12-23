/-
Solutions with little energy on a cylinder with a short gap and a hole are constant.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.TemporalPath
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.Proofs.CylinderQuiet
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.GapEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.NearCritical

/-!
# Rigidity on a cylinder with a short gap

On the product of the line with a closed three-manifold let the perturbation be a term of the
connections on the slices, which is switched off in a short interval of times.  A solution which
runs from one critical point to another one either raises the perturbed Chern-Simons function, or it
is constant up to gauge transformations.  This also holds if the cylinder has a hole, which belongs
to a four-manifold with a charge that is not negative.

## Main results

* `FurtherProofs.PropertyP.IsRegularSystem.exists_forall_of_hole`
* `FurtherProofs.PropertyP.IsRegularSystem.exists_forall_of_gap`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter FarTopology.InstantonClosed
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily l2Inner chernSimons)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {P : PerturbationFamily f} {π : P.Element} {G κ : Type*} [Group G] [MulAction G N]
  {q : G → ℍ[ℝ]} {x : κ → Form N} {S : SliceTerm f.isFrame q}

omit [T2Space N] [ConnectedSpace N] in
/-- The term is bounded by the distance from a connection at which it vanishes. -/
theorem SliceTerm.l2Inner_toFun_le (ht : IsTwist f.toFun q) {A y : Form N}
    (hA : IsConnection (𝓡 3) q A) (hy : IsConnection (𝓡 3) q y) (hy0 : S.toFun y = 0) :
    l2Inner f (S.toFun A) (S.toFun A) ≤
      3 * S.majorant.bound ^ 2 * l2Inner f (A - y) (A - y) := by
  have hQ : ∀ b : Form N, IsConnection (𝓡 3) q b →
      ∫⁻ z, ∑ i, ‖b i z‖ₑ ^ 2 ∂frameVolume f.toFun =
        ENNReal.ofReal (l2Inner f b b) := fun b hb => by
    have h1 : Continuous fun z => ∑ i, ‖b i z‖ ^ 2 :=
      continuous_finsetSum _ fun i _ => (hb i).1.continuous.norm.pow 2
    simp only [l2Inner, real_inner_self_eq_norm_sq]
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_of_continuous f.isFrame h1)
      (.of_forall fun z => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
    exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hAy : IsConnection (𝓡 3) q (A - y) := fun i => ⟨(hA i).1.sub (hy i).1,
    fun z => by simp [(hA i).2.1 z, (hy i).2.1 z], (hA i).2.2.sub (hy i).2.2⟩
  have h1 : ∀ z, formSize (A - y) z ^ 2 ≤ 3 * ∑ i, ‖(A - y) i z‖ₑ ^ 2 := fun z => by
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖(A - y) i z‖₊)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    show (∑ i, (‖(A - y) i z‖₊ : ℝ≥0∞)) ^ 2 ≤ 3 * ∑ i, (‖(A - y) i z‖₊ : ℝ≥0∞) ^ 2
    exact_mod_cast h2
  have h2 : ∫⁻ z, ∑ i, ‖S.toFun A i z‖ₑ ^ 2 ∂frameVolume f.toFun ≤
      S.majorant.bound ^ 2 * (3 * ∫⁻ z, ∑ i, ‖(A - y) i z‖ₑ ^ 2 ∂frameVolume f.toFun) := by
    refine (S.lintegral_toFun_sq_le_formSize ht hA hy hy0).trans (mul_le_mul_right ?_ _)
    rw [← lintegral_const_mul' _ _ (by simp)]
    exact lintegral_mono h1
  rw [hQ _ (S.isConnection hA), hQ _ hAy] at h2
  have h3 := ENNReal.toReal_mono (by finiteness) h2
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (l2Inner_self_nonneg _)] at h3
  linarith

omit [T2Space N] [CompactSpace N] [ConnectedSpace N] in
/-- The norm of the term does not change under gauge transformations. -/
theorem SliceTerm.l2Inner_toFun_gaugeTransform (ht : IsTwist f.toFun q) {A : Form N}
    (hA : IsConnection (𝓡 3) q A) {u : N → ℍ[ℝ]} (hu : u ∈ gaugeGroup (𝓡 3) q) :
    l2Inner f (S.toFun (gaugeTransform f.toFun u A)) (S.toFun (gaugeTransform f.toFun u A)) =
      l2Inner f (S.toFun A) (S.toFun A) := by
  simp only [l2Inner, real_inner_self_eq_norm_sq]
  refine integral_congr_ae (.of_forall fun y => Finset.sum_congr rfl fun i _ => ?_)
  rw [S.toFun_gaugeTransform ht hA hu, norm_mul, norm_mul, norm_inv, hu.2.1 y, inv_one, one_mul,
    mul_one]

/-- **The term in the gap** is bounded by the energy off the hole if this is small. -/
theorem IsRegularSystem.exists_l2Inner_toFun_le [Finite G] [Finite κ]
    (h : IsRegularSystem P π q x) (hS : ∀ A, IsConnection (𝓡 3) q A → P.gradient π A = S.toFun A)
    (hx0 : ∀ k, S.toFun (x k) = 0) (ht : IsTwist f.toFun q) :
    ∃ ε > 0, ∃ D : ℝ, 0 ≤ D ∧ ∀ O B, S.IsHole O → IsConnectionOver (𝓡 3) q univ B →
      (∀ t ≥ 1, ∀ i y, curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y) +
        curvature (isLocalFrameOn_cylinderFrame f.isFrame) B (i + 1).succ (i + 2).succ (t, y) +
          S.toFun (timeSlice B t) i y = 0) → ∀ E ≤ ε,
      ∫ t in (-3)..3, ∫ y, Oᶜ.indicator (fun p => ∑ i : Fin 3, ‖curvature
        (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ p‖ ^ 2) (t, y) ∂frameVolume f.toFun ≤
          E → ∀ t, |t| ≤ 1 →
            l2Inner f (S.toFun (timeSlice B t)) (S.toFun (timeSlice B t)) ≤ D * E := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  obtain ⟨ε, hε, D, hD, H⟩ := h.exists_l2Inner_sub_le ht
  refine ⟨ε, hε, 3 * S.majorant.bound ^ 2 * (2 * D + 6), by positivity,
    fun O B hO hB h0 E hE hF t ht1 => ?_⟩
  obtain ⟨η, hη, hηg, hη01, hη0, hηS⟩ := hO.exists_cutoff
  have hBt : ∀ t, IsConnection (𝓡 3) q (timeSlice B t) :=
    (hB.isConnectionPath contDiff_id fun _ => mem_univ _).isConnection
  obtain ⟨u, -, hu, -, C, hCu, hCs, hCc, hCv, hCf⟩ := exists_temporalPath (P := P)
    (π := fun _ => π) ht (fun i p => hB.contMDiffAt i p (mem_univ _))
    (fun i p => hB.re_eq_zero i p (mem_univ _)) (fun i g t y => hB.smul i g t y (mem_univ _))
    (J := Ici 1) fun t ht i y => by
      rw [hS _ (hBt t)]
      exact h0 t ht i y
  have hv : ∀ t i y, ‖formVelocity C (-t) i y‖ =
      ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y)‖ := fun t i y => by
    rw [hCv, neg_neg, norm_neg, norm_mul, norm_mul, norm_inv, (hu t).2.1, inv_one, one_mul, mul_one]
  -- the path in the part where the term does not vanish
  have hCη : IsSmoothPath fun s i y => η y • C s i y := fun i =>
    (hη.comp contMDiff_snd).smul (hCs i)
  have hvη : ∀ s i y,
      formVelocity (fun s i y => η y • C s i y) s i y = η y • formVelocity C s i y :=
    fun s i y => ((hasDerivAt_formVelocity hCs s i y).const_smul (η y)).deriv
  set e : ℝ × N → ℝ := fun p => ∑ i : Fin 3, ‖curvature
    (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ p‖ ^ 2 with he
  have he0 : ∀ p, 0 ≤ e p := fun p => Finset.sum_nonneg fun _ _ => by positivity
  have hec : ∀ p, ContinuousAt e p := fun p => tendsto_finsetSum _ fun i _ => Tendsto.pow
    (hB.continuousAt_curvature f.isFrame isOpen_univ (mem_univ _) 0 i.succ).norm 2
  have hen : ∀ s, Integrable (fun y => Oᶜ.indicator e (s, y)) (frameVolume f.toFun) := fun s =>
    (integrable_of_continuous f.isFrame (continuous_iff_continuousAt.2 fun y =>
      (hec (s, y)).comp (by fun_prop))).indicator
        (hO.measurableSet.compl.preimage measurable_prodMk_left)
  set F : ℝ → ℝ := fun t => ∫ y, Oᶜ.indicator e (t, y) ∂frameVolume f.toFun
  have hF0 : ∀ s, 0 ≤ F s := fun s => integral_nonneg fun y => indicator_nonneg (fun p _ => he0 p) _
  have hFi : IntegrableOn F (Ioc (-3) 3) :=
    ((integrable_restrict_prod f.isFrame fun p _ => hec p).indicator
      hO.measurableSet.compl).integral_prod_left
  have hint : ∀ v : ℝ → ℝ, Continuous v → ∀ a b, -3 ≤ a → a ≤ b → b ≤ 3 →
      (∀ s ∈ Icc a b, v (-s) ≤ F s) → ∫ s in Icc (-b) (-a), v s ≤ E :=
    fun v hv a b ha hab hb h => by
    have h1 : IntervalIntegrable F volume (-3) 3 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2 hFi
    have h2 : uIcc a b ⊆ uIcc (-3) 3 := by
      rw [uIcc_of_le hab, uIcc_of_le (by norm_num)]
      exact Icc_subset_Icc ha hb
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      ← intervalIntegral.integral_comp_neg]
    refine (intervalIntegral.integral_mono_on hab ((hv.comp continuous_neg).intervalIntegrable _ _)
      (h1.mono_set h2) h).trans (le_trans ?_ hF)
    exact intervalIntegral.integral_mono_interval ha hab hb (.of_forall hF0) h1
  obtain ⟨j, w, hw, h1⟩ := H C ⟨hCc, hCs⟩ (-2) E hE (fun s hs => hCf s (by
    show (1 : ℝ) ≤ -s
    linarith [hs.2])) (by
      convert hint _ (continuous_energy f hCs) 1 3 (by norm_num) (by norm_num) le_rfl
        (fun s hs => le_of_eq ?_) using 3
      · norm_num
      · refine integral_congr_ae (.of_forall fun y => ?_)
        beta_reduce
        rw [indicator_of_mem (show (s, y) ∈ Oᶜ from fun h =>
          (one_half_lt_one.trans_le (hs.1.trans (le_abs_self s))).not_ge (hO.abs_le _ h))]
        exact Finset.sum_congr rfl fun i _ => by rw [real_inner_self_eq_norm_sq, hv])
  have ht2 := abs_le.1 ht1
  have hE0 : 0 ≤ E := (hint 0 continuous_const 0 0 (by norm_num) le_rfl (by norm_num)
    fun s _ => hF0 s).trans' (by simp)
  have h2 := (integral_norm_sub_sq_le (e := f) hCη (show -2 ≤ -t by linarith)).trans
    (mul_le_mul_of_nonneg_left (hint _ (continuous_energy f hCη) t 2 (by linarith) (by linarith)
      (by norm_num) fun s _ => integral_mono_of_nonneg (.of_forall fun y =>
        Finset.sum_nonneg fun i _ => real_inner_self_nonneg) (hen s) (.of_forall fun y => ?_))
          (by linarith))
  · have hA := (hCc (-t)).gaugeTransform ht f.isFrame hw
    set A := gaugeTransform f.toFun w (C (-t)) with hAdef
    have hb : IsConnection (𝓡 3) q (x j + fun i y => η y • (A i y - x j i y)) := fun i =>
      ⟨(h.isConnection j i).1.add (hη.smul ((hA i).1.sub (h.isConnection j i).1)), fun y => by
        simp [(hA i).2.1 y, (h.isConnection j i).2.1 y], (h.isConnection j i).2.2.add fun g y => by
          simp only [hηg, (hA i).2.2 g y, (h.isConnection j i).2.2 g y]
          rw [← sub_mul, ← mul_sub, mul_smul_comm, smul_mul_assoc]⟩
    have h3 : l2Inner f (fun i y => η y • (A i y - x j i y)) (fun i y => η y • (A i y - x j i y)) ≤
        2 * ((-t - -2) * E) + 2 * (D * E) := by
      have h4 : ∀ i y, ‖η y • (A i y - x j i y)‖ ^ 2 ≤
          2 * ‖η y • C (-t) i y - η y • C (-2) i y‖ ^ 2 +
            2 * ‖(gaugeTransform f.toFun w (C (-2)) - x j) i y‖ ^ 2 := fun i y => by
        have h5 : η y • (A i y - x j i y) =
            (w y)⁻¹ * (η y • C (-t) i y - η y • C (-2) i y) * w y +
              η y • (gaugeTransform f.toFun w (C (-2)) - x j) i y := by
          simp only [Pi.sub_apply, hAdef, gaugeTransform, ← smul_sub, mul_smul_comm, smul_mul_assoc,
            ← smul_add]
          congr 1
          noncomm_ring
        have h6 := norm_add_le ((w y)⁻¹ * (η y • C (-t) i y - η y • C (-2) i y) * w y)
          (η y • (gaugeTransform f.toFun w (C (-2)) - x j) i y)
        have h7 : ‖η y • (gaugeTransform f.toFun w (C (-2)) - x j) i y‖ ≤
            ‖(gaugeTransform f.toFun w (C (-2)) - x j) i y‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hη01 y).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hη01 y).2
        rw [← h5, norm_mul, norm_mul, norm_inv, hw.2.1 y, inv_one, one_mul, mul_one] at h6
        refine (pow_le_pow_left₀ (norm_nonneg _) (h6.trans (add_le_add_right h7 _)) 2).trans ?_
        nlinarith [sq_nonneg (‖η y • C (-t) i y - η y • C (-2) i y‖ -
          ‖(gaugeTransform f.toFun w (C (-2)) - x j) i y‖)]
      have h5 : Integrable (fun y => ∑ i, ‖η y • C (-t) i y - η y • C (-2) i y‖ ^ 2)
          (frameVolume f.toFun) :=
        integrable_of_continuous f.isFrame (continuous_finsetSum _ fun i _ =>
          ((hη.continuous.smul (hCc (-t) i).1.continuous).sub
            (hη.continuous.smul (hCc (-2) i).1.continuous)).norm.pow 2)
      have h6 : Integrable (fun y => ∑ i, ‖(gaugeTransform f.toFun w (C (-2)) - x j) i y‖ ^ 2)
          (frameVolume f.toFun) :=
        integrable_of_continuous f.isFrame (continuous_finsetSum _ fun i _ =>
          (((hCc (-2)).gaugeTransform ht f.isFrame hw i).1.continuous.sub
            (h.isConnection j i).1.continuous).norm.pow 2)
      have h7 : Integrable (fun y => ∑ i, ‖η y • (A i y - x j i y)‖ ^ 2) (frameVolume f.toFun) :=
        integrable_of_continuous f.isFrame (continuous_finsetSum _ fun i _ => (hη.continuous.smul
          ((hA i).1.continuous.sub (h.isConnection j i).1.continuous)).norm.pow 2)
      simp only [l2Inner, real_inner_self_eq_norm_sq] at h1 ⊢
      refine (integral_mono h7 ((h5.const_mul 2).fun_add (h6.const_mul 2)) fun y => ?_).trans ?_
      · beta_reduce
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun i _ => h4 i y
      · rw [integral_add (h5.const_mul 2) (h6.const_mul 2), integral_const_mul, integral_const_mul]
        linarith
    have h4 := hCu (-t)
    rw [neg_neg] at h4
    have h5 : S.toFun A = S.toFun (x j + fun i y => η y • (A i y - x j i y)) :=
      hηS _ _ fun i y hy => by simp [hy]
    rw [← S.l2Inner_toFun_gaugeTransform ht (hBt t) (hu t), ← h4,
      ← S.l2Inner_toFun_gaugeTransform ht (hCc (-t)) hw, ← hAdef, h5]
    refine (S.l2Inner_toFun_le ht hb (h.isConnection j) (hx0 j)).trans ?_
    rw [add_sub_cancel_left, mul_assoc _ (2 * D + 6)]
    refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
    nlinarith
  · beta_reduce
    by_cases hy : (s, y) ∈ O
    · rw [indicator_of_notMem (not_not.2 hy)]
      refine (Finset.sum_eq_zero fun i _ => ?_).le
      rw [hvη, hη0 _ hy, zero_smul, inner_zero_left]
    · rw [indicator_of_mem (show (s, y) ∈ Oᶜ from hy)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [real_inner_self_eq_norm_sq, hvη, norm_smul, hv, Real.norm_of_nonneg (hη01 y).1]
      exact pow_le_pow_left₀ (mul_nonneg (hη01 y).1 (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (hη01 y).2) 2

omit [T2Space N] [ConnectedSpace N] in
/-- The term is bounded in the square mean. -/
theorem SliceTerm.l2Inner_toFun_le_bound {A : Form N} (hA : IsConnection (𝓡 3) q A) :
    l2Inner f (S.toFun A) (S.toFun A) ≤
      3 * S.bound * S.bound * (frameVolume f.toFun).real univ := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  have : IsFiniteMeasure (frameVolume f.toFun) := CompactSpace.isFiniteMeasure
  have h1 : ∀ i y, ‖S.toFun A i y‖ ≤ S.bound := fun i y => by
    have h1 := (Finset.single_le_sum (f := fun i => ‖S.toFun A i y‖ₑ) (fun _ _ => zero_le)
      (Finset.mem_univ i)).trans (S.formSize_le y hA)
    exact_mod_cast h1
  exact (le_abs_self _).trans (abs_l2Inner_le S.bound.coe_nonneg h1 h1)

/-- **Solutions on a cylinder with a short gap and a hole** which run from `x k` to `x l`.  Let `r`
be the charge which belongs to the hole, up to a factor.  Then the whole charge is larger than the
difference of the values of the function of the term, or the solution is flat. -/
theorem IsRegularSystem.exists_forall_of_hole [Finite G] [Finite κ] (h : IsRegularSystem P π q x)
    (hS : ∀ A, IsConnection (𝓡 3) q A → P.gradient π A = S.toFun A) (hx : S.IsQuietSystem x)
    (ht : IsTwist f.toFun q) {β : ℝ} (hβ : ∀ A, IsConnection (𝓡 3) q A → |S.function A| ≤ β)
    (α : κ → κ → ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∃ a > 0, ∀ ρ O B k l r (n : ℤ), IsGap a ρ → S.IsHole O → IsConnectionOver (𝓡 3) q univ B →
      (∀ p ∉ O, ∀ i, curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ p +
        curvature (isLocalFrameOn_cylinderFrame f.isFrame) B (i + 1).succ (i + 2).succ p +
          ρ p.1 • S.toFun (timeSlice B p.1) i p.2 = 0) →
      (∀ ε > 0, ∀ᶠ t in atTop, IsNearSlice q f.isFrame B (x k) (-t) ε) →
      (∀ ε > 0, ∀ᶠ t in atTop, IsNearSlice q f.isFrame B (x l) t ε) → 0 ≤ r →
      Tendsto (fun b => ∫ t in -b..b, ∫ y, Oᶜ.indicator (chargeDensity
        (isLocalFrameOn_cylinderFrame f.isFrame) B) (t, y) ∂frameVolume f.toFun) atTop
          (𝓝 (2 * Real.pi ^ 2 * (α k l + σ * n) - r)) →
      S.function (x l) - S.function (x k) < 2 * Real.pi ^ 2 * (α k l + σ * n) ∨
        S.function (x l) - S.function (x k) = 2 * Real.pi ^ 2 * (α k l + σ * n) ∧ r = 0 ∧
          (∀ t, S.toFun (timeSlice B t) = 0) ∧
            ∀ p ∉ closure O, energyDensity (isLocalFrameOn_cylinderFrame f.isFrame) B p = 0 := by
  have := isLocallyFiniteMeasure_frameVolume f.isFrame
  obtain ⟨ε, hε, D, hD, H⟩ := h.exists_l2Inner_toFun_le hS hx.toFun_eq_zero ht
  set r₀ := 3 * S.bound * S.bound * (frameVolume f.toFun).real univ
  have hr₀ : 0 ≤ r₀ := by positivity
  obtain ⟨a, ha, ha1, har, haD, hdisc⟩ : ∃ a > 0, a ≤ 1 ∧ 2 * r₀ * a ≤ ε ∧ 2 * D * a ≤ 1 / 2 ∧
      ∀ k l (n : ℤ), -(r₀ * a) ≤ 2 * Real.pi ^ 2 * α k l - (S.function (x l) - S.function (x k)) +
        2 * Real.pi ^ 2 * σ * n → 0 ≤ 2 * Real.pi ^ 2 * α k l -
          (S.function (x l) - S.function (x k)) + 2 * Real.pi ^ 2 * σ * n := by
    have h1 (r : ℝ) : Tendsto (fun a => r * a) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_const_mul r).tendsto' 0 0 (mul_zero r)).mono_left nhdsWithin_le_nhds
    have h2 := (h1 r₀).eventually (eventually_all.2 fun k => eventually_all.2 fun l =>
      eventually_forall_int_nonneg (2 * Real.pi ^ 2 * α k l -
        (S.function (x l) - S.function (x k))) (τ := 2 * Real.pi ^ 2 * σ) (by positivity))
    refine Eventually.exists (f := 𝓝[>] (0 : ℝ)) ?_
    filter_upwards [Ioc_mem_nhdsGT one_pos, (h1 (2 * r₀)).eventually_le_const hε,
      (h1 (2 * D)).eventually_le_const one_half_pos, h2] with a h3 h4 h5 h6
      using ⟨h3.1, h3.2, h4, h5, h6⟩
  refine ⟨a, ha, fun ρ O B k l r n hρ hO hB h0 hk hl hr hc => or_iff_not_imp_left.2 fun hn => ?_⟩
  have hBt : ∀ t, IsConnection (𝓡 3) q (timeSlice B t) :=
    (hB.isConnectionPath contDiff_id fun _ => mem_univ _).isConnection
  have hfun := hx.tendsto_function_sub ht hβ hB hk hl
  set v := 2 * Real.pi ^ 2 * (α k l + σ * n) - (S.function (x l) - S.function (x k)) with hvdef
  -- the energy off the hole
  set e : ℝ × N → ℝ := fun p => ∑ i : Fin 3, ‖curvature
    (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ p‖ ^ 2 with he
  have he0 : ∀ p, 0 ≤ e p := fun p => Finset.sum_nonneg fun _ _ => by positivity
  have hec : ∀ p, ContinuousAt e p := fun p => tendsto_finsetSum _ fun i _ => Tendsto.pow
    (hB.continuousAt_curvature f.isFrame isOpen_univ (mem_univ _) 0 i.succ).norm 2
  have hei : ∀ b, Integrable (Oᶜ.indicator e)
      ((volume.restrict (Ioc (-b) b)).prod (frameVolume f.toFun)) := fun b =>
    (integrable_restrict_prod f.isFrame fun p _ => hec p).indicator hO.measurableSet.compl
  set F : ℝ → ℝ := fun b => ∫ t in -b..b, ∫ y, Oᶜ.indicator e (t, y) ∂frameVolume f.toFun with hF
  have hG0 : ∀ t, 0 ≤ ∫ y, Oᶜ.indicator e (t, y) ∂frameVolume f.toFun := fun t =>
    integral_nonneg fun y => indicator_nonneg (fun p _ => he0 p) _
  have hmono : ∀ b ≥ 0, ∀ b' ≥ b, F b ≤ F b' := fun b hb b' hb' =>
    intervalIntegral.integral_mono_interval (neg_le_neg hb') (by linarith) hb' (.of_forall hG0)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).2 (hei b').integral_prod_left)
  have hF0 : ∀ b ≥ 0, 0 ≤ F b := fun b hb =>
    intervalIntegral.integral_nonneg_of_forall (by linarith) hG0
  have hstep : ∀ r', (∀ t, |t| ≤ 1 →
      l2Inner f (S.toFun (timeSlice B t)) (S.toFun (timeSlice B t)) ≤ r') → ∀ b ≥ 0,
        F b + 2 * r ≤ 2 * v + 2 * a * r' := fun r' hr' b hb => by
    have h1 := ((hc.sub hfun).const_mul 2).add_const (2 * a * r')
    have h2 : F b ≤ 2 * (2 * Real.pi ^ 2 * (α k l + σ * n) - r -
        (S.function (x l) - S.function (x k))) + 2 * a * r' := by
      refine ge_of_tendsto h1 ?_
      filter_upwards [eventually_ge_atTop (max a b)] with b' hb'
      exact (hmono b hb b' ((le_max_right _ _).trans hb')).trans
        (hB.integral_mixed_le_of_hole S hρ hO h0 (fun t ht => by
          simpa only [l2Inner, real_inner_self_eq_norm_sq] using hr' t (ht.le.trans ha1)) ha.le
            ((le_max_left _ _).trans hb'))
    linarith
  have hv : v = 0 := by
    have h1 := hstep r₀ (fun t _ => S.l2Inner_toFun_le_bound (hBt t)) 0 le_rfl
    have h2 : F 0 = 0 := by simp [hF]
    have h3 : v = 2 * Real.pi ^ 2 * α k l - (S.function (x l) - S.function (x k)) +
        2 * Real.pi ^ 2 * σ * n := by
      rw [hvdef]
      ring
    refine le_antisymm (not_lt.1 fun h4 => hn (sub_pos.1 h4)) (h3 ▸ hdisc k l n ?_)
    rw [← h3]
    linarith
  have hF' : ∀ m : ℕ, ∀ b ≥ 0, F b + 2 * r ≤ ε * (1 / 2) ^ m := fun m => by
    induction m with
    | zero =>
      intro b hb
      refine (hstep r₀ (fun t _ => S.l2Inner_toFun_le_bound (hBt t)) b hb).trans ?_
      rw [hv]
      linarith
    | succ m ih =>
      intro b hb
      have h1 : (1 / 2 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h2 : 0 < (1 / 2 : ℝ) ^ m := by positivity
      refine (hstep _ (H O B hO hB (fun t ht i y => ?_) (ε * (1 / 2) ^ m) (by nlinarith)
        (by linarith [ih 3 (by norm_num)])) b hb).trans ?_
      · have h3 := h0 (t, y) (fun h => (one_half_lt_one.trans_le (ht.trans (le_abs_self t))).not_ge
          (hO.abs_le _ h)) i
        rwa [hρ.eq_one (ha1.trans (le_trans ht (le_abs_self t))), one_smul] at h3
      · rw [hv, pow_succ]
        have h3 := mul_le_mul_of_nonneg_right haD (mul_pos hε h2).le
        linarith
  have hF1 : ∀ b ≥ 0, F b + 2 * r ≤ 0 := fun b hb => by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul ε
    rw [mul_zero] at h1
    exact ge_of_tendsto' h1 fun m => hF' m b hb
  have hr0 : r = 0 := by linarith [hF1 0 le_rfl, hF0 0 le_rfl]
  have hFb : ∀ b ≥ 0, F b = 0 := fun b hb => by linarith [hF1 b hb, hF0 b hb]
  -- the solution is constant off the hole
  have hout : ∀ p ∉ closure O, e p = 0 := fun p hp => by
    set b := |p.1| + 1
    have hb : -b ≤ b := by
      have := abs_nonneg p.1
      linarith
    have h1 : ∫ p, Oᶜ.indicator e p ∂(volume.restrict (Ioc (-b) b)).prod (frameVolume f.toFun) =
        0 := by
      rw [integral_prod _ (hei b), ← intervalIntegral.integral_of_le hb]
      exact hFb b (by positivity)
    have h2 := (integral_eq_zero_iff_of_nonneg (fun p => indicator_nonneg (fun p _ => he0 p) _)
      (hei b)).1 h1
    have h3 : IsOpen ((closure O)ᶜ ∩ Ioo (-b) b ×ˢ univ) :=
      isClosed_closure.isOpen_compl.inter (isOpen_Ioo.prod isOpen_univ)
    have := isOpenPosMeasure_frameVolume f.isFrame
    have h4 : (volume.prod (frameVolume f.toFun)).restrict ((closure O)ᶜ ∩ Ioo (-b) b ×ˢ univ) ≤
        (volume.restrict (Ioc (-b) b)).prod (frameVolume f.toFun) := by
      rw [← Measure.restrict_univ (μ := frameVolume f.toFun), Measure.prod_restrict,
        Measure.restrict_univ]
      exact Measure.restrict_mono_set _ (inter_subset_right.trans
        (prod_mono Ioo_subset_Ioc_self subset_rfl))
    refine Measure.eqOn_open_of_ae_eq (f := e) (g := 0) (μ := volume.prod (frameVolume f.toFun))
      ?_ h3 (fun p _ => (hec p).continuousWithinAt) continuousOn_const ⟨hp, ?_, trivial⟩
    · filter_upwards [h2.filter_mono (ae_mono h4), ae_restrict_mem h3.measurableSet]
        with p h5 h6
      rwa [indicator_of_mem (show p ∈ Oᶜ from fun h => h6.1 (subset_closure h))] at h5
    · exact abs_lt.1 (lt_add_one _)
  have hcl : ∀ p ∈ closure O, |p.1| ≤ 1 / 2 := fun p hp =>
    closure_minimal hO.abs_le (isClosed_le (continuous_fst.abs) continuous_const) hp
  have hin : ∀ t, |t| ≤ 1 → l2Inner f (S.toFun (timeSlice B t)) (S.toFun (timeSlice B t)) = 0 :=
    fun t ht1 => by
      refine le_antisymm ((H O B hO hB (fun t ht i y => ?_) 0 hε.le (hFb 3 (by norm_num)).le t
        ht1).trans_eq (mul_zero D)) (l2Inner_self_nonneg _)
      have h3 := h0 (t, y) (fun h => (one_half_lt_one.trans_le (ht.trans (le_abs_self t))).not_ge
        (hO.abs_le _ h)) i
      rwa [hρ.eq_one (ha1.trans (le_trans ht (le_abs_self t))), one_smul] at h3
  have hS0 : ∀ t, S.toFun (timeSlice B t) = 0 := fun t => by
    refine eq_zero_of_l2Inner_self_eq_zero (e := f)
      (fun i => (S.isConnection (hBt t) i).1.continuous) ?_
    obtain ⟨u, C, hu, hC, hCu, hCv⟩ := hB.exists_temporalGauge ht
    have h1 : ∀ s, l2Inner f (S.toFun (C s)) (S.toFun (C s)) =
        l2Inner f (S.toFun (timeSlice B s)) (S.toFun (timeSlice B s)) := fun s => by
      rw [hCu, S.l2Inner_toFun_gaugeTransform ht (hBt s) (hu s)]
    have h2 : ∀ s s', s ≤ s' → (∀ τ ∈ Ico s s', 1 ≤ |τ|) → C s' = C s := fun s s' hs hτ =>
      funext₂ fun i y => constant_of_has_deriv_right_zero (f := fun s => C s i y)
        (fun s _ => (hasDerivAt_formVelocity hC.contMDiff s i y).continuousAt.continuousWithinAt)
        (fun τ h3 => by
          have h4 := hasDerivAt_formVelocity hC.contMDiff τ i y
          have h5 := hout (τ, y) fun h => (one_half_lt_one.trans_le (hτ τ h3)).not_ge (hcl _ h)
          have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => by positivity).1 h5 i
            (Finset.mem_univ i)
          rw [hCv, norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6), mul_zero, zero_mul] at h4
          exact h4.hasDerivWithinAt) s' (right_mem_Icc.2 hs)
    rcases le_total |t| 1 with ht1 | ht1
    · exact hin t ht1
    · rw [← h1]
      rcases le_abs'.1 ht1 with h3 | h3
      · rw [← h2 t (-1) h3 fun τ hτ => le_abs'.2 (.inl hτ.2.le), h1, hin _ (by simp)]
      · rw [h2 1 t h3 fun τ hτ => le_abs'.2 (.inr hτ.1), h1, hin _ (by simp)]
  refine ⟨(sub_eq_zero.1 (hvdef ▸ hv)).symm, hr0, hS0, fun p hp => Finset.sum_eq_zero fun i _ => ?_⟩
  have h1 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((Finset.sum_eq_zero_iff_of_nonneg
    fun i _ => by positivity).1 (hout p hp) i (Finset.mem_univ i)))
  have h2 := h0 p (fun h => hp (subset_closure h)) i
  rw [h1, hS0, Pi.zero_apply, Pi.zero_apply, smul_zero, add_zero, zero_add] at h2
  rw [h1, h2, norm_zero]
  norm_num

/-- **Solutions on a cylinder with a short gap** which run from `x k` to `x l` raise the sum of the
Chern-Simons function and the function of the term, or they are constant. -/
theorem IsRegularSystem.exists_forall_of_gap [Finite G] [Finite κ] (h : IsRegularSystem P π q x)
    (hS : ∀ A, IsConnection (𝓡 3) q A → P.gradient π A = S.toFun A) (hx : S.IsQuietSystem x)
    (ht : IsTwist f.toFun q) {β : ℝ} (hβ : ∀ A, IsConnection (𝓡 3) q A → |S.function A| ≤ β) :
    ∃ a > 0, ∀ ρ B k l c, IsGap a ρ → IsConnectionOver (𝓡 3) q univ B →
      (∀ t i y, curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ (t, y) +
        curvature (isLocalFrameOn_cylinderFrame f.isFrame) B (i + 1).succ (i + 2).succ (t, y) +
          ρ t • S.toFun (timeSlice B t) i y = 0) →
      (∀ ε > 0, ∀ᶠ t in atTop, IsNearSlice q f.isFrame B (x k) (-t) ε) →
      (∀ ε > 0, ∀ᶠ t in atTop, IsNearSlice q f.isFrame B (x l) t ε) →
      Tendsto (fun b => ∫ t in -b..b, ∫ y, chargeDensity (isLocalFrameOn_cylinderFrame f.isFrame) B
        (t, y) ∂frameVolume f.toFun) atTop (𝓝 (2 * Real.pi ^ 2 * c)) →
      (∃ n : ℤ, chernSimons f (x l) - chernSimons f (x k) + Nat.card G * n = c ∧
        S.function (x l) - S.function (x k) < 2 * Real.pi ^ 2 * c) ∨
      (∀ (i : Fin 3) p, curvature (isLocalFrameOn_cylinderFrame f.isFrame) B 0 i.succ p = 0) := by
  obtain ⟨a, ha, H⟩ := h.exists_forall_of_hole hS hx ht hβ
    (fun k l => chernSimons f (x l) - chernSimons f (x k)) (Nat.cast_pos.2 (Nat.card_pos (α := G)))
  refine ⟨a, ha, fun ρ B k l c hρ hB h0 hk hl hc => ?_⟩
  obtain ⟨⟨n, rfl⟩, -⟩ := hx.exists_eq_chernSimons_sub ht hβ hB hk hl hc
  rcases H ρ ∅ B k l 0 n hρ S.isHole_empty hB (fun p _ i => h0 p.1 i p.2) hk hl le_rfl
    (by simpa using hc) with h1 | ⟨-, -, -, h1⟩
  · exact .inl ⟨n, rfl, h1⟩
  · refine .inr fun i p => norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_
      (sq_nonneg _)))
    exact (sq_norm_curvature_le _ B 0 i.succ p).trans_eq (h1 p (by simp))

end FurtherProofs.PropertyP
