/-
The nearest one among the weak transforms of a family of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Limit
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Minimiser

/-!
# The nearest transform in a family

Let each member of a family of connections be equivalent to one with a parameter in a compact set.
Among the weak transforms `A + b` of all members for which `b` has bounded norm in `L⁴` there is one
for which the norm of `b` in `L²` is least.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isWeakTransform_limit`: limits of weak
  transforms.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isWeakTransform_le_of_family`: the nearest
  transform.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {A₀ A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- **Limits of weak transforms.**  Weak transforms which are bounded in `L²` have a limit, and its
norms are at most the bounds of their norms. -/
theorem exists_isWeakTransform_limit
    (hA₀ : ∀ K : Set M, IsCompact K → MemLp A₀ 2 (T.volume.restrict K))
    (hA : ∀ K : Set M, IsCompact K → MemLp A 2 (T.volume.restrict K))
    {b : ℕ → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : ℕ → M → ℍ[ℝ]}
    (h : ∀ k, F.IsWeakTransform A₀ A (b k) (u k)) {R : ℝ≥0}
    (hR : ∀ k, eLpNorm (b k) 2 T.volume ≤ R) :
    ∃ b' u', F.IsWeakTransform A₀ A b' u' ∧ ∀ (q C : ℝ≥0∞), 1 ≤ q →
      (∀ᶠ k in atTop, eLpNorm (b k) q T.volume ≤ C) → eLpNorm b' q T.volume ≤ C := by
  obtain ⟨φ, w, p, v, hφ, hw, hp, -, hv⟩ := exists_weakGauge_limit hA₀ hA
    (fun k => (h k).memLp) hR fun k => (h k).isWeakGauge
  -- an imaginary representative of the limit
  have hpp : p =ᵐ[T.volume] fun x => WithLp.toLp 2 fun i => (p x i).im := by
    filter_upwards [ae_mem_of_convergesInMean two_ne_zero hp (isClosed_re_eq_zero n) fun k x i =>
      Finset.sum_induction _ (fun a : PiLp 2 fun _ : Fin n => ℍ[ℝ] => (a i).re = 0)
        (fun a c ha hc => by rw [PiLp.add_apply, Quaternion.re_add, ha, hc, add_zero]) rfl
        fun m _ => by
          rw [PiLp.smul_apply, Quaternion.re_smul, (h (φ m)).re_eq_zero, smul_zero]] with x hx
    ext i : 1
    exact (im_eq_self (hx i)).symm
  refine ⟨_, v, ⟨hp.2.1.ae_eq hpp, fun x i => Quaternion.re_im _, hv _ hpp⟩, fun q C hq hC => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hC
  rw [← eLpNorm_congr_ae hpp]
  refine eLpNorm_le_of_convergesInMean two_ne_zero hp ?_
  filter_upwards [eventually_ge_atTop N] with k hk
  exact (hw k).eLpNorm_sum_le hq (fun k => (h (φ k)).memLp.1) fun m hm =>
    hN _ (hk.trans (hm.trans (hφ.id_le m)))

/-- Weak gauge transformations one after the other. -/
theorem IsWeakGauge.trans {B C : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u v : M → ℍ[ℝ]}
    (h : F.IsWeakGauge A B u) (h' : F.IsWeakGauge B C v) :
    F.IsWeakGauge A C fun x => u x * v x := by
  refine ⟨fun x => by rw [norm_mul, h.norm_eq_one, h'.norm_eq_one, one_mul],
    (h.isLocalJet.pairing F.isParallelPairing_mul h'.isLocalJet (C := 1)
      (fun x => (h.norm_eq_one x).le) fun x => (h'.norm_eq_one x).le).congr (ae_eq_refl _)
        (ae_of_all _ fun x => PiLp.ext fun i => ?_)⟩
  show (u x * B x i - A x i * u x) * v x + u x * (v x * C x i - B x i * v x) = _
  noncomm_ring

omit [SigmaCompactSpace M] in
/-- Smooth gauge transformations are weak ones. -/
theorem isWeakGauge_gaugeTransform {u : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) :
    F.IsWeakGauge A (F.gaugeTransform u A) u := by
  refine ⟨hu.2, hu.1.isLocalJet.congr (ae_eq_refl _) (ae_of_all _ fun x => PiLp.ext fun i => ?_)⟩
  show F.deriv i u x = u x * F.gaugeTransform u A x i - A x i * u x
  rw [gaugeTransform_apply, mul_add, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hu x), one_mul, one_mul, add_sub_cancel_left]

variable {T : MetricFrame I M 4} {F : QuaternionBundle T} {A₀ A₁ A : M → FormSpace}

omit [BoundarylessManifold I M] [T2Space M] in
/-- Weak transforms of a connection, as weak transforms of another one. -/
theorem IsWeakTransform.exists_of_sub {b : M → FormSpace} {u : M → ℍ[ℝ]}
    (h : F.IsWeakTransform A₁ A b u) (hm : MemLp (fun x => A₁ x - A₀ x) 2 T.volume)
    (h0 : ∀ x i, (A₁ x i - A₀ x i).re = 0) :
    ∃ b', F.IsWeakTransform A₀ A b' u ∧ ∀ q, 1 ≤ q →
      eLpNorm b' q T.volume ≤ eLpNorm b q T.volume + eLpNorm (fun x => A₁ x - A₀ x) q T.volume := by
  have hu := h.isWeakGauge.norm_eq_one
  have hum := h.isWeakGauge.aestronglyMeasurable
  set c : M → FormSpace := fun x =>
    WithLp.toLp 2 fun i => star (u x) * (A₁ x i - A₀ x i) * u x
  have hcm : AEStronglyMeasurable c T.volume :=
    aestronglyMeasurable_form fun i => ((continuous_star.comp_aestronglyMeasurable hum).mul
      ((PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hm.1)).mul hum
  have hc (q : ℝ≥0∞) : eLpNorm c q T.volume = eLpNorm (fun x => A₁ x - A₀ x) q T.volume :=
    eLpNorm_congr_norm_ae (ae_of_all _ fun x => by simp [c, PiLp.norm_eq_of_L2, hu])
  refine ⟨fun x => b x - c x, ⟨h.memLp.sub ⟨hcm, (hc 2).trans_lt hm.2⟩, fun x i => ?_,
    hu, h.isWeakGauge.isLocalJet.congr (ae_eq_refl _) (ae_of_all _ fun x => PiLp.ext fun i => ?_)⟩,
    fun q hq => (eLpNorm_sub_le h.memLp.1 hcm hq).trans_eq (by rw [hc])⟩
  · have h1 : (star (u x) * (A₁ x i - A₀ x i) * u x).re = 0 := by
      rw [← Quaternion.star_eq_neg, star_mul, star_mul, star_star,
        Quaternion.star_eq_neg.2 (h0 x i)]
      noncomm_ring
    simp [c, h.re_eq_zero, h1]
  · have h1 : u x * star (u x) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu]
      simp
    show u x * (A x i + b x i) - A₁ x i * u x = u x * (A x i + (b x i - c x i)) - A₀ x i * u x
    have h2 : u x * c x i = (A₁ x i - A₀ x i) * u x := by
      show u x * (star (u x) * (A₁ x i - A₀ x i) * u x) = _
      rw [← mul_assoc, ← mul_assoc, h1, one_mul]
    rw [← add_sub_assoc, mul_sub, h2]
    noncomm_ring

/-- **The nearest transform in a family**: among the transforms of all members with a bound of the
norm in `L⁴` there is one with least norm in `L²`. -/
theorem exists_isWeakTransform_le_of_family [CompactSpace M] {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsSeqCompact K) {B : X → M → FormSpace}
    (hB : ∀ a, F.IsConnection (B a))
    (hlim : ∀ (a : ℕ → X) (a₀ : X), Tendsto a atTop (𝓝 a₀) →
      TendstoUniformly (fun k => B (a k)) (B a₀) atTop)
    (hrep : ∀ a, ∃ a' ∈ K, F.IsGaugeEquivalent (B a') (B a))
    (hA : MemLp A 2 T.volume) {δ : ℝ≥0∞} {a₀ : X} {b₀ : M → FormSpace}
    {u₀ : M → ℍ[ℝ]} (h₀ : F.IsWeakTransform (B a₀) A b₀ u₀) (hδ : eLpNorm b₀ 4 T.volume ≤ δ) :
    ∃ a b u, F.IsWeakTransform (B a) A b u ∧ eLpNorm b 4 T.volume ≤ δ ∧
      ∀ a' b' u', F.IsWeakTransform (B a') A b' u' → eLpNorm b' 4 T.volume ≤ δ →
        eLpNorm b 2 T.volume ≤ eLpNorm b' 2 T.volume := by
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  set μ := T.volume
  set S : Set ℝ≥0∞ := {r | ∃ a ∈ K, ∃ b u, F.IsWeakTransform (B a) A b u ∧ eLpNorm b 4 μ ≤ δ ∧
    eLpNorm b 2 μ = r}
  have hS {a b u} (h : F.IsWeakTransform (B a) A b u) (h4 : eLpNorm b 4 μ ≤ δ) :
      eLpNorm b 2 μ ∈ S := by
    obtain ⟨a', ha', v, hv, hva⟩ := hrep a
    exact ⟨a', ha', b, _, ⟨h.memLp, h.re_eq_zero,
      (hva ▸ isWeakGauge_gaugeTransform hv).trans h.isWeakGauge⟩, h4, rfl⟩
  obtain ⟨r, hr, hlimr, hrS⟩ := exists_seq_tendsto_sInf (S := S) ⟨_, hS h₀ hδ⟩ (OrderBot.bddBelow S)
  choose a ha b u hbu hb4 hbr using hrS
  obtain ⟨a', ha', φ, hφ, hφa⟩ := hK ha
  -- the differences of the connections tend to zero
  have hsmall (q : ℝ≥0∞) :
      Tendsto (fun k => eLpNorm (fun x => B (a (φ k)) x - B a' x) q μ) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    have h1 : Tendsto (fun C : ℝ => μ univ ^ q.toReal⁻¹ * ENNReal.ofReal C) (𝓝[>] 0) (𝓝 0) := by
      simpa using (ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal tendsto_id)
        (.inr (ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg)
          (measure_ne_top μ univ)))).mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)))
    obtain ⟨C, hC, hC0⟩ := ((h1.eventually_le_const hε).and self_mem_nhdsWithin).exists
    filter_upwards [Metric.tendstoUniformly_iff.1 (hlim _ _ hφa) C hC0] with k hk
    refine (eLpNorm_le_of_ae_bound (ae_of_all _ fun x => ?_)).trans hC
    rw [← dist_eq_norm, dist_comm]
    exact (hk x).le
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((hsmall 2).eventually_le_const one_pos)
  have hsub (k : ℕ) := (hbu (φ (k + N))).exists_of_sub (A₀ := B a')
    ⟨((hB _).1.sub (hB a').1).stronglyMeasurable.aestronglyMeasurable,
      (hN (k + N) (Nat.le_add_left _ _)).trans_lt ENNReal.one_lt_top⟩
    fun x i => by simp [(hB _).2 x i]
  choose b' hb' hle using hsub
  obtain ⟨c, v, hcv, hc⟩ := exists_isWeakTransform_limit
    (fun K hK => (hB a').1.memLp_restrict 2 hK) (fun K _ => hA.restrict K) hb'
    (R := (r 0 + 1).toNNReal) fun k => by
      rw [ENNReal.coe_toNNReal (ENNReal.add_ne_top.2
        ⟨hbr 0 ▸ (hbu 0).memLp.eLpNorm_ne_top, ENNReal.one_ne_top⟩)]
      exact (hle k 2 one_le_two).trans (add_le_add ((hbr _).trans_le (hr (Nat.zero_le _)))
        (hN _ (Nat.le_add_left _ _)))
  have hc' {q L : ℝ≥0∞} (hq : 1 ≤ q) {f : ℕ → ℝ≥0∞} (hf : ∀ k, eLpNorm (b (φ k)) q μ ≤ f k)
      (hL : Tendsto f atTop (𝓝 L)) : eLpNorm c q μ ≤ L := by
    refine le_of_forall_gt_imp_ge_of_dense fun C hC => hc q C hq ?_
    have h1 := (hL.add (hsmall q)).comp (tendsto_add_atTop_nat N)
    rw [add_zero] at h1
    filter_upwards [h1.eventually_le_const hC] with k hk
    exact (hle k q hq).trans ((add_le_add_left (hf _) _).trans hk)
  exact ⟨a', c, v, hcv, hc' (by norm_num) (fun k => hb4 _) tendsto_const_nhds, fun a b u h h4 =>
    (hc' one_le_two (fun k => (hbr _).le) (hlimr.comp hφ.tendsto_atTop)).trans (sInf_le (hS h h4))⟩

end FurtherProofs.InstantonKnot.QuaternionBundle
