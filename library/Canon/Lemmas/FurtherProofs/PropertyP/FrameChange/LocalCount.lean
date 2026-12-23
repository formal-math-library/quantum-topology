/-
The number of solutions with insertions for nearby frames.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FrameChange.RegularNear
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Separation

/-!
# The number of solutions for nearby frames

If insertions are in general position for a frame, then they give the same number of solutions for
all frames close to it.

## Main results

* `FurtherProofs.PropertyP.IsFramePath.eventually_exists_isClose`: solutions for nearby frames are
  close to solutions.
* `FurtherProofs.PropertyP.IsFramePath.eventually_insertionCount_eq`: the numbers are equal.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open MeasureTheory Set Manifold Filter

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {e f : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E₄ ∞ e univ} {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {K : Set M}

/-- A connection of finite energy has finite energy for nearby frames, too. -/
theorem IsFrameNear.integrable_energyDensity_formIn (h : IsFrameNear he f K (1 / 8))
    (hf : IsLocalFrameOn I E₄ ∞ f univ) (ht : IsTwist e q) (ht' : IsTwist f q)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A)
    (hi : Integrable (energyDensity he A) (frameVolume e)) :
    Integrable (energyDensity hf (formIn he f A)) (frameVolume f) := by
  have h2 : Integrable (energyDensity he A) (frameVolume f) :=
    hi.of_measure_le_smul ENNReal.coe_ne_top (h.frameVolume_le hf le_rfl)
  refine (h2.const_mul (2 ^ 10)).mono'
    (hA.formIn ht ht' he hf).continuous_energyDensity.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (energyDensity_nonneg hf _ x)]
  exact h.energyDensity_formIn_le le_rfl hA

variable {ι : Type*} [Fintype ι] [T2Space M]

/-- Connections with points which are not equivalent are not close for nearby frames, either. -/
theorem exists_forall_lt_or_ne (he : IsLocalFrameOn I E₄ ∞ e univ) (ht : IsTwist e q)
    {A B : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) (hB : IsConnection I q B) {x y : ι → M}
    (hne : ¬(IsGaugeEquivalent e q A B ∧ x = y)) (K : Set M) : ∃ d : ℝ≥0, 0 < d ∧ ∀ δ : ℝ≥0, δ ≤ d →
      ∀ {f : Fin 4 → (x : M) → TangentSpace I x}, IsLocalFrameOn I E₄ ∞ f univ →
        IsFrameNear he f K (1 / 8) → (∀ u ∈ gaugeGroup I q, ((2 * δ : ℝ≥0) : ℝ≥0∞) <
          eLpNorm (toForm (gaugeTransform f u (formIn he f A) - formIn he f B)) 2 (frameVolume f)) ∨
        ∀ v v' : ι → ℍ[ℝ], ‖v‖ ≤ δ → ‖v'‖ ≤ δ →
          (fun i => frameShift e (x i) (v i)) ≠ fun i => frameShift e (y i) (v' i) := by
  rcases not_and_or.1 hne with h | h
  · obtain ⟨L, ε, hL, hε, hsep⟩ := exists_le_eLpNorm_gaugeTransform_sub he ht (fun i => (hA i).1)
      (fun i => (hB i).1) h
    refine ⟨ε / 2 ^ 11, by positivity, fun δ hδ {f} hf hn => .inl fun u hu => ?_⟩
    have h1 := (hsep u fun x _ => ⟨(hu.1 x).of_le (by simp), hu.2.1 x,
      fun g _ => hu.2.2 g x⟩).trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have h2 := h1.trans (hn.eLpNorm_le_formIn hf le_rfl (by norm_num) _)
    rw [formIn_sub, ← gaugeTransform_formIn] at h2
    by_contra! h3
    have h4 : ε ≤ 2 ^ 9 * (2 * δ) := by
      have h5 := h2.trans (mul_le_mul_right h3 _)
      exact_mod_cast h5
    have h5 : 2 ^ 9 * (2 * δ) ≤ ε / 2 := by
      calc 2 ^ 9 * (2 * δ) ≤ 2 ^ 9 * (2 * (ε / 2 ^ 11)) := by gcongr
        _ = ε / 2 := by ring
    exact (h4.trans h5).not_gt (NNReal.half_lt_self hε.ne')
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hi
    obtain ⟨d, hd, h1⟩ := exists_frameShift_mem (e := e) (O := fun _ : Unit => U)
      (p := fun _ => x i) (fun _ => hU) fun _ => hxU
    obtain ⟨d', hd', h2⟩ := exists_frameShift_mem (e := e) (O := fun _ : Unit => V)
      (p := fun _ => y i) (fun _ => hV) fun _ => hyV
    refine ⟨min d.toNNReal d'.toNNReal, lt_min (Real.toNNReal_pos.2 hd) (Real.toNNReal_pos.2 hd'),
      fun δ hδ f _ _ => .inr fun v v' hv hv' hvv' => ?_⟩
    have h3 : (δ : ℝ) ≤ d :=
      (Real.le_toNNReal_iff_coe_le hd.le).1 (hδ.trans (min_le_left _ _))
    have h4 : (δ : ℝ) ≤ d' :=
      (Real.le_toNNReal_iff_coe_le hd'.le).1 (hδ.trans (min_le_right _ _))
    have h5 : frameShift e (x i) (v i) = frameShift e (y i) (v' i) := congrFun hvv' i
    refine disjoint_left.1 hUV (h1 (fun _ => v i) ?_ ()) (h5 ▸ h2 (fun _ => v' i) ?_ ())
    · exact (pi_norm_const_le _).trans ((norm_le_pi_norm v i).trans (hv.trans h3))
    · exact (pi_norm_const_le _).trans ((norm_le_pi_norm v' i).trans (hv'.trans h4))

variable {κ : Type*} [Fintype κ] [Fintype G] {τ : M → ℝ} {ν : Type*} {Φ : ν → TorusEnd e G}
  {P : Perturbation (I := I) e q} {C : Insertions e G ι κ ℂ} [Finite ν] [Nonempty ν]
  [PreconnectedSpace (MulAction.orbitRel.Quotient G M)]
  {p : ℝ → Fin 4 → (x : M) → TangentSpace I x}

/-- **Solutions with insertions for frames near `e`** are close to solutions for `e`. -/
theorem IsFramePath.eventually_exists_isClose (h : IsFramePath he p K) (hK : IsCompact K)
    (hτ : IsEndSystem τ Φ) (ht : IsTwist e q) (hq : HasNoInvariants q)
    (hP : P.HasCompactDomain) {R : ℝ}
    (hPR : P.support ⊆ {x | τ x ≤ R}) (hPK : Disjoint K (closure P.support))
    (hC : C.IsAdmissible P)
    (hZ : ∀ i, IsCompact {x | x ∈ C.domain i ∧ C.place i x = 0})
    (hCG : ∀ x, {i | ∃ g : G, g • x ∈ C.region i}.ncard < Nat.card G) {t₀ : ℝ} (h0 : p t₀ = e)
    {c : ℝ} (hc : ∀ (t : ℝ) P' A D, IsSolutionInFrame he (h.isLocalFrameOn t) P P' A D →
      (D.toLinearMap.index : ℝ) = c + 2 * charge he A) (hgen : IsInGeneralPosition he P C)
    {A₀ : Fin 4 → M → ℍ[ℝ]} (hA₀ : IsConnection I q A₀)
    (hA₀i : Integrable (energyDensity he A₀) (frameVolume e))
    (hι : c + 2 * charge he A₀ = 2 * Fintype.card ι) {r : ℝ≥0} (hr : 0 < r) :
    ∀ᶠ t in 𝓝 t₀, ∀ P' A D (x : ι → M), IsSolutionInFrame he (h.isLocalFrameOn t) P P' A D →
      InClass e q A₀ A → (∀ i, x i ∈ C.domain i) → C.value q A x = 0 →
        ∃ (k : Quotient (insertionSetoid he P C A₀)) (A' : Fin 4 → M → ℍ[ℝ]) (v : ι → ℍ[ℝ])
          (L : Set M), IsGaugeEquivalent e q A A' ∧ IsClose e L A' k.out.1.1 r ∧ ‖v‖ ≤ r ∧
            (fun i => frameShift e (k.out.1.2 i) (v i)) = x := by
  have hτ' := hτ.isExhaustion he
  by_contra hnot
  obtain ⟨s', hs', hbad⟩ := exists_seq_forall_of_frequently ((not_eventually.1 hnot).and_eventually
    (show ∀ᶠ t in 𝓝 t₀, IsFrameNear he (p t) K (1 / 8) by
      subst h0
      exact h.eventually_isFrameNear hK t₀ (by norm_num)))
  have hn := fun n => (hbad n).2
  replace hbad := fun n => (hbad n).1
  push Not at hbad
  choose P' A D x hA hcls hx hval hbad using hbad
  have hcharge : ∀ n, (D n).toLinearMap.index = 2 * (Fintype.card ι : ℤ) := fun n => by
    obtain ⟨u, hu, hu'⟩ := hcls n
    have h1 := (hA n).isConnection.gaugeTransform ht he hu
    have h2 := hu'.charge_eq hτ' h1 hA₀ (((hn n).integrable_energyDensity le_rfl (hA n).isSolution
      (hA n).isConnection).congr (ae_of_all _ fun x =>
        (energyDensity_gaugeTransform hu (hA n).isConnection x).symm)) hA₀i
    rw [charge_gaugeTransform hu (hA n).isConnection] at h2
    have h3 := hc _ _ _ _ (hA n)
    rw [h2, hι] at h3
    exact_mod_cast h3
  obtain ⟨ψ, x', B, g, hψ, hx', hx'C, hB, hBb, hBv, hBr, hg⟩ :=
    h.exists_isClose hK hτ ht hq hP hPR hPK hC hZ hCG h0 hc hgen hs' hA hcharge hx hval
  obtain ⟨u₀, hu₀, hBcls⟩ : InClass e q A₀ B := by
    obtain ⟨hg0, L, hL⟩ := hg 0
    exact (InClass.of_isNear (hL.isNear (by simp) ((hA (ψ 0)).isConnection.gaugeTransform ht he hg0)
      hB.isConnection)).symm.trans ((hcls (ψ 0)).of_isGaugeEquivalent ⟨g 0, hg0, rfl⟩)
  have hBv' : C.value q (gaugeTransform e u₀ B) x' = 0 := by
    rw [hC.value_gaugeTransform ht he hB.isConnection hu₀, hBv, map_zero]
  let z : insertionsNear he P C A₀ :=
    ⟨(gaugeTransform e u₀ B, x'), ⟨hB.gaugeTransform hu₀ ht, hBcls⟩, hx'C, hBv'⟩
  set k : Quotient (insertionSetoid he P C A₀) := ⟦z⟧
  have hk : IsGaugeEquivalent e q k.out.1.1 (gaugeTransform e u₀ B) ∧ k.out.1.2 = x' :=
    Quotient.mk_out (s := insertionSetoid he P C A₀) z
  obtain ⟨u, hu, hu'⟩ := IsGaugeEquivalent.trans (A := B) ⟨u₀, hu₀, rfl⟩ hk.1.symm
  have h2 : ∀ᶠ n in atTop, (2⁻¹ ^ n : ℝ≥0∞) ≤ r :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)).eventually_le_const
      (ENNReal.coe_pos.2 hr)
  have h3 : ∀ᶠ n in atTop, ∀ i, ∃ v ∈ Metric.ball (0 : ℍ[ℝ]) r,
      frameShift e (x' i) v = x (ψ n) i := eventually_all.2 fun i =>
    (tendsto_pi_nhds.1 hx' i).eventually
      (eventually_exists_frameShift_eq he (x' i) (Metric.ball_mem_nhds 0 (NNReal.coe_pos.2 hr)))
  obtain ⟨n, hnr, hnv⟩ := (h2.and h3).exists
  choose v hv hvx using hnv
  obtain ⟨hgn, L, hL⟩ := hg n
  refine hbad (ψ n) k _ v L (.trans ⟨g n, hgn, rfl⟩ ⟨u, hu, rfl⟩) ?_
    ((pi_norm_le_iff_of_nonneg r.coe_nonneg).2 fun i => (mem_ball_zero_iff.1 (hv i)).le) ?_
  · rw [← hu']
    exact (hL.gaugeTransform hu.2.1).mono subset_rfl hnr
  · rw [hk.2]
    exact funext hvx

/-- **The number of solutions with insertions for frames near `e`.** -/
theorem IsFramePath.eventually_insertionCount_eq (h : IsFramePath he p K) (hK : IsCompact K)
    (hτ : IsEndSystem τ Φ) (ht : IsTwist e q) (hpt : ∀ t, IsTwist (p t) q) (hq : HasNoInvariants q)
    {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) (hP : P.HasCompactDomain) {R : ℝ}
    (hPR : P.support ⊆ {x | τ x ≤ R}) (hPK : Disjoint K (closure P.support))
    (hC : C.IsAdmissible P) (hKC : Disjoint (⋃ i, C.region i) K)
    (hrun : ∀ i k, ∀ y ∈ (C.path i k).source, ∀ s, (C.path i k).point (s, y) ∈ C.region i)
    (hZ : ∀ i, IsCompact {x | x ∈ C.domain i ∧ C.place i x = 0})
    (hCG : ∀ x, {i | ∃ g : G, g • x ∈ C.region i}.ncard < Nat.card G) {t₀ : ℝ} (h0 : p t₀ = e)
    {c : ℝ} (hc : ∀ (t : ℝ) P' A D, IsSolutionInFrame he (h.isLocalFrameOn t) P P' A D →
      (D.toLinearMap.index : ℝ) = c + 2 * charge he A) (hgen : IsInGeneralPosition he P C)
    {A₀ : Fin 4 → M → ℍ[ℝ]} (hA₀ : IsConnection I q A₀) (hA₀b : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
    (hA₀i : Integrable (energyDensity he A₀) (frameVolume e))
    (hι : c + 2 * charge he A₀ = 2 * Fintype.card ι)
    [Finite (Quotient (insertionSetoid he P C A₀))] (b : ℝ≥0) :
    ∀ᶠ t in 𝓝 t₀, ∀ (hs' : IsComplexField (h.isLocalFrameOn t) G s)
      {P' : Perturbation (I := I) (p t) q}, IsSameTerm he P P' → P'.HasCompactDomain →
      P'.support = P.support → P'.majorant.bound ≤ b →
      insertionCount P' (C.push (isFrameDiffeo_refl (p t) G) he (h.isLocalFrameOn t))
        (formIn he (p t) A₀) (hpt t) hs' = insertionCount P C A₀ ht hs := by
  have hτ' := hτ.isExhaustion he
  let α := Quotient (insertionSetoid he P C A₀)
  have : Fintype α := Fintype.ofFinite α
  let B : α → Fin 4 → M → ℍ[ℝ] := fun k => k.out.1.1
  let x : α → ι → M := fun k => k.out.1.2
  have hB : ∀ k, IsSolution he P (B k) := fun k => k.out.2.1.1
  have hBA : ∀ k, IsNear e (B k) A₀ := fun k => k.out.2.1.2
  have hb : ∀ k, ∃ b, ∀ i y, ‖B k i y‖ ≤ b := fun k =>
    (⟨(), B k, hB k, hBA k⟩ : SolutionSpace he (fun _ : Unit => P) A₀).exists_norm_form_le hA₀b
  have hx : ∀ k i, x k i ∈ C.domain i := fun k => k.out.2.2.1
  have hval : ∀ k, C.value q (B k) (x k) = 0 := fun k => k.out.2.2.2
  have hreg : ∀ k, IsRegularInsertion he P C (B k) (x k) := fun k => by
    obtain ⟨D, hD, hD'⟩ := h.exists_isLinearization hτ ht hP h0 hc (hB k) (hb k)
    rw [(hBA k).charge_eq hτ' (hB k).isConnection hA₀ (hB k).integrable hA₀i, hι] at hD'
    exact hgen.isRegularInsertion (hB k) (hb k) hD (hx k) (hval k) (by exact_mod_cast hD')
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, IsEmbedded he q K₀ := by
    obtain ⟨S, hS⟩ := hτ.exists_isSobolevPiece_univ he
    exact ⟨_, hτ'.isEmbedded he hS q⟩
  obtain ⟨K₁, c₁, δ₁, hδ₁, hbK, hmod⟩ := exists_forall_isApproximateInsertion_near hτ ht hq hP hPR
    hC hrun hK hKC hB hb hreg hx hval b
  have hsep : ∀ z : {z : α × α // z.1 ≠ z.2}, ¬(IsGaugeEquivalent e q (B z.1.1) (B z.1.2) ∧
      x z.1.1 = x z.1.2) := fun z hz => z.2 (by
    rw [← Quotient.out_eq z.1.1, ← Quotient.out_eq z.1.2]
    exact Quotient.sound hz)
  choose d hd hsep using fun z => exists_forall_lt_or_ne he ht (hB _).isConnection
    (hB _).isConnection (hsep z) K
  obtain ⟨⟨d₀, hd₀⟩, hd₀'⟩ := Finite.exists_ge fun z => (⟨d z, hd z⟩ : Ioi (0 : ℝ≥0))
  set δ := min δ₁ d₀
  have hδ : 0 < δ := lt_min hδ₁ hd₀
  set r₀ := insertionRadius (2 ^ 15 * K₀) K₁ c₁ δ
  have hr₀ : 0 < r₀ := insertionRadius_pos hδ
  obtain ⟨θ, hθ, hmod⟩ := hmod r₀ hr₀
  set r := r₀ / 2 ^ 9
  have hr : 0 < r := by positivity
  have hr₀' : 2 ^ 9 * r ≤ r₀ := (mul_div_cancel₀ r₀ (by norm_num)).le
  have h1 : ∀ᶠ t in 𝓝 t₀, IsFrameNear he (p t) K (min θ (1 / 8)) := by
    subst h0
    exact h.eventually_isFrameNear hK t₀ (by positivity)
  filter_upwards [h1, h.eventually_exists_isClose hK hτ ht hq hP hPR hPK hC hZ hCG h0 hc hgen hA₀
    hA₀i hι hr] with t hn hclose hs' P' hPP' hP' hsupp hPb
  have hn' := hn.mono (min_le_right θ (1 / 8))
  have hf := h.isLocalFrameOn t
  have ht' := hpt t
  obtain ⟨c', Ψ, hΨ⟩ := hτ.exists_inFrame hK fun x hx i => hn'.eq_of_notMem i hx
  choose D hD hD' using fun k => hΨ.exists_isLinearization ht' hs' hP'
    ((hB k).isConnection.formIn ht ht' he hf) (hn'.exists_norm_formIn_le le_rfl (hb k))
  choose l' happ hsign using fun k => hmod hf ht' (hn.mono (min_le_left θ (1 / 8))) hPP' hsupp hPb k
    (hD k)
  have hC' : (C.push (isFrameDiffeo_refl (p t) G) he hf).IsAdmissible P' :=
    hC.push (isFrameDiffeo_refl (p t) G) he hf (hsupp.trans (image_id _).symm)
  obtain ⟨T, hT⟩ := (hK.image hτ.contMDiff.continuous).bddAbove
  have key := hΨ.insertionCount_eq_sum (by simp) ht' hs' (hn'.isEmbedded ht ht' hf le_rfl hK₀) hP'
    (hPb.trans hbK) (hn'.exists_norm_formIn_le le_rfl hA₀b) hC' (R := max R T - c') hδ
    (fun k => (happ k).mono le_rfl le_rfl le_rfl (min_le_left _ _)) le_rfl
    (fun k => hn'.exists_norm_formIn_le le_rfl (hb k)) (fun k => ?_)
    (fun k => hn'.integrable_energyDensity_formIn hf ht ht' (hB k).isConnection (hB k).integrable)
    (fun k i y hy => ?_) (fun z hz => ?_) (fun k j hkj => ?_) hD
  · refine key.trans ?_
    rw [insertionCount, finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun k _ => hsign k hs hs' (hD' k)
  · exact (hn'.inClass_formIn_iff hf le_rfl ht ht' hA₀ (hB k).isConnection).2
      (.of_isNear (hBA k))
  · have h2 : max R T < τ y := by linarith
    rw [hn'.selfDualCurvature_eq hf (hB k).isConnection i fun h3 =>
      (hT (mem_image_of_mem τ h3)).not_gt ((le_max_right _ _).trans_lt h2)]
    have h3 := (hB k).selfDualCurvature_add i y
    rwa [P.eq_zero i fun h => (hPR h).not_gt ((le_max_left _ _).trans_lt h2), add_zero] at h3
  · obtain ⟨⟨hz, hzA⟩, hzx, hz0⟩ := hz
    have h2 : formIn he (p t) (formIn hf e z.1) = z.1 := formIn_formIn he hf z.1
    have hzb : ∃ b, ∀ i y, ‖z.1 i y‖ ≤ b := (⟨(), z.1, hz, hzA⟩ : SolutionSpace hf
      (fun _ : Unit => P') (formIn he (p t) A₀)).exists_norm_form_le
        (hn'.exists_norm_formIn_le le_rfl hA₀b)
    have hzc : IsConnection I q (formIn hf e z.1) := hz.isConnection.formIn ht' ht hf he
    obtain ⟨D', hD', -⟩ := hΨ.exists_isLinearization ht' hs' hP' hz.isConnection hzb
    obtain ⟨k, A', v, L, ⟨u, hu, hu'⟩, hL, hv, hxv⟩ := hclose P' (formIn hf e z.1) D' z.2
      ⟨hPP', hP', hsupp, hzc, by rwa [h2], by rwa [h2], by rwa [h2]⟩
      ((hn'.inClass_formIn_iff hf le_rfl ht ht' hA₀ hzc).1 (by rw [h2]; exact .of_isNear hzA)) hzx
      (by
        have h3 := C.value_push (q := q) (isFrameDiffeo_refl (p t) G) he hf (formIn hf e z.1) z.2
        rw [← h2] at hz0
        exact h3.symm.trans hz0)
    have hcl : ∀ {p' : ℝ≥0∞}, 1 ≤ p' → p' ∈ ({2, 4} : Set ℝ≥0∞) →
        eLpNorm (toForm (formIn he (p t) A' - formIn he (p t) (B k))) p' (frameVolume (p t)) ≤ r₀ :=
      fun {p'} hp hp' => by
        rw [← formIn_sub]
        refine (hn'.eLpNorm_formIn_le hf le_rfl hp _).trans
          ((mul_le_mul_right (hL.eLpNorm_le p' hp') _).trans ?_)
        exact_mod_cast hr₀'
    refine ⟨k, formIn he (p t) A', v, ⟨u, hu, ?_⟩, hxv.symm, hv.trans ?_,
      hcl (by norm_num) (by simp), hcl (by norm_num) (by simp)⟩
    · rw [← h2]
      exact (gaugeTransform_formIn he (p t) u _).trans (congrArg _ hu')
    · exact NNReal.coe_le_coe.2 ((le_mul_of_one_le_left' (by norm_num)).trans hr₀')
  · exact hsep ⟨(k, j), hkj⟩ δ ((min_le_right _ _).trans (hd₀' ⟨(k, j), hkj⟩)) hf hn'

end FurtherProofs.PropertyP
