/-
Means of the spinors of pairs near moving points.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.PhaseComponent
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.TrajectorySpace

/-!
# Means of the spinors

The pairs on trajectories are compact up to gauge transformations.  So their spinors, turned by the
phases of an atlas, are equicontinuous, and their means near a point are near their values there.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_norm_sub_phaseComponent_le`: means near a point.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsRegular.exists_sum_near`: sums of means that are near
  the values at moving points.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open MeasureTheory Set Manifold MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} (P : PhaseAtlas D.frame) (k : Fin P.card) (ψ : ℍ[ℝ])

variable {P k} in
/-- The oscillation of the components on a compact set is invariant under gauge transformations and
continuous along smooth families. -/
private theorem invariant_sSup_phaseComponent {K : Set D.Slice} (hK : IsCompact K)
    (hw : ∀ y ∈ K, P.weight k y ≠ 0) {p : D.Slice} (hp : P.weight k p ≠ 0) :
    let F (c : MonopoleFloer.Field D.Slice) : ℂ :=
      (sSup ((fun y => ‖D.phaseComponent P k ψ c y - D.phaseComponent P k ψ c p‖) '' K) : ℝ)
    (∀ x, IsSmoothField x → ∀ g ∈ gaugeGroup D.Slice,
      F (gaugeField D.isLocalFrameOn D.field g x) = P.character g ^ 0 * F x) ∧
    ∀ z : ℝ → MonopoleFloer.Field D.Slice, IsSmoothFamily z → Continuous fun t => F (z t) := by
  refine ⟨fun x hx g hg => ?_, fun z hz => Complex.continuous_ofReal.comp
    (hK.continuous_sSup (f := fun t y =>
      ‖D.phaseComponent P k ψ (z t) y - D.phaseComponent P k ψ (z t) p‖) ?_)⟩
  · rw [pow_zero, one_mul]
    refine congrArg (fun s : Set ℝ => ((sSup s : ℝ) : ℂ)) (image_congr fun y hy => ?_)
    rw [phaseComponent_gaugeField ψ hx hg (hw y hy), phaseComponent_gaugeField ψ hx hg hp,
      ← mul_sub, norm_mul, P.norm_character hg, one_mul]
  · exact ((continuous_phaseComponent P k ψ hz).sub ((continuous_phaseComponent P k ψ hz).comp
      (continuous_fst.prodMk continuous_const))).norm

variable {P k} in
/-- **The components are equicontinuous** where the weight does not vanish. -/
private theorem exists_mem_nhds_norm_sub_le (hD : D.IsRegular) (m : ℤ) {p : D.Slice}
    (hp : P.weight k p ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∃ V ∈ 𝓝 p, ∀ {c}, D.IsOnTrajectory m c →
      ∀ y ∈ V, ‖D.phaseComponent P k ψ c y - D.phaseComponent P k ψ c p‖ ≤ ε := by
  obtain ⟨t, -, ht, hF⟩ := hD.exists_compactSpace P m
  let d (c : MonopoleFloer.Field D.Slice) (y : D.Slice) : ℝ :=
    ‖D.phaseComponent P k ψ c y - D.phaseComponent P k ψ c p‖
  have hd {c} (hc : D.IsOnTrajectory m c) : Continuous (d c) :=
    ((continuous_phaseComponent_apply P k ψ hc.isSmoothField.1).sub continuous_const).norm
  have h1 (c : {c // D.IsOnTrajectory m c}) : ∃ K, IsCompact K ∧ K ∈ 𝓝 p ∧
      ∀ y ∈ K, P.weight k y ≠ 0 ∧ d c.1 y < ε / 2 := by
    have h2 : ∀ᶠ y in 𝓝 p, P.weight k y ≠ 0 ∧ d c.1 y < ε / 2 :=
      ((P.contMDiff_weight k).continuous.continuousAt.eventually_ne hp).and
        ((hd c.2).continuousAt.eventually_lt_const (by simpa [d] using hε))
    obtain ⟨K, hK, h4, h5⟩ := local_compact_nhds h2
    exact ⟨K, h5, hK, h4⟩
  choose K hK hKp hKd using h1
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover
    (fun c => {c' : {c // D.IsOnTrajectory m c} | sSup (d c'.1 '' K c) < ε}) fun c => by
      have h3 := invariant_sSup_phaseComponent ψ (hK c) (fun y hy => (hKd c y hy).1) hp
      have h4 := Complex.continuous_re.comp
        (hF 0 (fun x => (sSup (d x '' K c) : ℝ)) h3.1 fun z hz _ => h3.2 z hz)
      refine (isOpen_lt h4 continuous_const).mem_nhds (lt_of_le_of_lt (csSup_le
        ((nonempty_of_mem (mem_of_mem_nhds (hKp c))).image _) ?_) (half_lt_self hε))
      rintro _ ⟨y, hy, rfl⟩
      exact (hKd c y hy).2.le
  refine ⟨⋂ c ∈ s, K c, (Filter.biInter_finset_mem s).2 fun c _ => hKp c, fun {c} hc y hy => ?_⟩
  obtain ⟨c', hc', h3⟩ := mem_iUnion₂.1 (hs.ge (mem_univ (⟨c, hc⟩ : {c // D.IsOnTrajectory m c})))
  exact (le_csSup ((hK c').bddAbove_image (hd hc).continuousOn)
    (mem_image_of_mem _ (mem_iInter₂.1 hy c' hc'))).trans h3.le

/-- Integrals of the spinors against multiples of `ψ` are integrals of the components. -/
private theorem spinors_single {b : D.Slice → ℝ} (hb : Continuous b)
    {c : MonopoleFloer.Field D.Slice} (hc : IsSmoothField c) :
    P.spinors D.isLocalFrameOn D.field (fun y => Pi.single k (b y • ψ)) c =
      ∫ y, (P.weight k y * b y) • D.phaseComponent P k ψ c y ∂frameVolume D.frame := by
  have : IsFiniteMeasure (frameVolume D.frame) := isFiniteMeasure_frameVolume D.isLocalFrameOn
  have h1 : Integrable (fun y => (P.weight k y * b y) • D.phaseComponent P k ψ c y)
      (frameVolume D.frame) := (((P.contMDiff_weight k).continuous.mul hb).smul
    (continuous_phaseComponent_apply P k ψ hc)).integrable_of_hasCompactSupport (.of_compactSpace _)
  refine Complex.ext ?_ ?_
  · refine ((Fintype.sum_eq_single k fun j hj => ?_).trans ?_).trans (integral_re h1)
    · simp [PhaseAtlas.spinor, hj]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [phaseComponent_eq, real_inner_smul_left, mul_assoc]
  · refine ((Fintype.sum_eq_single k fun j hj => ?_).trans ?_).trans (integral_im h1)
    · simp [PhaseAtlas.spinor, hj, spinorSMul]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp [phaseComponent_eq, spinorSMul_smul, real_inner_smul_left, mul_assoc]

variable {P k} in
/-- **Means of the spinors** near a point are near the components there. -/
theorem exists_norm_sub_phaseComponent_le (hD : D.IsRegular) (m : ℤ) {p : D.Slice}
    (hp : P.weight k p ≠ 0) {ε : ℝ} (hε : 0 < ε) : ∃ V ∈ 𝓝 p, ∃ f,
      D.IsEquivariantFunction P.character f ∧ ∀ {c}, D.IsOnTrajectory m c →
        ∀ y ∈ V, ‖f c - D.phaseComponent P k ψ c y‖ ≤ ε := by
  obtain ⟨V, hV, h⟩ := exists_mem_nhds_norm_sub_le ψ hD m hp (half_pos hε)
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed
    (isOpen_interior (s := V)).isClosed_compl (isClosed_singleton (x := p))
    (disjoint_singleton_right.2 fun h1 => h1 (mem_interior_iff_mem_nhds.2 hV))
  have : IsFiniteMeasure (frameVolume D.frame) := isFiniteMeasure_frameVolume D.isLocalFrameOn
  have := isOpenPosMeasure_frameVolume D.isLocalFrameOn
  have hw := (P.contMDiff_weight k).continuous
  have hi {E : Type} [NormedAddCommGroup E] {g : D.Slice → E} (hg : Continuous g) :
      Integrable g (frameVolume D.frame) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  let β (y : D.Slice) : ℝ := P.weight k y * (f y * P.weight k y)
  have hβ : Continuous β := hw.mul (f.continuous.mul hw)
  have hβ0 (y) : 0 ≤ β y := by
    have := mul_nonneg (hf y).1 (mul_self_nonneg (P.weight k y))
    simp only [β]
    linarith
  have h1 : 0 < ∫ y, β y ∂frameVolume D.frame :=
    hβ.integral_pos_of_hasCompactSupport_nonneg_nonzero (.of_compactSpace _) hβ0
      (x := p) (by simp [β, hp, hf1 rfl])
  set a : ℝ := (∫ y, β y ∂frameVolume D.frame)⁻¹
  have hU : Continuous fun y => (a * (f y * P.weight k y)) • ψ := by fun_prop
  refine ⟨V, hV, _, isEquivariantFunction_spinors P
    ⟨fun y => Pi.single k ((a * (f y * P.weight k y)) • ψ), (continuous_single k).comp hU⟩,
      fun {c} hc y hy => ?_⟩
  have h2 := continuous_phaseComponent_apply P k ψ hc.isSmoothField.1
  have h3 : ∫ y', a * β y' ∂frameVolume D.frame = 1 := by
    rw [integral_const_mul, inv_mul_cancel₀ h1.ne']
  have h4 : P.spinors D.isLocalFrameOn D.field
      (fun y => Pi.single k ((a * (f y * P.weight k y)) • ψ)) c - D.phaseComponent P k ψ c y =
        ∫ y', (a * β y') • (D.phaseComponent P k ψ c y' - D.phaseComponent P k ψ c y)
          ∂frameVolume D.frame := by
    simp only [smul_sub]
    rw [integral_sub (hi (by fun_prop)) (hi (by fun_prop)), integral_smul_const, h3, one_smul,
      spinors_single P k ψ (by fun_prop) hc.isSmoothField.1]
    simp only [β, mul_left_comm]
  refine (congrArg norm h4).trans_le ((norm_integral_le_of_norm_le
    (hi (g := fun y' => a * β y' * ε) (by fun_prop)) (ae_of_all _ fun y' => ?_)).trans_eq ?_)
  · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 h1.le) (hβ0 y'))]
    by_cases h5 : y' ∈ interior V
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (inv_nonneg.2 h1.le) (hβ0 y'))
      have h6 := h hc y' (interior_subset h5)
      have h7 := h hc y hy
      rw [← sub_sub_sub_cancel_right _ _ (D.phaseComponent P k ψ c p)]
      exact (norm_sub_le_of_le h6 h7).trans_eq (add_halves ε)
    · simp [β, hf0 h5]
  · rw [integral_mul_const, h3, one_mul]

/-- **Means of the spinors** near moving points are near the values there, up to phases. -/
theorem IsRegular.exists_sum_near (hD : D.IsRegular) (P : PhaseAtlas D.frame) {y : ℂ → D.Slice}
    (hy : Continuous y) {R : ℝ} {k : Fin P.card} (hk : ∀ x, ‖x‖ ≤ R → P.weight k (y x) ≠ 0)
    (ψ : ℍ[ℝ]) (m : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (q : Fin n → ℂ → ℝ) (f : Fin n → MonopoleFloer.Field D.Slice → ℂ),
      (∀ i, ContDiff ℝ ∞ (q i) ∧ D.IsEquivariantFunction P.character (f i)) ∧
      ∀ {c}, D.IsOnTrajectory m c → ∀ x, ‖x‖ ≤ R →
        ‖∑ i, q i x * f i c - D.phaseComponent P k ψ c (y x)‖ ≤ ε := by
  have hk' (x : Metric.closedBall (0 : ℂ) R) : P.weight k (y x) ≠ 0 :=
    hk x (mem_closedBall_zero_iff.1 x.2)
  choose V hV f hf h using fun x => exists_norm_sub_phaseComponent_le ψ hD m (hk' x) hε
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : ℂ) R).elim_nhds_subcover'
    (fun x hx => interior (y ⁻¹' V ⟨x, hx⟩)) fun x hx =>
      interior_mem_nhds.2 (hy.continuousAt.preimage_mem_nhds (hV ⟨x, hx⟩))
  obtain ⟨q, hq⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ)
    Metric.isClosed_closedBall (fun i => interior (y ⁻¹' V (t.equivFin.symm i)))
    (fun _ => isOpen_interior) fun x hx => by
      obtain ⟨x', hx', h1⟩ := mem_iUnion₂.1 (ht hx)
      exact mem_iUnion.2 ⟨t.equivFin ⟨x', hx'⟩, by simpa using h1⟩
  refine ⟨t.card, fun i => q i, fun i => f (t.equivFin.symm i),
    fun i => ⟨(q i).contMDiff.contDiff, hf _⟩, fun {c} hc x hx => ?_⟩
  have h1 : ∑ i, q i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact q.sum_eq_one (mem_closedBall_zero_iff.2 hx)
  have h2 : ∑ i, q i x * f (t.equivFin.symm i) c - D.phaseComponent P k ψ c (y x) =
      ∑ i, q i x • (f (t.equivFin.symm i) c - D.phaseComponent P k ψ c (y x)) := by
    simp only [smul_sub, Finset.sum_sub_distrib]
    rw [← Finset.sum_smul, h1, one_smul]
    simp only [Complex.real_smul]
  refine (congrArg norm h2).trans_le ((norm_sum_le_of_le _ fun i _ => ?_).trans_eq
    ((Finset.sum_mul _ _ ε).symm.trans (h1 ▸ one_mul ε)))
  rw [norm_smul, Real.norm_of_nonneg (q.nonneg i x)]
  by_cases h3 : q i x = 0
  · simp [h3]
  · exact mul_le_mul_of_nonneg_left (h _ hc _ (interior_subset (s := y ⁻¹' V _)
      (hq i (subset_tsupport _ h3)))) (q.nonneg i x)

end FurtherProofs.MonopoleKnot.SliceDatum
