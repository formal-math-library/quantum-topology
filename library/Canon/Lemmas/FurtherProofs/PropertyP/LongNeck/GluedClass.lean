/-
The class of a connection which is glued along a long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluedCount
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.TrivialEnds

/-!
# The class of a glued connection

Solutions on both halves of a twisted space with a long neck which tend to the same flat connection
on the neck are glued to a connection.  Its charge is the sum of their charges, and it is in a class
in which solutions are counted if and only if both solutions have trivial torus ends and the right
charges.

## Main results

* `FurtherProofs.PropertyP.IsLongNeck.charge_gluedForm`: the charge.
* `FurtherProofs.PropertyP.SliceTerm.IsQuietSystem.energyDensity_eq_zero`: the limits are flat.
* `FurtherProofs.PropertyP.TwistedHalf.IsDataUnion.inClass_gluedForm_iff`: the class.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section General

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] [SigmaCompactSpace L]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R] [MeasurableSpace R]
  [BorelSpace R] [SigmaCompactSpace R]
  {G : Type*} [Group G] [MulAction G M] [MulAction G L] [MulAction G R] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 4)) ∞ e univ}
  {e' : Fin 4 → (x : L) → TangentSpace I x}
  {he' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 4)) ∞ e' univ}
  {e'' : Fin 4 → (x : R) → TangentSpace I x}
  {he'' : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 4)) ∞ e'' univ}
  {i : OpenPartialHomeomorph L M} {k : OpenPartialHomeomorph R M} {s : L → ℝ} {s' : R → ℝ}
  {σ : M → ℝ} {r T : ℝ} {A : Fin 4 → M → ℍ[ℝ]} {x a : Fin 4 → L → ℍ[ℝ]} {y b : Fin 4 → R → ℍ[ℝ]}

omit [I.Boundaryless] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L] in
/-- The energy does not change before the end, and is that of the limit far out. -/
private theorem energyDensity_truncate (hs : Continuous s) {z : L} :
    (s z < r → energyDensity he' (truncate s r x a) z = energyDensity he' a z) ∧
      (r + 1 < s z → energyDensity he' (truncate s r x a) z = energyDensity he' x z) := by
  refine ⟨fun hz => ?_, fun hz => ?_⟩
  · have h1 : ∀ l, truncate s r x a l =ᶠ[𝓝 z] a l := fun l => by
      filter_upwards [(isOpen_lt hs continuous_const).mem_nhds hz] with w hw
        using truncate_eq_left x a (le_of_lt hw) l
    simp only [energyDensity, curvature_congr he' h1]
  · have h1 : ∀ l, truncate s r x a l =ᶠ[𝓝 z] x l := fun l => by
      filter_upwards [(isOpen_lt continuous_const hs).mem_nhds hz] with w hw
        using truncate_eq_right x a (le_of_lt hw) l
    simp only [energyDensity, curvature_congr he' h1]

/-- **The charge of a connection** which is replaced by its flat limit far out. -/
theorem HasEndLimit.charge_truncate [T2Space L] {P : Perturbation (I := I) e' q} {τ : L → ℝ}
    (h : HasEndLimit he' P s a x) (hτ : IsExhaustion e' τ) (hs : IsNeckTimeFunction G e' s)
    (ha : IsConnection I q a) (hE : Integrable (energyDensity he' a) (frameVolume e'))
    (hx0 : ∀ z, 1 < s z → energyDensity he' x z = 0) (hr : 0 < r)
    (hc : IsCompact {z | r ≤ s z ∧ s z ≤ r + 1}) :
    Integrable (chargeDensity he' (truncate s r x a)) (frameVolume e') ∧
      charge he' (truncate s r x a) = charge he' a := by
  have := isLocallyFiniteMeasure_frameVolume he'
  have hsc := hs.contMDiff.continuous
  have h1 := isConnection_truncate hs h.isConnection ha r
  have h2 : Integrable (energyDensity he' (truncate s r x a)) (frameVolume e') := by
    have h3 : IntegrableOn (energyDensity he' (truncate s r x a)) {z | s z < r} (frameVolume e') :=
      hE.integrableOn.congr_fun (fun z hz => ((energyDensity_truncate hsc).1 hz).symm)
        (isOpen_lt hsc continuous_const).measurableSet
    have h4 : IntegrableOn (energyDensity he' (truncate s r x a)) {z | r ≤ s z ∧ s z ≤ r + 1}
        (frameVolume e') := h1.continuous_energyDensity.continuousOn.integrableOn_compact hc
    have h5 : IntegrableOn (energyDensity he' (truncate s r x a)) {z | r + 1 < s z}
        (frameVolume e') := integrableOn_zero.congr_fun (fun z (hz : r + 1 < s z) => by
      rw [(energyDensity_truncate hsc).2 hz, hx0 z (by linarith)])
        (isOpen_lt continuous_const hsc).measurableSet
    rw [← integrableOn_univ]
    refine ((h3.union h4).union h5).mono_set fun z _ => ?_
    rcases lt_or_ge (s z) r with hz | hz
    · exact .inl (.inl hz)
    · exact (le_or_gt (s z) (r + 1)).imp (fun h => .inr ⟨hz, h⟩) id
  have h3 : IsNear e' (truncate s r x a) a := by
    obtain ⟨m, hm⟩ := h.exists_norm_le
    have h4 : ∀ z, ‖{z | r ≤ s z}.indicator (toForm (a - x)) z‖ ≤
        ‖{z | 0 < s z}.indicator (toForm (a - x)) z‖ := fun z => by
      refine norm_indicator_le_of_subset (fun w (hw : r ≤ s w) => hr.trans_le hw) _ _
    have h5 : Continuous (toForm (truncate s r x a - a)) := (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun l => (h1 l).1.continuous.sub (ha l).1.continuous)
    refine ⟨h.memLp.of_le h5.aestronglyMeasurable (ae_of_all _ fun z =>
      (norm_toForm_truncate_sub_le x a r z).trans (h4 z)), m, fun z =>
        (norm_toForm_truncate_sub_le x a r z).trans ((h4 z).trans ?_)⟩
    by_cases hz : 0 < s z
    · rw [indicator_of_mem (by exact hz)]
      exact hm z hz
    · rw [indicator_of_notMem (by exact hz), norm_zero]
      exact m.coe_nonneg
  exact ⟨h2.mono' h1.continuous_chargeDensity.aestronglyMeasurable
    (ae_of_all _ fun z => abs_chargeDensity_le he' _ z), h3.charge_eq hτ h1 ha h2 hE⟩

/-- The charge before the middle of the neck. -/
private theorem IsNeckHalf.setIntegral_chargeDensity (h : IsNeckHalf G e' e i s σ T) (hT : 0 < T)
    (hs : Continuous s) (hσ : Measurable σ) (hA : IsConnection I q A)
    (hAa : ∀ z, s z < 3 / 2 * T → ∀ l, A l (i z) = a l z)
    (ha : ∀ z, T ≤ s z → chargeDensity he' a z = 0)
    (hi : Integrable (chargeDensity he' a) (frameVolume e')) {K : Set ℝ} (hK : MeasurableSet K)
    (hTK : Iio T ⊆ K) (hKT : K ⊆ Iic T) :
    IntegrableOn (chargeDensity he A) {y | σ y + T ∈ K} (frameVolume e) ∧
      ∫ y in {y | σ y + T ∈ K}, chargeDensity he A y ∂frameVolume e =
        ∫ z, chargeDensity he' a z ∂frameVolume e' := by
  obtain ⟨h1, h2⟩ := h.map_restrict (e := e) (e' := e') hσ hK
    (hKT.trans fun t (ht : t ≤ T) => show t < 2 * T by linarith)
  have h3 : ∀ z ∈ s ⁻¹' K, chargeDensity he A (i z) = chargeDensity he' a z := fun z hz => by
    simp only [chargeDensity, curvature_eq_of_identification (he := he) (he' := he')
      h.identification (isOpen_lt hs continuous_const) (fun z (hz : s z < 3 / 2 * T) => by
        rw [h.source_eq]
        exact hz.trans (by linarith)) (fun l => (hA l).1) hAa
          (lt_of_le_of_lt (hKT hz) (by linarith) : s z < 3 / 2 * T)]
  have h4 := (hA.continuous_chargeDensity (he := he)).aestronglyMeasurable
    (μ := ((frameVolume e').restrict (s ⁻¹' K)).map i)
  rw [IntegrableOn, ← h2, integrable_map_measure h4 h1, integral_map h1 h4,
    setIntegral_congr_fun (hs.measurable hK) h3]
  exact ⟨hi.integrableOn.congr_fun (fun z hz => (h3 z hz).symm) (hs.measurable hK),
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ha z (not_lt.1 fun h3 =>
      hz (hTK h3))⟩

/-- **The charge of a glued connection** is the sum of the charges, if the limits on the neck are
flat. -/
theorem IsLongNeck.charge_gluedForm [T2Space L] [T2Space R]
    (h : IsLongNeck G e' e'' e i k s s' σ T) {P₁ : Perturbation (I := I) e' q}
    {P₂ : Perturbation (I := I) e'' q} (hax : HasEndLimit he' P₁ s a x)
    (hby : HasEndLimit he'' P₂ s' b y) (ha : IsConnection I q a) (hb : IsConnection I q b)
    (hEa : Integrable (energyDensity he' a) (frameVolume e'))
    (hEb : Integrable (energyDensity he'' b) (frameVolume e''))
    (hx0 : ∀ z, 1 < s z → energyDensity he' x z = 0)
    (hy0 : ∀ z, 1 < s' z → energyDensity he'' y z = 0) {τ : L → ℝ} {τ' : R → ℝ}
    (hτ : IsExhaustion e' τ) (hτ' : IsExhaustion e'' τ') (hr : 0 < r) (hrT : 2 * (r + 1) ≤ T)
    (hc : IsCompact {z | r ≤ s z ∧ s z ≤ r + 1}) (hc' : IsCompact {z | r ≤ s' z ∧ s' z ≤ r + 1})
    (hxy : ∀ l z, |σ z| + 1 ≤ T → x l (i.symm z) = y l (k.symm z)) :
    charge he (gluedForm i k s s' σ r x a y b) = charge he' a + charge he'' b := by
  have hA := h.isConnection_gluedForm hr.le hrT hxy hax.isConnection ha hby.isConnection hb
  obtain ⟨h1, h2⟩ := hax.charge_truncate hτ h.time_left ha hEa hx0 hr hc
  obtain ⟨h3, h4⟩ := hby.charge_truncate hτ' h.time_right hb hEb hy0 hr hc'
  have hσ := h.time.contMDiff.continuous.measurable
  have h5 : ∀ z, T ≤ s z → chargeDensity he' (truncate s r x a) z = 0 := fun z hz => by
    have h6 := abs_chargeDensity_le he' (truncate s r x a) z
    rw [(energyDensity_truncate h.time_left.contMDiff.continuous).2 (by linarith),
      hx0 z (by linarith)] at h6
    exact abs_nonpos_iff.1 h6
  have h6 : ∀ z, T ≤ s' z → chargeDensity he'' (truncate s' r y b) z = 0 := fun z hz => by
    have h6 := abs_chargeDensity_le he'' (truncate s' r y b) z
    rw [(energyDensity_truncate h.time_right.contMDiff.continuous).2 (by linarith),
      hy0 z (by linarith)] at h6
    exact abs_nonpos_iff.1 h6
  obtain ⟨h7, h8⟩ := h.left.setIntegral_chargeDensity (he := he) (he' := he') (by linarith)
    h.time_left.contMDiff.continuous hσ hA (fun z hz l => h.gluedForm_left hr.le hrT hxy hz l) h5 h1
      measurableSet_Iic Iio_subset_Iic_self subset_rfl
  obtain ⟨h9, h10⟩ := h.right.setIntegral_chargeDensity (he := he) (he' := he'') (by linarith)
    h.time_right.contMDiff.continuous hσ.neg hA
      (fun z hz l => h.gluedForm_right hr.le hrT hxy hz l) h6 h3 measurableSet_Iio subset_rfl
        Iio_subset_Iic_self
  have h11 : {y | σ y + T ∈ Iic T}ᶜ = {y | -σ y + T ∈ Iio T} := by
    ext y
    simp only [mem_compl_iff, mem_ofPred_eq, mem_Iic, mem_Iio, not_le]
    constructor <;> intro h <;> linarith
  rw [← h2, ← h4, charge, charge, charge, ← mul_add, ← h8, ← h10, ← h11]
  refine congrArg _ (integral_add_compl ((hσ.add_const T) measurableSet_Iic) ?_).symm
  rw [← integrableOn_univ, ← union_compl_self {y | σ y + T ∈ Iic T}, h11]
  exact h7.union h9

end General

section Flat

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ} {Q : N → Matrix (Fin 4) (Fin 4) ℝ}
  {j : OpenPartialHomeomorph (ℝ × N) M} {S : SliceTerm hf q} {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]}

/-- Forms on a product end which do not depend on the time are flat if they are flat on the
slices. -/
theorem SliceTerm.IsQuietSystem.energyDensity_eq_zero (hS : S.IsQuietSystem x)
    (h : IsProductEnd G f e τ Q j) (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist f q) {k : κ}
    {w : N → ℍ[ℝ]} (hw : w ∈ gaugeGroup J q) {X : Fin 4 → M → ℍ[ℝ]} (hX : IsConnection I q X)
    (hXx : ∀ t, 1 ≤ t → IsConstantAt Q j X (gaugeTransform f w (x k)) t) {z : M} (hz : 1 < τ z) :
    energyDensity he X z = 0 := by
  obtain ⟨y, hy⟩ := h.exists_eq (one_pos.trans hz)
  have h1 := curvature_productForm_of_isConstantAt hf
    (fun i => (((hS.isCritical k).1.gaugeTransform ht hf hw) i).1) hXx hz y
  have h2 : ∀ i : Fin 3, curvature hf (gaugeTransform f w (x k)) (i + 1) (i + 2) y = 0 :=
    fun i => by
      have h3 := (hS.isCritical k).2 i y
      rw [hS.toFun_eq_zero, Pi.zero_apply, Pi.zero_apply, add_zero] at h3
      rw [curvature_gaugeTransform hf hw.1 (ne_zero_of_mem_gaugeGroup hw)
        (fun i => ((hS.isCritical k).1 i).1), h3, mul_zero, zero_mul]
  rw [← hy, ← h.energyDensity_productForm hf he (p := (τ z, y)) (one_pos.trans hz)
    fun i => (hX i).1.mdifferentiable (by simp) _]
  simp [energyDensity, h1, h2]

end Flat

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f f' : Fin 3 → (y : N) → TangentSpace J y} {Q Q' : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}

/-- The part of a half between two times of the neck is compact. -/
private theorem TwistedHalf.isCompact_slab (L : TwistedHalf f Q c) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    IsCompact {z | r ≤ L.neckTime z ∧ L.neckTime z ≤ t} := by
  refine (L.isCompact_le t).of_isClosed_subset ((isClosed_le continuous_const
    L.continuous_neckTime).inter (isClosed_le L.continuous_neckTime continuous_const))
      fun z ⟨h1, h2⟩ => ⟨?_, h2⟩
  rw [L.time_eq_of_neckTime z (hr.trans_le h1)]
  linarith

variable {κ : Type} [Fintype κ] {L : TwistedHalf f Q c} {R : TwistedHalf f' Q' c}
  [MeasurableSpace L.toPiece] [BorelSpace L.toPiece] [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {P₁ : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {P₂ : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {σ : X → ℝ}
  {T : ℝ} {P : Perturbation (I := 𝓡 4) X.frame pairTwist} {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
  {C₁ : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι₁ κ ℂ}
  {C₂ : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι₂ κ ℂ}
  {C : Insertions X.frame (Fin 2 → ℤˣ) (ι₁ ⊕ ι₂) κ ℂ} {x a : Fin 4 → L.toPiece → ℍ[ℝ]}
  {p : ι₁ → L.toPiece} {y b : Fin 4 → R.toPiece → ℍ[ℝ]} {p' : ι₂ → R.toPiece}
  {A₀ : Fin 4 → X → ℍ[ℝ]}

/-- **The class of a glued connection** contains it if and only if the connections on the halves
have trivial torus ends and the right charges. -/
theorem TwistedHalf.IsDataUnion.inClass_gluedForm_iff
    (h : L.IsDataUnion R X i k σ T P₁ P₂ P C₁ C₂ C)
    (ha : IsRegularToward L.toPiece.isLocalFrameOn P₁ C₁ L.neckTime x a p)
    (hb : IsRegularToward R.toPiece.isLocalFrameOn P₂ C₂ R.neckTime y b p')
    (hx0 : ∀ z, 1 < L.neckTime z → energyDensity L.toPiece.isLocalFrameOn x z = 0)
    (hy0 : ∀ z, 1 < R.neckTime z → energyDensity R.toPiece.isLocalFrameOn y z = 0)
    (hxy : ∀ m t t' z, 1 ≤ t → 1 ≤ t' → x m (L.neck (t, z)) = y m (R.neck (t', z))) {r : ℝ}
    (hr : 0 < r) (hrT : 2 * (r + 1) ≤ T) (hA₀ : IsTrivialFarOut X A₀) (hX : X.IsConnected) :
    InClass X.frame pairTwist A₀ (gluedForm i k L.neckTime R.neckTime σ r x a y b) ↔
      HasTrivialEnds L.toPiece.frame pairTwist L.time a ∧
        HasTrivialEnds R.toPiece.frame pairTwist R.time b ∧
          charge L.toPiece.isLocalFrameOn a + charge R.toPiece.isLocalFrameOn b =
            charge X.isLocalFrameOn A₀ := by
  have hl := h.isLongNeck
  have hT : 0 < T := by linarith
  have hxy' := fun m z => h.symm_eq_symm (hxy m) (z := z)
  have hB := hl.isConnection_gluedForm hr.le hrT hxy' ha.hasEndLimit.isConnection
    ha.isSolution.isConnection hb.hasEndLimit.isConnection hb.isSolution.isConnection
  have hBL : ∀ z, L.neckTime z ≤ r → ∀ m,
      gluedForm i k L.neckTime R.neckTime σ r x a y b m (i z) = a m z := fun z hz m => by
    rw [hl.gluedForm_left hr.le hrT hxy' (by linarith), truncate_eq_left _ _ hz]
  have hBR : ∀ z, R.neckTime z ≤ r → ∀ m,
      gluedForm i k L.neckTime R.neckTime σ r x a y b m (k z) = b m z := fun z hz m => by
    rw [hl.gluedForm_right hr.le hrT hxy' (by linarith), truncate_eq_left _ _ hz]
  have hc : IsCompact {z | |σ z| ≤ T} := by
    have hXc : Continuous X.time := X.isEndSystem.contMDiff.continuous
    obtain ⟨u₁, h1⟩ := hl.left.exists_le L.continuous_neckTime hT hXc L.isCompact_le 0
    obtain ⟨u₂, h2⟩ := hl.right.exists_le R.continuous_neckTime hT hXc R.isCompact_le 0
    refine (X.isEndSystem.isCompact_le (max u₁ u₂)).of_isClosed_subset
      (isClosed_le hl.time.contMDiff.continuous.abs continuous_const) fun z (hz : |σ z| ≤ T) => ?_
    rcases hl.exists_apply_eq hT z with ⟨w, -, hwT, rfl⟩ | ⟨w, -, hwT, rfl⟩
    · refine (h1 w (not_lt.1 fun hw => ?_) hwT).trans (le_max_left _ _)
      have h3 := hl.left.apply_eq w (by linarith)
      rw [L.neckTime_eq_of_time w hw] at h3
      linarith [(abs_le.1 hz).1]
    · refine (h2 w (not_lt.1 fun hw => ?_) hwT).trans (le_max_right _ _)
      have h3 := hl.right.apply_eq w (by linarith)
      rw [R.neckTime_eq_of_time w hw] at h3
      linarith [(abs_le.1 hz).2]
  have hE := hl.integrable_energyDensity (he := X.isLocalFrameOn)
    (he' := L.toPiece.isLocalFrameOn) (he'' := R.toPiece.isLocalFrameOn) hT hc hB
      ha.isSolution.integrable hb.isSolution.integrable (fun z hz => hBL z (by linarith))
        fun z hz => hBR z (by linarith)
  obtain ⟨K₁, h1⟩ := ha.exists_norm_truncate_le hr
  obtain ⟨K₂, h2⟩ := hb.exists_norm_truncate_le hr
  rw [hA₀.inClass_iff hX hB ⟨max K₁ K₂, norm_gluedForm_le (fun m z => (h1 m z).trans
      (le_max_left _ _)) fun m z => (h2 m z).trans (le_max_right _ _)⟩ hE,
    hasTrivialEnds_iff hl (by linarith) (fun z hz => hBL z (by
      rw [L.neckTime_eq_of_time z hz]
      linarith)) (fun z hz => hBR z (by
        rw [R.neckTime_eq_of_time z hz]
        linarith)), and_assoc,
    hl.charge_gluedForm ha.hasEndLimit hb.hasEndLimit ha.isSolution.isConnection
      hb.isSolution.isConnection ha.isSolution.integrable hb.isSolution.integrable hx0 hy0
      L.isExhaustion R.isExhaustion hr hrT (L.isCompact_slab hr _) (R.isCompact_slab hr _) hxy']

end FurtherProofs.PropertyP
