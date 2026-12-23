/-
The energy of connections if a closed manifold is pinched off.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.SmallBall
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.LimitEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CarryIsometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IsometryIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Charge
import Canon.Lemmas.FurtherProofs.InstantonKnot.ShortArcs.Pinch

/-!
# The energy if a closed manifold is pinched off

A closed four-manifold without small neighbourhoods of a point lies in a manifold with ends.  Then
anti-self-dual connections have there nearly the charge of the closed manifold.  If their energy is
not larger, then little is left for the rest.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_forall_le_charge`: the charge.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.eventually_lintegral_le`: the energy of the
  rest.
-/

open scoped Manifold ContDiff Quaternion Topology Real NNReal
open Set Filter Manifold MeasureTheory Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A : M → FormSpace}

/-- The energy density for another metric, as a density for the first one. -/
theorem det_mul_energyDensity (G : T.Stretch) (hA : F.IsConnection A) (x : M) :
    (G.toFun x).det⁻¹ * (F.stretch G).energyDensity (G.components A) x = (G.toFun x).det⁻¹ *
      ∑ m, ‖(F.stretch G).selfDualCurvature (G.components A) m x‖ ^ 2 +
        2 * F.chargeDensity A x := by
  have h1 := (G.det_pos x).ne'
  rw [energyDensity_eq, F.chargeDensity_stretch G (hA.1.isSmoothAt x)]
  field_simp

variable [I.Boundaryless]

/-- The energy density for another metric, as a density for the first one, is continuous. -/
theorem continuous_det_mul_energyDensity (G : T.Stretch) (hA : F.IsConnection A) : Continuous
    fun x => (G.toFun x).det⁻¹ * (F.stretch G).energyDensity (G.components A) x :=
  (G.continuous_det.inv₀ fun x => (G.det_pos x).ne').mul
    (continuous_energyDensity ((F.isConnection_components G).2 hA))

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [SigmaCompactSpace M]

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [MeasurableSpace E₀] [BorelSpace E₀] {H₀ : Type*} [TopologicalSpace H₀]
  {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless] {X : Type*} [TopologicalSpace X]
  [ChartedSpace H₀ X] [IsManifold I₀ ∞ X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
  [T2Space X] {T₀ : MetricFrame I₀ X 4} {F₀ : QuaternionBundle T₀} {ι : Type*} {l : Filter ι}
  {G : ι → T.Stretch} {k : T₀.Index} {p : T₀.piece k} {e : ι → OpenPartialHomeomorph X M}

/-- **The part which is pinched off** has nearly the charge of the closed manifold. -/
theorem exists_forall_le_charge (hE : finrank ℝ E₀ = 4)
    (hp : PropertyP.HasOuterExtension I₀ (1 : TrivialGroup (T₀.piece k) → ℍ[ℝ]) p)
    (h0 : ∫ x, F₀.chargeDensity 0 x ∂T₀.volume < 2 * π ^ 2)
    (hi : ∀ i, ∃ (c : ℝ) (C : T₀.Stretch), (∀ x, C.toFun x = c • 1) ∧
      (T₀.stretch C).IsIsometry (T.stretch (G i)) (e i))
    (hc : ∀ i, ∃ U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, U x (p * q) = U x p * U x q) ∧
      F₀.IsCovered F.toMetricBundle (e i) U)
    (he : ∀ V ∈ 𝓝 (p : X), ∀ᶠ i in l, Vᶜ ⊆ (e i).source) {ε : ℝ} (hε : 0 < ε) :
    ∃ W₀ ∈ 𝓝 (p : X), ∀ᶠ i in l, ∀ A, F.IsConnection A → (∀ x ∈ (e i).target, ∀ m : Fin 3,
      (F.stretch (G i)).selfDualCurvature ((G i).components A) m x = 0) →
        ∃ U, IsOpen U ∧ U ⊆ (e i).target ∧ U ⊆ e i '' W₀ᶜ ∧
          ∫ x, F₀.chargeDensity 0 x ∂T₀.volume - ε ≤ ∫ x in U, F.chargeDensity A x ∂T.volume := by
  obtain ⟨W₀, hW₀, hW⟩ := exists_forall_le_integral_chargeDensity_compl (F := F₀)
    hE hp h0 univ_mem hε
  refine ⟨W₀, hW₀, ?_⟩
  filter_upwards [he _ (interior_mem_nhds.2 hW₀)] with i hWe A hA hsol
  set A' := (G i).components A
  obtain ⟨c, C, hC, hj⟩ := hi i
  obtain ⟨V, hV, hVe⟩ := hc i
  obtain ⟨B', hB', hBA⟩ := exists_isConnection_curvature (F := F.stretch (G i))
    (F' := F₀.stretch C) hj hV hVe ((F.isConnection_components (G i)).2 hA)
      isOpen_interior.isClosed_compl hWe
  have hsrc {x : X} (hx : x ∉ W₀) : x ∈ (e i).source := hWe fun h => hx (interior_subset h)
  have hturn {x : X} (hx : x ∉ W₀) : ∃ R ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ, ∀ a m,
      (F₀.stretch C).curvature B' a m x = (V x).symm (∑ k, ∑ l, (R a k * R m l) •
        (F.stretch (G i)).curvature A' k l (e i x)) := by
    obtain ⟨R, hR, hR'⟩ := hj.exists_turn x (hsrc hx)
    exact ⟨R, hR, hBA x (fun h => hx (interior_subset h)) R hR'⟩
  set B := C.inv.components B'
  have hBB' : C.components B = B' := C.components_components_inv B'
  have hB : F₀.IsConnection B := (F₀.isConnection_components C).1 (hBB'.symm ▸ hB')
  obtain ⟨Z, hZ, hWZ, -, hZq⟩ := hW B hB fun x hx m => by
    obtain ⟨R, hR, h1⟩ := hturn hx
    have h2 := sum_norm_selfDualCurvature_sq_eq_of_curvature hR h1
    simp only [hsol _ ((e i).map_source (hsrc hx)), norm_zero, zero_pow two_ne_zero,
      Finset.sum_const_zero] at h2
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 m (Finset.mem_univ m)
    have h6 (a m : Fin 4) : (F₀.stretch C).curvature B' a m x = c ^ 2 • F₀.curvature B a m x := by
      rw [← hBB', F₀.curvature_stretch C (hB.1.isSmoothAt x), hC]
      simp [PropertyP.rotated, Matrix.one_apply, sq]
    have h7 : c ≠ 0 := by
      rintro rfl
      have := C.det_pos x
      simp [hC] at this
    have h8 : (F₀.stretch C).selfDualCurvature B' m x = c ^ 2 • F₀.selfDualCurvature B m x := by
      simp only [selfDualCurvature, PropertyP.selfDual, h6, smul_add]
    rw [h8] at h5
    simpa [h7] using h5
  have hZe : Zᶜ ⊆ (e i).source := fun x hx => hsrc fun h => hx (hWZ h)
  have hU := (e i).isOpen_image_of_subset_source hZ.isOpen_compl hZe
  refine ⟨e i '' Zᶜ, hU, image_subset_iff.2 fun x hx => (e i).map_source (hZe hx),
    image_mono (compl_subset_compl.2 hWZ), hZq.trans_eq ?_⟩
  rw [← setIntegral_chargeDensity_stretch C hB hZ.measurableSet.compl, hBB',
    ← setIntegral_chargeDensity_stretch (G i) hA hU.measurableSet, hj.setIntegral_image hZe]
  refine setIntegral_congr_fun hZ.measurableSet.compl fun x hx => ?_
  obtain ⟨R, hR, h1⟩ := hturn fun h => hx (hWZ h)
  exact chargeDensity_eq_of_curvature hR h1

variable [T2Space M]

/-- **The energy for another metric** is bounded by the charge and by the self-dual curvature. -/
theorem setIntegral_energyDensity_le {G : T.Stretch} (hA : F.IsConnection A) {K P Z : Set M}
    (hK : IsCompact K) (hP : MeasurableSet P) (hPK : P ⊆ K) (hZP : Z ⊆ P) {δ : ℝ}
    (hδ : ∫ x in P, ∑ m : Fin 3, ‖(F.stretch G).selfDualCurvature (G.components A) m x‖ ^ 2
      ∂(T.stretch G).volume ≤ δ) :
    ∫ x in Z, (G.toFun x).det⁻¹ * (F.stretch G).energyDensity (G.components A) x ∂T.volume ≤
      δ + 2 * ∫ x in Z, F.chargeDensity A x ∂T.volume := by
  set g : M → ℝ := fun x => (G.toFun x).det⁻¹ * (F.stretch G).energyDensity (G.components A) x
  have hgc : Continuous g := continuous_det_mul_energyDensity G hA
  have hcc := (continuous_chargeDensity hA).const_mul 2
  have hf : Continuous fun x => g x - 2 * F.chargeDensity A x := hgc.sub hcc
  have hgs (x : M) : g x - 2 * F.chargeDensity A x = (G.toFun x).det⁻¹ *
      ∑ m, ‖(F.stretch G).selfDualCurvature (G.components A) m x‖ ^ 2 := by
    rw [sub_eq_iff_eq_add]
    exact det_mul_energyDensity G hA x
  have hi {f : M → ℝ} (hf : Continuous f) : IntegrableOn f P T.volume :=
    (hf.continuousOn.integrableOn_compact hK).mono_set hPK
  have h1 : ∫ x in P, (g x - 2 * F.chargeDensity A x) ∂T.volume ≤ δ := by
    refine le_trans (le_of_eq ?_) hδ
    have hm : Measurable fun x => ENNReal.ofReal (G.toFun x).det⁻¹ :=
      G.continuous_det.measurable.inv.ennreal_ofReal
    rw [G.volume_stretch, setIntegral_withDensity_eq_setIntegral_toReal_smul hm
      (.of_forall fun _ => ENNReal.ofReal_lt_top) _ hP]
    refine setIntegral_congr_fun hP fun x _ => ?_
    simp only [hgs, smul_eq_mul, ENNReal.toReal_ofReal (inv_pos.2 (G.det_pos x)).le]
  have h3 := (setIntegral_mono_set (hi hf) (.of_forall fun x => by
    simp only [hgs, Pi.zero_apply]
    exact mul_nonneg (inv_nonneg.2 (G.det_pos x).le)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) hZP.eventuallyLE).trans h1
  rw [integral_sub ((hi hgc).mono_set hZP) ((hi hcc).mono_set hZP), integral_const_mul] at h3
  linarith

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

omit [SigmaCompactSpace M] in
/-- **The curvature in the direction of the time** on all of the ends is bounded by that up to late
times. -/
theorem Ends.setLIntegral_curvature_le (W : F.Ends N ε) (hA : F.IsConnection A) {Z : Set M} {η : ℝ}
    (h : ∀ᶠ R in atTop, ∫ x in {x | W.time x ≤ R} ∩ Z,
      ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume ≤ η) :
    ∫⁻ x in Z, ENNReal.ofReal (∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2) ∂T.volume ≤
      ENNReal.ofReal η := by
  set f : M → ℝ := fun x => ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2
  have hf0 (x : M) : 0 ≤ f x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hf : Measurable f := Finset.measurable_sum _ fun i _ =>
    (((PiLp.continuous_apply 2 _ i.succ).comp_stronglyMeasurable
      ((PiLp.continuous_apply 2 _ 0).comp_stronglyMeasurable
        (isSmooth_curvatureForm hA.1).stronglyMeasurable)).norm.measurable).pow_const 2
  have hfi (R : ℝ) : IntegrableOn f ({x | W.time x ≤ R} ∩ Z) T.volume := by
    refine IntegrableOn.mono_set (Integrable.mono'
      ((continuous_energyDensity hA).continuousOn.integrableOn_compact
        (W.isEndSystem.isCompact_le R)) hf.aestronglyMeasurable (.of_forall fun x => ?_))
          inter_subset_left
    rw [Real.norm_of_nonneg (hf0 x)]
    exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_right (sq_nonneg _)
  have h1 : Z = ⋃ n : ℕ, {x | W.time x ≤ n} ∩ Z := by
    rw [← iUnion_inter, eq_comm, inter_eq_right]
    exact fun x _ => mem_iUnion.2 (exists_nat_ge (W.time x))
  have h2 : Monotone fun n : ℕ => {x | W.time x ≤ n} ∩ Z := fun m n hmn =>
    inter_subset_inter_left _ fun x (hx : W.time x ≤ m) => hx.trans (Nat.cast_le.2 hmn)
  rw [h1, setLIntegral_iUnion_of_directed _ h2.directed_le]
  refine iSup_le fun n => ?_
  obtain ⟨R, hR, hnR⟩ := (h.and (eventually_ge_atTop (n : ℝ))).exists
  have h3 : {x | W.time x ≤ n} ⊆ {x | W.time x ≤ R} := fun x hx => hx.trans hnR
  refine (lintegral_mono_set (inter_subset_inter_left _ h3)).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal (hfi R) (.of_forall hf0)]
  exact ENNReal.ofReal_le_ofReal hR

/-- **The closed manifold takes the energy.**  Let `Z` contain the ends, and let a connection be
anti-self-dual on the part which is pinched off and nearly so on the rest of the complement of `Z`,
up to a set `B` with nearly no negative charge.  If its energy is at most that of the closed
manifold, then it has little energy on the ends and on the compact set `K`, which is not pinched
off. -/
theorem Ends.eventually_lintegral_le (W : F.Ends N ε) (hE : finrank ℝ E₀ = 4)
    (hp : PropertyP.HasOuterExtension I₀ (1 : TrivialGroup (T₀.piece k) → ℍ[ℝ]) p)
    (h0 : ∫ x, F₀.chargeDensity 0 x ∂T₀.volume < 2 * π ^ 2)
    (hi : ∀ i, ∃ (c : ℝ) (C : T₀.Stretch), (∀ x, C.toFun x = c • 1) ∧
      (T₀.stretch C).IsIsometry (T.stretch (G i)) (e i))
    (hc : ∀ i, ∃ U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, U x (p * q) = U x p * U x q) ∧
      F₀.IsCovered F.toMetricBundle (e i) U)
    (he : ∀ V ∈ 𝓝 (p : X), ∀ᶠ i in l, Vᶜ ⊆ (e i).source) {Z : Set M} (hZ : IsOpen Z)
    (hWZ : ∀ x, 0 < W.time x → x ∈ Z) {B : ι → Set M} (hB : ∀ i, MeasurableSet (B i))
    (hBZ : ∀ i, Disjoint (B i) Z) (heB : ∀ i, Disjoint (e i).target (Z ∪ B i)) {δ : ι → ℝ}
    (hδ : Tendsto δ l (𝓝 0)) {K : Set M} (hK : IsCompact K) (hKe : IsUnpinched l G (p : X) e K)
    (hKB : ∀ i, Disjoint K (B i)) {η : ℝ≥0} (hη : 0 < η) :
    ∀ᶠ i in l, ∀ A, F.IsConnection A → (∀ x ∈ (e i).target, ∀ m : Fin 3,
      (F.stretch (G i)).selfDualCurvature ((G i).components A) m x = 0) →
      (∀ x ∈ K ∩ Z, ∀ m, F.selfDualCurvature A m x = 0) →
      -δ i ≤ ∫ x in B i, F.chargeDensity A x ∂T.volume →
      ∫ x in Zᶜ \ B i, ∑ m : Fin 3, ‖(F.stretch (G i)).selfDualCurvature
        ((G i).components A) m x‖ ^ 2 ∂(T.stretch (G i)).volume ≤ δ i →
      (∀ᶠ R in atTop, ∫ x in Zᶜ, F.chargeDensity A x ∂T.volume + ∫ x in {x | W.time x ≤ R} ∩ Z,
        ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume ≤
          ∫ x, F₀.chargeDensity 0 x ∂T₀.volume) →
        ∫⁻ x in {x | 0 < W.time x}, F.endDensity W.time A x ∂T.volume ≤ η ∧
          ∫⁻ x in K, ENNReal.ofReal (F.energyDensity A x) ∂T.volume ≤ η := by
  obtain ⟨b, hb⟩ := hKe.exists_distortion_le
  have hb0 : 0 < 20 * (|b| + 1) := by positivity
  set η' : ℝ := η / (20 * (|b| + 1))
  have hη' : 0 < η' := by positivity
  have hη4 : η' * (20 * (|b| + 1)) = η := div_mul_cancel₀ _ hb0.ne'
  obtain ⟨W₀, hW₀, hW⟩ := exists_forall_le_charge hE hp h0 hi hc he hη'
  filter_upwards [hW, hKe.eventually_disjoint hW₀, hb, hδ.eventually_le_const hη'] with
    i hi1 hi2 hi3 hi4 A hA hsol hsd hBδ hPδ hen
  obtain ⟨U, hU, hUe, hUW, hq⟩ := hi1 A hA hsol
  have hP : IsCompact Zᶜ := (W.isEndSystem.isCompact_le 0).of_isClosed_subset hZ.isClosed_compl
    fun x hx => not_lt.1 fun h => hx (hWZ x h)
  have hUP : U ⊆ Zᶜ \ B i := fun x hx =>
    ⟨fun h => (heB i).notMem_of_mem_left (hUe hx) (.inl h),
      fun h => (heB i).notMem_of_mem_left (hUe hx) (.inr h)⟩
  -- the energy for the other metric, as a density for the first one
  set g : M → ℝ := fun x =>
    ((G i).toFun x).det⁻¹ * (F.stretch (G i)).energyDensity ((G i).components A) x
  have hg0 (x : M) : 0 ≤ g x := mul_nonneg (inv_nonneg.2 ((G i).det_pos x).le)
    ((F.stretch (G i)).energyDensity_nonneg _ x)
  have hgc : Continuous g := continuous_det_mul_energyDensity (G i) hA
  have hint {f : M → ℝ} (hf : Continuous f) : IntegrableOn f Zᶜ T.volume :=
    hf.continuousOn.integrableOn_compact hP
  have hcc := hint (continuous_chargeDensity hA)
  have h2 : ∫ x in (Zᶜ \ B i) \ U, g x ∂T.volume ≤ _ := setIntegral_energyDensity_le hA hP
    (hP.measurableSet.diff (hB i)) sdiff_subset sdiff_subset hPδ
  have h3 : ∀ᶠ R in atTop, (∫ x in {x | W.time x ≤ R} ∩ Z,
      ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume) +
        (∫ x in (Zᶜ \ B i) \ U, g x ∂T.volume) / 2 ≤ 5 / 2 * η' := by
    filter_upwards [hen] with R hR
    rw [setIntegral_sdiff hU.measurableSet (hcc.mono_set sdiff_subset) hUP,
      setIntegral_sdiff (hB i) hcc fun x hx h => (hBZ i).notMem_of_mem_left hx h] at h2
    linarith
  have h4 : ∫⁻ x in Z, ENNReal.ofReal (∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2) ∂T.volume ≤
      (η / 4 : ℝ≥0) := by
    have h4 : 0 ≤ ∫ x in (Zᶜ \ B i) \ U, g x ∂T.volume := integral_nonneg hg0
    rw [← ENNReal.ofReal_coe_nnreal]
    refine (W.setLIntegral_curvature_le hA (η := 5 / 2 * η') ?_).trans
      (ENNReal.ofReal_le_ofReal ?_)
    · filter_upwards [h3] with R hR
      linarith
    · push_cast
      nlinarith [abs_nonneg b]
  constructor
  · refine (setLIntegral_congr_fun (isOpen_lt continuous_const
      W.isEndSystem.contMDiff.continuous).measurableSet fun x hx =>
        congrArg ENNReal.ofReal (if_pos hx)).trans_le ((lintegral_mono_set hWZ).trans (h4.trans ?_))
    exact ENNReal.coe_le_coe.2 (div_le_self η.2 (by norm_num))
  rw [← lintegral_inter_add_sdiff _ _ hZ.measurableSet]
  have h5 : ∫⁻ x in K ∩ Z, ENNReal.ofReal (F.energyDensity A x) ∂T.volume ≤ 3 * (η / 4 : ℝ≥0) := by
    refine le_trans (setLIntegral_mono' (hK.measurableSet.inter hZ.measurableSet) (g := fun x =>
      3 * ENNReal.ofReal (∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2)) fun x hx => ?_) ?_
    · simpa [endDensity, hsd x hx] using F.energyDensity_le (fun _ => 1) A x
    · rw [lintegral_const_mul' _ _ (by simp)]
      exact mul_le_mul_right ((lintegral_mono_set inter_subset_right).trans h4) _
  have h6 : ∫⁻ x in K \ Z, ENNReal.ofReal (F.energyDensity A x) ∂T.volume ≤ (η / 4 : ℝ≥0) := by
    obtain ⟨R, hR⟩ := h3.exists
    have h6 : ∫ x in (Zᶜ \ B i) \ U, |b| * g x ∂T.volume ≤ (η / 4 : ℝ≥0) := by
      have h6 : 0 ≤ ∫ x in {x | W.time x ≤ R} ∩ Z,
          ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume :=
        integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [integral_const_mul]
      push_cast
      nlinarith [abs_nonneg b]
    rw [← ENNReal.ofReal_coe_nnreal]
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal h6)
    rw [ofReal_integral_eq_lintegral_ofReal ((hint (hgc.const_mul |b|)).mono_set
      (sdiff_subset.trans sdiff_subset)) (.of_forall fun x => mul_nonneg (abs_nonneg b) (hg0 x))]
    refine (setLIntegral_mono_ae' (hK.measurableSet.diff hZ.measurableSet)
      (.of_forall fun x hx => ENNReal.ofReal_le_ofReal ?_)).trans
        (lintegral_mono_set fun x hx => ⟨⟨hx.2, (hKB i).notMem_of_mem_left hx.1⟩,
          fun h => hi2.notMem_of_mem_left hx.1 (hUW h)⟩)
    refine (F.energyDensity_le_distortion_mul (G i) (hA.1.isSmoothAt x)).trans ?_
    rw [← det_mul_energyDensity (G i) hA]
    exact mul_le_mul_of_nonneg_right ((hi3 x hx.1).trans (le_abs_self b)) (hg0 x)
  refine (add_le_add h5 h6).trans_eq ?_
  norm_cast
  ring

end FurtherProofs.InstantonKnot.QuaternionBundle
