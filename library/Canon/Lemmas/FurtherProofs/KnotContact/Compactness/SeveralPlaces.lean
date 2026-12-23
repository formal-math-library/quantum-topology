/-
The energies of the limits of curves, seen from places that move apart.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.UniformLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.Slices

/-!
# Energy in several places

A sequence of curves on the open half plane may converge to several curves, seen from places that
move apart.  The energies of these limits are together at most the limit of the energies.

## Main results

* `KnotContact.HalfMap.toComplex_move`: moved maps as functions of complex numbers.
* `KnotContact.Compactness.TendstoSmoothlyOn.contDiffOn`: smooth limits are smooth.
* `KnotContact.Compactness.IsFamily.sum_energy_le`: energy in several places.
-/

open Set Filter Topology MeasureTheory Metric Bornology UpperHalfPlane
open scoped ContDiff ENNReal MatrixGroups

noncomputable section

namespace KnotContact

/-- A Möbius transformation of the open half plane as a function of complex numbers. -/
def moebius (g : SL(2, ℝ)) (z : ℂ) : ℂ :=
  (g • ofComplex z : ℍ)

theorem moebius_coe (g : SL(2, ℝ)) (z : ℍ) : moebius g z = (g • z : ℍ) := by
  rw [moebius, ofComplex_apply]

theorem im_moebius_pos (g : SL(2, ℝ)) (z : ℂ) : 0 < (moebius g z).im :=
  (g • ofComplex z).im_pos

theorem moebius_moebius_inv (g : SL(2, ℝ)) {z : ℂ} (hz : 0 < z.im) :
    moebius g (moebius g⁻¹ z) = z := by
  lift z to ℍ using hz
  rw [moebius_coe, moebius_coe, smul_inv_smul]

theorem HalfMap.toComplex_move (g : SL(2, ℝ)) (s : ℝ) (u : HalfMap) :
    (u.move g s).toComplex = (fun z => scaleFibre s (u.toComplex z)) ∘ moebius g := by
  funext z
  simp only [HalfMap.toComplex, HalfMap.move, Function.comp_apply, moebius, ofComplex_apply]
  rfl

theorem differentiableOn_moebius (g : SL(2, ℝ)) :
    DifferentiableOn ℂ (moebius g) {z | 0 < z.im} := by
  have h1 : EqOn (moebius g) (fun z => (g 0 0 * z + g 0 1) / (g 1 0 * z + g 1 1)) {z | 0 < z.im} :=
    fun z hz => by
      rw [moebius, coe_specialLinearGroup_apply, ofComplex_apply_of_im_pos hz]
      simp
  refine DifferentiableOn.congr (fun z hz => ?_) h1
  refine DifferentiableAt.differentiableWithinAt (.div (by fun_prop) (by fun_prop) ?_)
  exact denom_ne_zero (g : GL (Fin 2) ℝ) ⟨z, hz⟩

namespace Compactness

/-- The energy of a moved map on `O` is the energy of the map on the image of `O`. -/
theorem Target.energy_toComplex_move {T : Target} (hT : ContDiffOn ℝ ∞ T.weight punctured)
    {u : HalfMap} (hu : ContDiffOn ℝ ∞ u.toComplex {z | 0 < z.im}) (hu' : ∀ z, u z ∈ punctured)
    (g : SL(2, ℝ)) {s : ℝ} (hs : 0 < s) {O : Set ℂ} (hO : IsOpen O) (hO' : O ⊆ {z | 0 < z.im}) :
    (T.scale s⁻¹).energy univ O (u.move g s).toComplex =
      T.energy univ ({z | 0 < z.im} ∩ moebius g⁻¹ ⁻¹' O) u.toComplex := by
  have hD : IsOpen ({z | 0 < z.im} ∩ moebius g⁻¹ ⁻¹' O) :=
    (differentiableOn_moebius g⁻¹).continuousOn.isOpen_inter_preimage isOpen_upperHalfPlaneSet hO
  have h1 : moebius g '' O = {z | 0 < z.im} ∩ moebius g⁻¹ ⁻¹' O := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨im_moebius_pos _ _, ?_⟩
      have := moebius_moebius_inv g⁻¹ (hO' hy)
      rw [inv_inv] at this
      rwa [mem_preimage, this]
    · exact fun hz => ⟨_, hz.2, moebius_moebius_inv g hz.1⟩
  have h2 : InjOn (moebius g) O := fun y hy z hz hyz => by
    have h3 := moebius_moebius_inv g⁻¹ (hO' hy)
    have h4 := moebius_moebius_inv g⁻¹ (hO' hz)
    rw [inv_inv] at h3 h4
    rw [← h3, ← h4, hyz]
  rw [HalfMap.toComplex_move]
  exact (Target.energy_comp (u := fun z => scaleFibre s (u.toComplex z)) (S := univ) (S' := univ)
    (((fibreScaling s).contDiff.comp_contDiffOn hu).mono fun z hz => hz.1.1) hD uniqueDiffOn_univ
    MeasurableSet.univ hO ((differentiableOn_moebius g).mono hO') (by rwa [inter_univ])
    (by rw [inter_univ, inter_univ, h1])).trans (Target.energy_scale
      (hT.differentiableOn (by simp)) uniqueDiffOn_univ MeasurableSet.univ hs hD fun z _ => hu' _)

/-- Transformations that move apart make the images of a compact set disjoint. -/
theorem eventually_pairwise_disjoint {α : Type*} [Finite α] {g : ℕ → α → SL(2, ℝ)}
    (hg : ∀ i j, i ≠ j → Tendsto (fun n => (g n i)⁻¹ * g n j) atTop (cocompact SL(2, ℝ)))
    {K : Set ℍ} (hK : IsCompact K) :
    ∀ᶠ n in atTop, Pairwise fun i j =>
      Disjoint {z : ℍ | (g n i)⁻¹ • z ∈ K} {z | (g n j)⁻¹ • z ∈ K} := by
  refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
  rcases eq_or_ne i j with rfl | hij
  · exact Eventually.of_forall fun n h => (h rfl).elim
  filter_upwards [(hg i j hij).eventually
    (ProperSMul.isCompact_setOfPred_inter_nonempty hK hK).compl_mem_cocompact] with n hn _
  refine disjoint_left.2 fun z hz hz' => hn ⟨(g n i)⁻¹ • z, ?_, hz⟩
  exact ⟨(g n j)⁻¹ • z, hz', by simp [mul_smul]⟩

variable {𝒯 : Set Target} {L : Set Phase} {T : ℕ → Target}

/-- A moved curve is a curve for the scaled target. -/
theorem IsFamily.isCurve_toComplex_move (h : IsFamily 𝒯) (hL : IsLagrangianCone L) {T : Target}
    (hT : T ∈ 𝒯) {u : HalfMap} (hu : IsCurve T.acs L univ {z | 0 < z.im} u.toComplex) (g : SL(2, ℝ))
    {s : ℝ} (hs : 0 < s) :
    IsCurve (T.scale s⁻¹).acs L univ {z | 0 < z.im} (u.move g s).toComplex := by
  rw [HalfMap.toComplex_move]
  exact (hu.scale uniqueDiffOn_univ hs fun x hx => hL.scale_mem x hx s hs).comp
    (h.apply_apply _ (h.scale_mem T hT _ (inv_pos.2 hs))) uniqueDiffOn_univ isOpen_upperHalfPlaneSet
    (differentiableOn_moebius g) (fun z _ => ⟨im_moebius_pos _ _, mem_univ _⟩) (by simp)

/-- A smooth limit of smooth maps is smooth. -/
theorem TendstoSmoothlyOn.contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {S D : Set E} {f : ℕ → E → F} {w : E → F} (h : TendstoSmoothlyOn S D f w) (hS : Convex ℝ S)
    (hS' : IsClosed S) (hu : UniqueDiffOn ℝ S) (hD : IsOpen D)
    (hf : ∀ x ∈ D ∩ S, ∃ r > 0, ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (f n) (ball x r ∩ S)) :
    ContDiffOn ℝ ∞ w (D ∩ S) := by
  obtain ⟨φ, w', hφ, hw', hlim⟩ := exists_subseq_tendstoSmoothlyOn hS hu (D := D) (f := f)
    fun x hx => by
      obtain ⟨r, hr, hfr⟩ := hf x hx
      obtain ⟨r', hr', hD'⟩ := Metric.isOpen_iff.1 (hD.inter isOpen_ball) x ⟨hx.1, mem_ball_self hr⟩
      have hsub : closedBall x (r' / 2) ⊆ D ∩ ball x r :=
        (closedBall_subset_ball (half_lt_self hr')).trans hD'
      refine ⟨r' / 2, half_pos hr', hfr.mono fun n hn => hn.mono (inter_subset_inter_left _
        ((ball_subset_closedBall.trans hsub).trans inter_subset_right)), fun k => ?_⟩
      have hK : IsCompact (closedBall x (r' / 2) ∩ S) :=
        ((isCompact_closedBall _ _).inter_right hS')
      have h1 := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
        ((h k).mono (inter_subset_inter_left _ (hsub.trans inter_subset_left)))
      have h2 := Metric.tendstoUniformlyOn_iff.1 h1 1 one_pos
      obtain ⟨N, hN, hN'⟩ := (h2.and hfr).exists
      have h3 : ContinuousOn (iteratedFDerivWithin ℝ k (f N) S) (closedBall x (r' / 2) ∩ S) := by
        refine ((hN'.continuousOn_iteratedFDerivWithin (m := k) (mod_cast le_top)
          (inter_comm S _ ▸ hu.inter isOpen_ball)).mono (inter_subset_inter_left _
            (hsub.trans inter_subset_right))).congr fun y hy => ?_
        rw [inter_comm, iteratedFDerivWithin_inter_open isOpen_ball (hsub hy.1).2]
      obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn h3
      refine ⟨C + 2, h2.mono fun n hn y hy => ?_⟩
      have hy' : y ∈ closedBall x (r' / 2) ∩ S := ⟨ball_subset_closedBall hy.1, hy.2⟩
      have h4 := hn y hy'
      have h5 := hN y hy'
      have h6 := hC y hy'
      rw [dist_comm, dist_eq_norm] at h4
      rw [dist_eq_norm] at h5
      have h7 := norm_le_norm_add_norm_sub' (iteratedFDerivWithin ℝ k (f n) S y)
        (iteratedFDerivWithin ℝ k w S y)
      have h8 := norm_le_norm_add_norm_sub' (iteratedFDerivWithin ℝ k w S y)
        (iteratedFDerivWithin ℝ k (f N) S y)
      linarith
  refine hw'.congr fun x hx => ?_
  exact tendsto_nhds_unique ((h.tendstoLocallyUniformlyOn.tendsto_at hx).comp hφ.tendsto_atTop)
    (hlim.tendstoLocallyUniformlyOn.tendsto_at hx)

/-- The weight of a limit of targets is smooth. -/
theorem IsFamily.contDiffOn_weight_of_tendsto (h : IsFamily 𝒯) (hT : ∀ n, T n ∈ 𝒯) {T' : Target}
    (hT' : TendstoTarget T T') : ContDiffOn ℝ ∞ T'.weight punctured := by
  have := hT'.2.contDiffOn convex_univ isClosed_univ uniqueDiffOn_univ isOpen_punctured
    fun x hx => ?_
  · rwa [inter_univ] at this
  · obtain ⟨r, hr, h'⟩ := Metric.isOpen_iff.1 isOpen_punctured x hx.1
    exact ⟨r, hr, Eventually.of_forall fun n => (h.contDiffOn_weight _ (hT n)).mono
      (inter_subset_left.trans h')⟩

/-- Curves on the open half plane that converge uniformly on compact sets converge with all
derivatives. -/
theorem IsFamily.tendstoSmoothlyOn_toComplex (h : IsFamily 𝒯) (hL : IsLagrangianCone L)
    (hT : ∀ n, T n ∈ 𝒯) {U : ℕ → HalfMap} {W : HalfMap}
    (hU : ∀ n, IsCurve (T n).acs L univ {z | 0 < z.im} (U n).toComplex)
    (hW : ∀ z, W z ∈ punctured) (hconv : Tendsto U atTop (𝓝 W)) :
    TendstoSmoothlyOn univ {z | 0 < z.im} (fun n => (U n).toComplex) W.toComplex ∧
      ContDiffOn ℝ ∞ W.toComplex ({z | 0 < z.im} ∩ univ) := by
  have hc : ContinuousOn ofComplex ({z | 0 < z.im} ∩ univ) :=
    ofComplex.continuousOn.mono fun z hz => ⟨⟨z, hz.1⟩, mem_univ _, rfl⟩
  have hball : ∀ z ∈ {z : ℂ | 0 < z.im} ∩ univ, ∃ r > 0, ball z r ⊆ {z | 0 < z.im} := fun z hz =>
    Metric.isOpen_iff.1 isOpen_upperHalfPlaneSet z hz.1
  have h1 : TendstoSmoothlyOn univ {z | 0 < z.im} (fun n => (U n).toComplex) W.toComplex := by
    refine h.tendstoSmoothlyOn (L := L) hL (Or.inl rfl) isOpen_upperHalfPlaneSet hT (fun z hz => ?_)
      (W.continuous.comp_continuousOn hc) (fun z _ => hW (ofComplex z)) ?_
    · obtain ⟨r, hr, hr'⟩ := hball z hz
      exact ⟨r, hr, Eventually.of_forall fun n => (hU n).mono isOpen_ball hr'⟩
    · exact (tendstoLocallyUniformlyOn_univ.2
        (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hconv)).comp _ (mapsTo_univ _ _) hc
  refine ⟨h1, h1.contDiffOn convex_univ isClosed_univ uniqueDiffOn_univ isOpen_upperHalfPlaneSet
    fun z hz => ?_⟩
  obtain ⟨r, hr, hr'⟩ := hball z hz
  exact ⟨r, hr, Eventually.of_forall fun n => (hU n).contDiffOn.mono
    (inter_subset_inter_left _ hr')⟩

/-- If the energies of curves on compact parts are together at most `E n`, the energies of their
limits are together at most the limit of `E n`. -/
theorem IsFamily.sum_energy_le_liminf (h : IsFamily 𝒯) (hL : IsLagrangianCone L) {α : Type*}
    [Fintype α] {T : α → ℕ → Target} {T' : α → Target} {U : α → ℕ → HalfMap} {W : α → HalfMap}
    (hT : ∀ i n, T i n ∈ 𝒯) (hT' : ∀ i, TendstoTarget (T i) (T' i))
    (hU : ∀ i n, IsCurve (T i n).acs L univ {z | 0 < z.im} (U i n).toComplex)
    (hW : ∀ i z, W i z ∈ punctured) (hconv : ∀ i, Tendsto (U i) atTop (𝓝 (W i))) {E : ℕ → ℝ≥0∞}
    (hE : ∀ O : Set ℂ, IsOpen O → ∀ K : Set ℍ, IsCompact K → O ⊆ (↑) '' K →
      ∀ᶠ n in atTop, ∑ i, (T i n).energy univ O (U i n).toComplex ≤ E n) :
    ∑ i, (T' i).energy univ {z | 0 < z.im} (W i).toComplex ≤ liminf E atTop := by
  have hlim := fun i => h.tendstoSmoothlyOn_toComplex hL (hT i) (hU i) (hW i) (hconv i)
  have hweight := fun i => h.contDiffOn_weight_of_tendsto (hT i) (hT' i)
  have hm : MeasurableSet ({z : ℂ | 0 < z.im} ∩ univ) :=
    (isOpen_upperHalfPlaneSet.inter isOpen_univ).measurableSet
  set f : α → ℂ → ℝ≥0∞ := fun i z => ENNReal.ofReal ((T' i).density univ (W i).toComplex z) with hf
  set F : ℕ → α → ℂ → ℝ≥0∞ := fun n i z =>
    ENNReal.ofReal ((T i n).density univ (U i n).toComplex z) with hF
  have hfm : ∀ i, AEMeasurable (f i) (volume.restrict ({z | 0 < z.im} ∩ univ)) := fun i =>
    ENNReal.measurable_ofReal.comp_aemeasurable (ContinuousOn.aemeasurable
      (Target.continuousOn_density (hweight i) (hlim i).2 isOpen_upperHalfPlaneSet uniqueDiffOn_univ
        fun z _ => hW i (ofComplex z)) hm)
  have hFm : ∀ n i, AEMeasurable (F n i) (volume.restrict ({z | 0 < z.im} ∩ univ)) := fun n i =>
    ENNReal.measurable_ofReal.comp_aemeasurable (ContinuousOn.aemeasurable
      (Target.continuousOn_density (h.contDiffOn_weight _ (hT i n)) (hU i n).contDiffOn
        isOpen_upperHalfPlaneSet uniqueDiffOn_univ (hU i n).mapsTo) hm)
  have hFf : ∀ i, ∀ z ∈ {z : ℂ | 0 < z.im}, Tendsto (F · i z) atTop (𝓝 (f i z)) := by
    intro i z hz
    have hz' : z ∈ {z : ℂ | 0 < z.im} ∩ univ := ⟨hz, mem_univ _⟩
    have h1 := (hlim i).1.tendsto_density (hlim i).2 isOpen_upperHalfPlaneSet uniqueDiffOn_univ
      (hT' i) (hweight i) hz' (hW i (ofComplex z))
    have h2 := h1.comp (tendsto_const_prod hz')
    exact (ENNReal.continuous_ofReal.tendsto _).comp h2
  have key : ∀ O : Set ℂ, IsOpen O → ∀ K : Set ℍ, IsCompact K → O ⊆ (↑) '' K →
      ∫⁻ z in O, ∑ i, f i z ≤ liminf E atTop := by
    intro O hO K hK hOK
    have hOH : O ⊆ {z : ℂ | 0 < z.im} ∩ univ := fun z hz => by
      obtain ⟨y, -, rfl⟩ := hOK hz
      exact ⟨y.im_pos, mem_univ _⟩
    have hr := Measure.restrict_mono hOH (le_refl (volume : Measure ℂ))
    calc ∫⁻ z in O, ∑ i, f i z = ∫⁻ z in O, liminf (fun n => ∑ i, F n i z) atTop :=
          setLIntegral_congr_fun hO.measurableSet fun z hz =>
            (tendsto_finsetSum _ fun i _ => hFf i z (hOH hz).1).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ z in O, ∑ i, F n i z) atTop :=
          lintegral_liminf_le' fun n => Finset.aemeasurable_fun_sum _ fun i _ =>
            (hFm n i).mono_measure hr
      _ ≤ liminf E atTop := liminf_le_liminf ((hE O hO K hK hOK).mono fun n hn => by
          rw [lintegral_finsetSum' _ fun i _ => (hFm n i).mono_measure hr]
          simpa only [Target.energy, inter_univ] using hn)
  set O : ℕ → Set ℂ := fun m => {z | 1 / ((m : ℝ) + 1) < z.im ∧ ‖z‖ < m + 1} with hO
  have hOo : ∀ m, IsOpen (O m) := fun m => (isOpen_lt continuous_const Complex.continuous_im).inter
    (isOpen_lt continuous_norm continuous_const)
  have hOU : {z : ℂ | 0 < z.im} ∩ univ = ⋃ m, O m := by
    ext z
    rw [inter_univ, mem_iUnion]
    constructor
    · intro hz
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < z.im from hz)
      obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
      refine ⟨max m k, (one_div_le_one_div_of_le (by positivity) ?_).trans_lt hm, hk.trans_le ?_⟩
      · exact add_le_add_left (Nat.cast_le.2 (le_max_left m k)) 1
      · exact (Nat.cast_le.2 (le_max_right m k)).trans (le_add_of_nonneg_right zero_le_one)
    · exact fun ⟨m, hm⟩ => (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)).trans hm.1
  have hOm : Monotone O := fun m k hmk z hz =>
    ⟨(one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.2 hmk) 1)).trans_lt hz.1,
      hz.2.trans_le (add_le_add_left (Nat.cast_le.2 hmk) 1)⟩
  calc ∑ i, (T' i).energy univ {z | 0 < z.im} (W i).toComplex =
        ∫⁻ z in {z : ℂ | 0 < z.im} ∩ univ, ∑ i, f i z :=
        (lintegral_finsetSum' _ fun i _ => hfm i).symm
    _ = ⨆ m, ∫⁻ z in O m, ∑ i, f i z := by
        rw [hOU, setLIntegral_iUnion_of_directed _ hOm.directed_le]
    _ ≤ liminf E atTop := iSup_le fun m => by
        have hC : IsCompact {z : ℂ | 1 / ((m : ℝ) + 1) ≤ z.im ∧ ‖z‖ ≤ m + 1} := by
          refine (isCompact_closedBall (0 : ℂ) (m + 1)).of_isClosed_subset
            ((isClosed_le continuous_const Complex.continuous_im).inter
              (isClosed_le continuous_norm continuous_const)) fun z hz => ?_
          exact mem_closedBall_zero_iff.2 hz.2
        refine key (O m) (hOo m) ((↑) ⁻¹' {z : ℂ | 1 / ((m : ℝ) + 1) ≤ z.im ∧ ‖z‖ ≤ m + 1})
          (isEmbedding_coe.isCompact_iff.2 ?_) ?_
        · rwa [image_preimage_eq_of_subset]
          exact fun z hz => ⟨⟨z, (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)).trans_le hz.1⟩, rfl⟩
        · exact fun z hz => ⟨⟨z, (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1)).trans hz.1⟩,
            ⟨hz.1.le, hz.2.le⟩, rfl⟩

/-- **Energy in several places.**  The energies of the limits of curves, seen from places that move
apart, are together at most the limit of the energies. -/
theorem IsFamily.sum_energy_le (h : IsFamily 𝒯) (hL : IsLagrangianCone L) {α : Type*} [Fintype α]
    {U : ℕ → HalfMap} {W : α → HalfMap} {T'' : α → Target} {g : ℕ → α → SL(2, ℝ)} {s : ℕ → α → ℝ}
    (hT : ∀ n, T n ∈ 𝒯) (hU : ∀ n, IsCurve (T n).acs L univ {z | 0 < z.im} (U n).toComplex)
    (hs : ∀ n i, 0 < s n i) (hT' : ∀ i, TendstoTarget (fun n => (T n).scale (s n i)⁻¹) (T'' i))
    (hW : ∀ i z, W i z ∈ punctured)
    (hconv : ∀ i, Tendsto (fun n => (U n).move (g n i) (s n i)) atTop (𝓝 (W i)))
    (hg : ∀ i j, i ≠ j → Tendsto (fun n => (g n i)⁻¹ * g n j) atTop (cocompact SL(2, ℝ))) :
    ∑ i, (T'' i).energy univ {z | 0 < z.im} (W i).toComplex ≤
      liminf (fun n => (T n).energy univ {z | 0 < z.im} (U n).toComplex) atTop := by
  refine h.sum_energy_le_liminf hL (fun i n => h.scale_mem _ (hT n) _ (inv_pos.2 (hs n i))) hT'
    (fun i n => h.isCurve_toComplex_move hL (hT n) (hU n) (g n i) (hs n i)) hW hconv
    fun O hO K hK hOK => ?_
  have hOH : O ⊆ {z : ℂ | 0 < z.im} := fun z hz => by
    obtain ⟨y, -, rfl⟩ := hOK hz
    exact y.im_pos
  filter_upwards [eventually_pairwise_disjoint hg hK] with n hn
  have hUp : ∀ z, U n z ∈ punctured := fun z => by
    simpa [HalfMap.toComplex] using (hU n).mapsTo ⟨z.im_pos, mem_univ _⟩
  have hD : ∀ i, IsOpen ({z | 0 < z.im} ∩ moebius (g n i)⁻¹ ⁻¹' O) := fun i =>
    (differentiableOn_moebius _).continuousOn.isOpen_inter_preimage isOpen_upperHalfPlaneSet hO
  have hd : Pairwise fun i j => Disjoint ({z : ℂ | 0 < z.im} ∩ moebius (g n i)⁻¹ ⁻¹' O)
      ({z | 0 < z.im} ∩ moebius (g n j)⁻¹ ⁻¹' O) := fun i j hij => by
    have hm : ∀ i, ∀ z : ℍ, moebius (g n i)⁻¹ z ∈ O → (g n i)⁻¹ • z ∈ K := fun i z hz => by
      obtain ⟨y, hy, hy'⟩ := hOK hz
      rw [moebius_coe, UpperHalfPlane.coe_inj] at hy'
      rwa [← hy']
    exact disjoint_left.2 fun z hz hz' =>
      disjoint_left.1 (hn hij) (hm i ⟨z, hz.1⟩ hz.2) (hm j ⟨z, hz.1⟩ hz'.2)
  calc ∑ i, ((T n).scale (s n i)⁻¹).energy univ O ((U n).move (g n i) (s n i)).toComplex =
        ∑ i, (T n).energy univ ({z | 0 < z.im} ∩ moebius (g n i)⁻¹ ⁻¹' O) (U n).toComplex :=
        Finset.sum_congr rfl fun i _ => Target.energy_toComplex_move (h.contDiffOn_weight _ (hT n))
          (by simpa using (hU n).contDiffOn) hUp (g n i) (hs n i) hO hOH
    _ = ∫⁻ z in ⋃ i, {z : ℂ | 0 < z.im} ∩ moebius (g n i)⁻¹ ⁻¹' O,
          ENNReal.ofReal ((T n).density univ (U n).toComplex z) := by
        rw [lintegral_iUnion (fun i => (hD i).measurableSet) hd, tsum_fintype]
        simp only [Target.energy, inter_univ]
    _ ≤ (T n).energy univ {z | 0 < z.im} (U n).toComplex :=
        lintegral_mono_set (iUnion_subset fun i z hz => ⟨hz.1, mem_univ _⟩)

end Compactness

end KnotContact
