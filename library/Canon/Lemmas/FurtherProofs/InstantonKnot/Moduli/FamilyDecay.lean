/-
Families that are smooth in the mean and decay exponentially in the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.DerivativeDecay
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.JointSmooth
import Canon.Lemmas.FurtherProofs.PropertyP.Interior.Coordinates
import Mathlib.MeasureTheory.Measure.Hausdorff

/-!
# Families that decay exponentially in the time

A family `f s` of functions of the time `t` and a point `x`, which is smooth in the mean over all
times and whose derivatives decay exponentially in the time, is jointly smooth, and all its mixed
derivatives decay exponentially.

In the coordinate `z = 1 / t` the functions extend by zero to smooth functions near `z = 0`.  So the
theorem on joint smoothness applies there as well, and bounds the mixed derivatives for all times.

## Main results

* `FurtherProofs.InstantonKnot.contDiffOn_prod_of_exp_decay`: the theorem.
-/

open MeasureTheory Set Filter
open scoped Topology ContDiff NNReal ENNReal Nat

namespace FurtherProofs.InstantonKnot

/-- **Flat functions**: a function that vanishes for `z = 0` and is smooth elsewhere, with
derivatives that are at most a multiple of `z ^ 2`, is smooth. -/
theorem contDiffOn_of_flat {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set X} (hU : IsOpen U) {h : ℝ × X → W}
    (h0 : ∀ x ∈ U, h (0, x) = 0) (hd : ContDiffOn ℝ ∞ h ({0}ᶜ ×ˢ U))
    (hb : ∀ x ∈ U, ∀ m : ℕ, ∃ C, ∀ᶠ p in 𝓝 ((0 : ℝ), x), p.1 ≠ 0 →
      ‖iteratedFDeriv ℝ m h p‖ ≤ C * p.1 ^ 2) :
    ContDiffOn ℝ ∞ h (univ ×ˢ U) ∧ ∀ m, ∀ x ∈ U, iteratedFDeriv ℝ m h (0, x) = 0 := by
  have hO : IsOpen (univ ×ˢ U : Set (ℝ × X)) := isOpen_univ.prod hU
  have hO' : IsOpen ({0}ᶜ ×ˢ U : Set (ℝ × X)) := isOpen_compl_singleton.prod hU
  have step (m : ℕ) (hm : ∀ x ∈ U, iteratedFDeriv ℝ m h (0, x) = 0) (x : X) (hx : x ∈ U) :
      HasFDerivAt (𝕜 := ℝ) (iteratedFDeriv ℝ m h) 0 (0, x) := by
    obtain ⟨C, hC⟩ := hb x hx m
    refine Asymptotics.IsBigO.hasFDerivAt (n := 2) (.of_bound |C| ?_) one_lt_two
    filter_upwards [hC, hO.mem_nhds (⟨mem_univ _, hx⟩ : ((0 : ℝ), x) ∈ univ ×ˢ U)] with p hp hpU
    rcases eq_or_ne p.1 0 with h1 | h1
    · rw [show p = (0, p.2) from Prod.ext h1 rfl, hm _ hpU.2, norm_zero]
      positivity
    · refine (hp h1).trans (mul_le_mul (le_abs_self C) ?_ (sq_nonneg _) (abs_nonneg C))
      have h2 : ‖p.1 - 0‖ ≤ ‖p - (0, x)‖ := norm_fst_le (p - (0, x))
      rw [norm_pow, norm_norm, ← sq_abs]
      gcongr
      rwa [sub_zero] at h2
  have key (m : ℕ) : ∀ x ∈ U, iteratedFDeriv ℝ m h (0, x) = 0 := by
    induction m with
    | zero =>
      exact fun x hx => by
        rw [iteratedFDeriv_zero_eq_comp, Function.comp_apply, h0 x hx, map_zero]
    | succ m ih =>
      exact fun x hx => by
        rw [← norm_eq_zero, ← norm_fderiv_iteratedFDeriv, (step m ih x hx).fderiv,
          ContinuousLinearMap.opNorm_zero]
  refine ⟨contDiffOn_of_differentiableOn fun m _ p hp => ?_, key⟩
  have h1 : DifferentiableAt ℝ (iteratedFDeriv ℝ m h) p := by
    rcases eq_or_ne p.1 0 with h1 | h1
    · rw [show p = (0, p.2) from Prod.ext h1 rfl]
      exact (step m (key m) p.2 hp.2).differentiableAt
    · exact (hd.contDiffAt (hO'.mem_nhds ⟨h1, hp.2⟩)).differentiableAt_iteratedFDeriv
        (mod_cast ENat.natCast_lt_top m)
  exact h1.differentiableWithinAt.congr (fun q hq => iteratedFDerivWithin_of_isOpen m hO hq)
    (iteratedFDerivWithin_of_isOpen m hO hp)

/-- **Joint smoothness** on a space with any norm and any measure that is invariant under
translations. -/
theorem contDiffOn_prod_of_isAddHaarMeasure {P Y W : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [FiniteDimensional ℝ W] (μ : Measure Y) [μ.IsAddHaarMeasure] {V : Set P}
    {U : Set Y} (hV : IsOpen V) (hU : IsOpen U) {f : P → Y → W}
    (hx : ∀ s ∈ V, ContDiffOn ℝ ∞ (f s) U)
    (hb : ∀ s ∈ V, ∀ K ⊆ U, IsCompact K → ∀ m : ℕ, ∃ C, ∀ᶠ s' in 𝓝 s, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (f s') x‖ ≤ C)
    (hs : ∀ K ⊆ U, IsCompact K → ∃ F : P → Lp W 2 (μ.restrict K), ContDiffOn ℝ ∞ F V ∧
      ∀ s ∈ V, F s =ᵐ[μ.restrict K] f s) :
    ContDiffOn ℝ ∞ (fun p : P × Y => f p.1 p.2) (V ×ˢ U) := by
  let e := toEuclidean (E := Y)
  have hK {K : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ Y)))} (hKU : K ⊆ e.symm ⁻¹' U)
      (hK : IsCompact K) : e.symm '' K ⊆ U ∧ IsCompact (e.symm '' K) :=
    ⟨image_subset_iff.2 hKU, hK.image e.symm.continuous⟩
  have h1 := contDiffOn_prod_of_contDiffOn_Lp hV (hU.preimage e.symm.continuous)
    (f := fun s y => f s (e.symm y)) (fun s hs => (hx s hs).comp e.symm.contDiff.contDiffOn
      fun _ h => h) (fun s hs K hKU hKc m => ?_) fun K hKU hKc => ?_
  · have h2 := h1.comp (s := V ×ˢ U) (f := fun p : P × Y => (p.1, e p.2)) (by fun_prop)
      fun p hp => by simpa using hp
    simpa [Function.comp_def] using h2
  · obtain ⟨C, hC⟩ := hb s hs _ (hK hKU hKc).1 (hK hKU hKc).2 m
    refine ⟨C * ‖(e.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ Y)) →L[ℝ] Y)‖ ^ m,
      hC.mono fun s' h x hxK => ?_⟩
    have h3 := e.symm.iteratedFDerivWithin_comp_right (f s') uniqueDiffOn_univ
      (mem_univ (e.symm x)) m
    simp only [preimage_univ, iteratedFDerivWithin_univ] at h3
    refine (congrArg norm h3).trans_le ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      _ _).trans ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (h _ (mem_image_of_mem _ hxK)) (by positivity)
  · obtain ⟨F, hF, hFf⟩ := hs _ (hK hKU hKc).1 (hK hKU hKc).2
    have hν : ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ Y)))).map
      e.symm).IsAddHaarMeasure := e.symm.isAddHaarMeasure_map volume
    obtain ⟨k, hk⟩ : ∃ k : ℝ≥0, (volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ Y)))).map
      e.symm = k • μ := ⟨_, Measure.isAddLeftInvariant_eq_smul _ μ⟩
    have hle : (volume.restrict K).map e.symm ≤ k • μ.restrict (e.symm '' K) := by
      rw [← Measure.restrict_smul, ← hk, Measure.restrict_map e.symm.continuous.measurable
        (hK hKU hKc).2.measurableSet, preimage_image_eq _ e.symm.injective]
    obtain ⟨T, hT⟩ := PropertyP.Interior.exists_compLp e.symm.continuous.aemeasurable hle W (p := 2)
    exact ⟨fun s => T (F s), T.contDiff.comp_contDiffOn hF, fun s hs => (hT _).trans
      (PropertyP.Interior.ae_comp_of_map_le e.symm.continuous.aemeasurable hle (hFf s hs))⟩

/-- The inverse carries the length on a bounded interval to a multiple of the length at most. -/
theorem map_inv_restrict_le {R : ℝ} (hR : 0 < R) :
    ((volume : Measure ℝ).restrict (Icc (-R) R)).map Inv.inv ≤ (R ^ 2).toNNReal • volume := by
  refine Measure.le_iff.2 fun A hA => ?_
  have h1 : LipschitzOnWith (R ^ 2).toNNReal Inv.inv (A ∩ {t : ℝ | 1 ≤ R * |t|}) := by
    refine LipschitzOnWith.of_dist_le_mul fun t ⟨_, (ht : 1 ≤ R * |t|)⟩ u ⟨_, (hu : 1 ≤ R * |u|)⟩ =>
      ?_
    have ht0 := pos_of_mul_pos_right (one_pos.trans_le ht) hR.le
    have hu0 := pos_of_mul_pos_right (one_pos.trans_le hu) hR.le
    rw [dist_inv_inv₀ (abs_pos.1 ht0) (abs_pos.1 hu0), Real.norm_eq_abs, Real.norm_eq_abs,
      div_le_iff₀ (mul_pos ht0 hu0), Real.coe_toNNReal _ (sq_nonneg R)]
    calc dist t u ≤ dist t u * (R * |t| * (R * |u|)) :=
          le_mul_of_one_le_right dist_nonneg (one_le_mul_of_one_le_of_one_le ht hu)
      _ = R ^ 2 * dist t u * (|t| * |u|) := by ring
  have h2 := h1.hausdorffMeasure_image_le zero_le_one
  rw [hausdorffMeasure_real, ENNReal.rpow_one] at h2
  rw [Measure.map_apply measurable_inv hA, Measure.restrict_apply' measurableSet_Icc]
  have h3 : Inv.inv ⁻¹' A ∩ Icc (-R) R ⊆ {0} ∪ Inv.inv '' (A ∩ {t : ℝ | 1 ≤ R * |t|}) := by
    rintro z ⟨hz, hzR⟩
    rcases eq_or_ne z 0 with h0 | h0
    · exact Or.inl h0
    · refine Or.inr ⟨z⁻¹, ⟨hz, ?_⟩, inv_inv z⟩
      change 1 ≤ R * |z⁻¹|
      rw [abs_inv, ← div_eq_mul_inv, one_le_div (abs_pos.2 h0)]
      exact abs_le.2 hzR
  calc volume (Inv.inv ⁻¹' A ∩ Icc (-R) R) ≤ volume {(0 : ℝ)} + _ :=
        (measure_mono h3).trans (measure_union_le _ _)
    _ ≤ _ := by
      rw [Real.volume_singleton, zero_add]
      exact h2.trans (mul_le_mul_right (measure_mono inter_subset_left) _)

/-- The derivatives of the inversion of the first coordinate. -/
theorem norm_iteratedFDeriv_inv_prod_le {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {R : ℝ} (hR : 1 ≤ R) {p : ℝ × X} (hp : p.1 ≠ 0) (hpR : |p.1| ≤ R) {i m : ℕ} (h1 : 1 ≤ i)
    (him : i ≤ m) : ‖iteratedFDeriv ℝ i (fun p : ℝ × X => (p.1⁻¹, p.2)) p‖ ≤
      (m ! * R ^ 2 / p.1 ^ 2) ^ i := by
  have hz : 0 < |p.1| := abs_pos.2 hp
  have hm : (1 : ℝ) ≤ m ! := mod_cast m.factorial_pos
  have hD : 1 ≤ m ! * R ^ 2 / p.1 ^ 2 := by
    rw [one_le_div (by positivity), ← sq_abs p.1]
    exact (pow_le_pow_left₀ hz.le hpR 2).trans (le_mul_of_one_le_left (sq_nonneg R) hm)
  rw [iteratedFDeriv_prodMk (n := i) (f := fun p : ℝ × X => p.1⁻¹) (contDiffAt_fst.inv hp)
    contDiffAt_snd le_rfl, ContinuousMultilinearMap.opNorm_prod]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' h1
  refine max_le ?_ ?_
  · have h2 := (ContinuousLinearMap.fst ℝ ℝ X).iteratedFDerivWithin_comp_right (n := ∞)
      (f := Inv.inv) (s := {0}ᶜ) (fun z hz => (contDiffAt_inv ℝ hz).contDiffWithinAt)
      isOpen_compl_singleton.uniqueDiffOn
      (isOpen_compl_singleton.preimage continuous_fst).uniqueDiffOn (x := p) hp (i := j + 1)
      (mod_cast le_top)
    rw [iteratedFDerivWithin_of_isOpen _ (isOpen_compl_singleton.preimage continuous_fst) hp,
      ContinuousLinearMap.coe_fst',
      iteratedFDerivWithin_of_isOpen _ isOpen_compl_singleton hp] at h2
    refine (congrArg norm h2).trans_le ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      _ _).trans ?_)
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv]
    have h3 : ∏ _i : Fin (j + 1), ‖ContinuousLinearMap.fst ℝ ℝ X‖ ≤ 1 :=
      Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => ContinuousLinearMap.norm_fst_le ℝ ℝ X
    refine (mul_le_of_le_one_right (norm_nonneg _) h3).trans ?_
    have h4 : ‖(-1 : ℝ) ^ (j + 1) * (j + 1)! * p.1 ^ (-1 - (j + 1 : ℕ) : ℤ)‖ =
        (j + 1)! / |p.1| ^ (j + 2) := by
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_zpow,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
        show (-1 - (j + 1 : ℕ) : ℤ) = -((j + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
        div_eq_mul_inv]
    have h5 : ((j + 1)! : ℝ) ≤ m ! ^ (j + 1) :=
      (mod_cast Nat.factorial_le him : ((j + 1)! : ℝ) ≤ m !).trans (le_self_pow₀ hm j.succ_ne_zero)
    have h6 : |p.1| ^ j ≤ (R ^ 2) ^ (j + 1) := (pow_le_pow_left₀ hz.le hpR j).trans <| by
      rw [← pow_mul]
      exact pow_le_pow_right₀ hR (by lia)
    rw [h4, div_pow, ← sq_abs p.1, div_le_div_iff₀ (by positivity) (by positivity)]
    calc ((j + 1)! : ℝ) * (|p.1| ^ 2) ^ (j + 1) = (j + 1)! * |p.1| ^ j * |p.1| ^ (j + 2) := by ring
      _ ≤ m ! ^ (j + 1) * (R ^ 2) ^ (j + 1) * |p.1| ^ (j + 2) := by gcongr
      _ = _ := by ring
  · rw [← norm_iteratedFDeriv_fderiv]
    refine le_trans ?_ (one_le_pow₀ hD)
    have h2 : fderiv ℝ (fun p : ℝ × X => p.2) = fun _ => ContinuousLinearMap.snd ℝ ℝ X :=
      funext fun _ => fderiv_snd
    rw [h2]
    rcases j with _ | j
    · simpa using ContinuousLinearMap.norm_snd_le ℝ ℝ X
    · simp [iteratedFDeriv_succ_const]

/-- Functions that decay exponentially, with their derivatives, are flat after an inversion. -/
theorem norm_iteratedFDeriv_comp_inv_le {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {U : Set X} (hU : IsOpen U) {f : ℝ × X → W}
    (hf : ContDiffOn ℝ ∞ f (univ ×ˢ U)) {C δ R : ℝ} (hδ : 0 < δ) (hR : 1 ≤ R) {p : ℝ × X}
    (hp : p.1 ≠ 0) (hpR : |p.1| ≤ R) (hpU : p.2 ∈ U) (m : ℕ)
    (hC : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f (p.1⁻¹, p.2)‖ ≤ C * Real.exp (-δ * |p.1⁻¹|)) :
    ‖iteratedFDeriv ℝ m (fun p : ℝ × X => f (p.1⁻¹, p.2)) p‖ ≤
      m ! * (m ! * R ^ 2) ^ m * ((2 * m + 2)! / δ ^ (2 * m + 2)) * C * p.1 ^ 2 := by
  have hz : 0 < |p.1| := abs_pos.2 hp
  have hO : IsOpen (univ ×ˢ U : Set (ℝ × X)) := isOpen_univ.prod hU
  have hO' : IsOpen ({0}ᶜ ×ˢ U : Set (ℝ × X)) := isOpen_compl_singleton.prod hU
  have hpO : p ∈ ({0}ᶜ ×ˢ U : Set (ℝ × X)) := ⟨hp, hpU⟩
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hC 0 m.zero_le))
    (Real.exp_pos _)
  have h1 := norm_iteratedFDerivWithin_comp_le (N := ∞) (n := m) hf
    (f := fun p : ℝ × X => (p.1⁻¹, p.2)) (s := {0}ᶜ ×ˢ U) (fun q hq =>
      ((contDiffAt_fst.inv hq.1).prodMk contDiffAt_snd).contDiffWithinAt) (mod_cast le_top)
    hO.uniqueDiffOn hO'.uniqueDiffOn (fun q hq => ⟨mem_univ _, hq.2⟩) hpO
    (C := C * Real.exp (-δ * |p.1⁻¹|)) (D := m ! * R ^ 2 / p.1 ^ 2)
    (fun i hi => by
      rw [iteratedFDerivWithin_of_isOpen _ hO (show (p.1⁻¹, p.2) ∈ univ ×ˢ U from
        ⟨mem_univ _, hpU⟩)]
      exact hC i hi)
    (fun i h1 hi => by
      rw [iteratedFDerivWithin_of_isOpen _ hO' hpO]
      exact norm_iteratedFDeriv_inv_prod_le hR hp hpR h1 hi)
  rw [iteratedFDerivWithin_of_isOpen _ hO' hpO] at h1
  have h2 : Real.exp (-δ * |p.1⁻¹|) ≤ (2 * m + 2)! / δ ^ (2 * m + 2) * |p.1| ^ (2 * m + 2) := by
    have h3 := Real.pow_div_factorial_le_exp (δ * |p.1⁻¹|) (by positivity) (2 * m + 2)
    rw [neg_mul, Real.exp_neg]
    refine (inv_anti₀ (by positivity) h3).trans_eq ?_
    rw [abs_inv, mul_pow, inv_pow]
    field_simp
  refine h1.trans ?_
  calc m ! * (C * Real.exp (-δ * |p.1⁻¹|)) * (m ! * R ^ 2 / p.1 ^ 2) ^ m
      ≤ m ! * (C * ((2 * m + 2)! / δ ^ (2 * m + 2) * |p.1| ^ (2 * m + 2))) *
        (m ! * R ^ 2 / p.1 ^ 2) ^ m := by gcongr
    _ = _ := by
      rw [div_pow, show |p.1| ^ (2 * m + 2) = (p.1 ^ 2) ^ m * p.1 ^ 2 by
        rw [pow_add, pow_mul, sq_abs]]
      field_simp

/-- The derivatives of the slices of a jointly smooth function are bounded on compact sets. -/
theorem exists_norm_iteratedFDeriv_slice_le {Z E W : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {O : Set (Z × E)} (hO : IsOpen O) {Φ : Z × E → W} (hΦ : ContDiffOn ℝ ∞ Φ O)
    {S : Set (Z × E)} (hSO : S ⊆ O) (hS : IsCompact S) (m : ℕ) :
    ∃ C, ∀ p ∈ S, ‖iteratedFDeriv ℝ m (fun q => Φ (p.1, q)) p.2‖ ≤ C := by
  have h1 : ContinuousOn (iteratedFDeriv ℝ m Φ) S := fun p hp =>
    ((hΦ.contDiffAt (hO.mem_nhds (hSO hp))).differentiableAt_iteratedFDeriv
      (mod_cast ENat.natCast_lt_top m)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn h1
  refine ⟨C, fun p hp => ?_⟩
  have hO' : IsOpen ((fun q : Z × E => q + (p.1, 0)) ⁻¹' O) := hO.preimage (by fun_prop)
  have hp' : ContinuousLinearMap.inr ℝ Z E p.2 ∈ (fun q : Z × E => q + (p.1, 0)) ⁻¹' O := by
    simpa using hSO hp
  have hpre := hO'.preimage (ContinuousLinearMap.inr ℝ Z E).continuous
  have hΦ' : ContDiffOn ℝ ∞ (Φ ∘ fun q : Z × E => q + (p.1, 0)) ((fun q => q + (p.1, 0)) ⁻¹' O) :=
    hΦ.comp (by fun_prop) fun q hq => hq
  have h2 := (ContinuousLinearMap.inr ℝ Z E).iteratedFDerivWithin_comp_right (i := m) hΦ'
    hO'.uniqueDiffOn hpre.uniqueDiffOn hp' (mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen m hpre hp', iteratedFDerivWithin_of_isOpen m hO' hp'] at h2
  have h3 : (Φ ∘ fun q : Z × E => q + (p.1, 0)) ∘ ContinuousLinearMap.inr ℝ Z E =
      fun q => Φ (p.1, q) := funext fun q => by simp
  have h4 : iteratedFDeriv ℝ m (Φ ∘ fun q : Z × E => q + (p.1, 0))
      (ContinuousLinearMap.inr ℝ Z E p.2) = iteratedFDeriv ℝ m Φ p :=
    (iteratedFDeriv_comp_add_right m (p.1, 0) _).trans (by simp)
  rw [← h3, h2, h4]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
      fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ Z E)).trans (hC p hp))

/-- A function of the time and a point in the coordinate `z = 1 / t` of the time, with the value
zero for `z = 0`. -/
noncomputable def atInfinity {X W : Type*} [Zero W] (f : ℝ × X → W) (p : ℝ × X) : W :=
  open Classical in if p.1 = 0 then 0 else f (p.1⁻¹, p.2)

theorem atInfinity_of_ne {X W : Type*} [Zero W] (f : ℝ × X → W) {p : ℝ × X} (hp : p.1 ≠ 0) :
    atInfinity f p = f (p.1⁻¹, p.2) :=
  if_neg hp

/-- Exponential functions with a larger factor and a smaller rate are larger. -/
theorem mul_exp_le_mul_exp {C D δ ε : ℝ} (hC : |C| ≤ D) (hε : ε ≤ δ) (t : ℝ) :
    C * Real.exp (-δ * |t|) ≤ D * Real.exp (-ε * |t|) :=
  mul_le_mul ((le_abs_self C).trans hC) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
    (neg_le_neg hε) (abs_nonneg t))) (Real.exp_pos _).le ((abs_nonneg C).trans hC)

section Family

variable {P X W : Type*} [NormedAddCommGroup P] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup W] [NormedSpace ℝ W] {V : Set P} {U : Set X} {f : P → ℝ × X → W}

/-- The derivatives of a family that decays exponentially, in the coordinate `1 / t`. -/
theorem exists_norm_iteratedFDeriv_atInfinity_le (hV : IsOpen V) (hU : IsOpen U)
    (hx : ∀ s ∈ V, ContDiffOn ℝ ∞ (f s) (univ ×ˢ U))
    (hb : ∀ s ∈ V, ∀ K ⊆ U, IsCompact K → ∀ m : ℕ, ∃ C, ∃ δ > 0, ∀ᶠ s' in 𝓝 s, ∀ t, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (f s') (t, x)‖ ≤ C * Real.exp (-δ * |t|)) {s : P} (hs : s ∈ V) {K : Set X}
    (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C, ∀ᶠ s' in 𝓝 s, ∀ p : ℝ × X, p.1 ≠ 0 → |p.1| ≤ R → p.2 ∈ K →
      ‖iteratedFDeriv ℝ m (atInfinity (f s')) p‖ ≤ C * p.1 ^ 2 := by
  have h1 : ∃ C, ∃ δ > 0, ∀ᶠ s' in 𝓝 s, ∀ i ≤ m, ∀ t, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ i (f s') (t, x)‖ ≤ C * Real.exp (-δ * |t|) := by
    induction m with
    | zero => simpa using hb s hs K hKU hK 0
    | succ m ih =>
      obtain ⟨C, δ, hδ, h⟩ := ih
      obtain ⟨C', δ', hδ', h'⟩ := hb s hs K hKU hK (m + 1)
      refine ⟨|C| + |C'|, min δ δ', lt_min hδ hδ', ?_⟩
      filter_upwards [h, h'] with s' h h' i hi t x hxK
      rcases Nat.le_succ_iff.1 hi with hi | rfl
      · exact (h i hi t x hxK).trans
          (mul_exp_le_mul_exp (le_add_of_nonneg_right (abs_nonneg _)) (min_le_left _ _) t)
      · exact (h' t x hxK).trans
          (mul_exp_le_mul_exp (le_add_of_nonneg_left (abs_nonneg _)) (min_le_right _ _) t)
  obtain ⟨C, δ, hδ, hC⟩ := h1
  refine ⟨m ! * (m ! * R ^ 2) ^ m * ((2 * m + 2)! / δ ^ (2 * m + 2)) * C,
    (hC.and (hV.eventually_mem hs)).mono fun s' ⟨h, hs'⟩ p hp hpR hpK => ?_⟩
  have h2 : atInfinity (f s') =ᶠ[𝓝 p] fun p => f s' (p.1⁻¹, p.2) := by
    filter_upwards [(isOpen_compl_singleton.preimage continuous_fst).mem_nhds hp] with q hq
    exact atInfinity_of_ne _ hq
  rw [(h2.iteratedFDeriv ℝ m).eq_of_nhds]
  exact norm_iteratedFDeriv_comp_inv_le hU (hx s' hs') hδ hR hp hpR (hKU hpK) m fun i hi =>
    h i hi _ _ hpK

/-- The functions of a family that decays exponentially are smooth in the coordinate `1 / t`, with
bounds that are uniform near each parameter. -/
theorem contDiffOn_atInfinity [FiniteDimensional ℝ X] (hV : IsOpen V) (hU : IsOpen U)
    (hx : ∀ s ∈ V, ContDiffOn ℝ ∞ (f s) (univ ×ˢ U))
    (hb : ∀ s ∈ V, ∀ K ⊆ U, IsCompact K → ∀ m : ℕ, ∃ C, ∃ δ > 0, ∀ᶠ s' in 𝓝 s, ∀ t, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (f s') (t, x)‖ ≤ C * Real.exp (-δ * |t|)) :
    (∀ s ∈ V, ContDiffOn ℝ ∞ (atInfinity (f s)) (univ ×ˢ U)) ∧
      ∀ s ∈ V, ∀ K ⊆ (univ ×ˢ U : Set (ℝ × X)), IsCompact K → ∀ m : ℕ, ∃ C, ∀ᶠ s' in 𝓝 s, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ m (atInfinity (f s')) p‖ ≤ C := by
  have flat (s : P) (hs : s ∈ V) := contDiffOn_of_flat hU (h := atInfinity (f s))
    (fun x _ => if_pos rfl) (fun p hp => ?_) fun x hxU m => ?_
  · refine ⟨fun s hs => (flat s hs).1, fun s hs K hKU hK m => ?_⟩
    obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
    obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_atInfinity_le hV hU hx hb hs
      (image_subset_iff.2 fun p hp => (hKU hp).2 : Prod.snd '' K ⊆ U) (hK.image continuous_snd) m
      (le_max_right R 1)
    refine ⟨|C| * (max R 1) ^ 2, (hC.and (hV.eventually_mem hs)).mono fun s' ⟨h, hs'⟩ p hp => ?_⟩
    have hpR : |p.1| ≤ max R 1 := (hR _ (mem_image_of_mem _ hp)).trans (le_max_left _ _)
    rcases eq_or_ne p.1 0 with h0 | h0
    · rw [show p = (0, p.2) from Prod.ext h0 rfl, (flat s' hs').2 m p.2 (hKU hp).2, norm_zero]
      positivity
    · refine (h p h0 hpR (mem_image_of_mem _ hp)).trans ?_
      rw [← sq_abs p.1]
      gcongr
      exact le_abs_self C
  · have h1 : atInfinity (f s) =ᶠ[𝓝 p] f s ∘ fun p => (p.1⁻¹, p.2) := by
      filter_upwards [(isOpen_compl_singleton.preimage continuous_fst).mem_nhds hp.1] with q hq
      exact atInfinity_of_ne _ hq
    have h2 : ContDiffAt ℝ ∞ (f s) (p.1⁻¹, p.2) :=
      (hx s hs).contDiffAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hp.2⟩)
    have h3 : ContDiffAt ℝ ∞ (fun p : ℝ × X => (p.1⁻¹, p.2)) p :=
      (contDiffAt_fst.inv hp.1).prodMk contDiffAt_snd
    exact ((h2.comp p h3).congr_of_eventuallyEq h1).contDiffWithinAt
  · obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hxU)
    obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_atInfinity_le hV hU hx hb hs hrU
      (isCompact_closedBall x r) m le_rfl
    refine ⟨C, ?_⟩
    filter_upwards [prod_mem_nhds (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)
      (Metric.closedBall_mem_nhds x hr)] with p hp h0
    exact hC.self_of_nhds p h0 (by simpa using hp.1) hp.2

end Family

/-- A family that is smooth in the mean and decays exponentially in the time is jointly smooth, also
in the coordinate `1 / t`. -/
theorem contDiffOn_prod_atInfinity {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (μ : Measure X) [μ.IsAddHaarMeasure] {V : Set P} {U : Set X}
    (hV : IsOpen V) (hU : IsOpen U) {f : P → ℝ × X → W}
    (hx : ∀ s ∈ V, ContDiffOn ℝ ∞ (f s) (univ ×ˢ U))
    (hb : ∀ s ∈ V, ∀ K ⊆ U, IsCompact K → ∀ m : ℕ, ∃ C, ∃ δ > 0, ∀ᶠ s' in 𝓝 s, ∀ t, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (f s') (t, x)‖ ≤ C * Real.exp (-δ * |t|))
    (hs : ∀ K ⊆ U, IsCompact K → ∃ F : P → Lp W 2 (volume.prod (μ.restrict K)),
      ContDiffOn ℝ ∞ F V ∧ ∀ s ∈ V, F s =ᵐ[volume.prod (μ.restrict K)] f s) :
    ContDiffOn ℝ ∞ (fun p : P × ℝ × X => f p.1 p.2) (V ×ˢ univ ×ˢ U) ∧
      ContDiffOn ℝ ∞ (fun p : P × ℝ × X => atInfinity (f p.1) p.2) (V ×ˢ univ ×ˢ U) := by
  have hO : IsOpen (univ ×ˢ U : Set (ℝ × X)) := isOpen_univ.prod hU
  set ν : Measure (ℝ × X) := Measure.prod volume μ
  have comp {ψ : ℝ × X → ℝ × X} (hψ : Measurable ψ) {K : Set (ℝ × X)} (hKU : K ⊆ univ ×ˢ U)
      (hK : IsCompact K) {C : ℝ≥0} (h : (ν.restrict K).map ψ ≤
        C • Measure.prod volume (μ.restrict (Prod.snd '' K))) : ∃ F : P → Lp W 2 (ν.restrict K),
      ContDiffOn ℝ ∞ F V ∧ ∀ s ∈ V, F s =ᵐ[ν.restrict K] fun p => f s (ψ p) := by
    obtain ⟨F, hF, hFf⟩ := hs (Prod.snd '' K) (image_subset_iff.2 fun p hp => (hKU hp).2)
      (hK.image continuous_snd)
    obtain ⟨T, hT⟩ := PropertyP.Interior.exists_compLp hψ.aemeasurable h W (p := 2)
    exact ⟨fun s => T (F s), T.contDiff.comp_contDiffOn hF, fun s hs => (hT _).trans
      (PropertyP.Interior.ae_comp_of_map_le hψ.aemeasurable h (hFf s hs))⟩
  constructor
  · refine contDiffOn_prod_of_isAddHaarMeasure ν hV hO hx (fun s hs K hKU hK m => ?_)
      fun K hKU hK => comp measurable_id hKU hK (C := 1) ?_
    · obtain ⟨C, δ, hδ, h⟩ := hb s hs (Prod.snd '' K) (image_subset_iff.2 fun p hp => (hKU hp).2)
        (hK.image continuous_snd) m
      refine ⟨|C|, h.mono fun s' h p hp => (h p.1 p.2 (mem_image_of_mem _ hp)).trans ?_⟩
      refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans
        (mul_le_of_le_one_right (abs_nonneg C) (Real.exp_le_one_iff.2 ?_))
      nlinarith [abs_nonneg p.1]
    · rw [Measure.map_id, one_smul, ← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
      refine Measure.restrict_mono (fun p hp => ?_) le_rfl
      exact ⟨mem_univ _, mem_image_of_mem _ hp⟩
  · obtain ⟨h1, h2⟩ := contDiffOn_atInfinity hV hU hx hb
    refine contDiffOn_prod_of_isAddHaarMeasure ν hV hO h1 h2 fun K hKU hK => ?_
    obtain ⟨R, hR⟩ := (hK.image continuous_fst).isBounded.exists_norm_le
    have hm : Measurable (Prod.map Inv.inv id : ℝ × X → ℝ × X) :=
      measurable_inv.prodMap measurable_id
    have hle : (ν.restrict K).map (Prod.map Inv.inv id) ≤
        ((max R 1) ^ 2).toNNReal • Measure.prod volume (μ.restrict (Prod.snd '' K)) := by
      have h3 : K ⊆ Icc (-max R 1) (max R 1) ×ˢ (Prod.snd '' K) := fun p hp =>
        ⟨abs_le.1 ((hR _ (mem_image_of_mem _ hp)).trans (le_max_left _ _)), mem_image_of_mem _ hp⟩
      refine (Measure.map_mono (Measure.restrict_mono h3 le_rfl) hm).trans ?_
      rw [← Measure.prod_restrict, ← Measure.map_prod_map _ _ measurable_inv measurable_id,
        Measure.map_id, ← Measure.prod_smul_left]
      exact Measure.prod_mono (map_inv_restrict_le (one_pos.trans_le (le_max_right R 1))) le_rfl
    obtain ⟨F, hF, hFf⟩ := comp hm hKU hK hle
    have h4 : ∀ᵐ p ∂ν, p.1 ≠ 0 := by
      rw [ae_iff, show {p : ℝ × X | ¬p.1 ≠ 0} = {0} ×ˢ univ by ext; simp, Measure.prod_prod,
        Real.volume_singleton, zero_mul]
    refine ⟨F, hF, fun s hs => (hFf s hs).trans ?_⟩
    filter_upwards [ae_restrict_of_ae h4] with p hp
    exact (atInfinity_of_ne _ hp).symm

/-- A family that decays exponentially near each parameter decays exponentially on compact sets of
parameters. -/
theorem exists_norm_le_exp_of_eventually {P Y W : Type*} [TopologicalSpace P]
    [SeminormedAddCommGroup W] {S : Set P} (hS : IsCompact S) {K : Set Y} {f : P → ℝ × Y → W}
    (h : ∀ s ∈ S, ∃ C, ∃ δ > 0, ∀ᶠ s' in 𝓝 s, ∀ t, ∀ x ∈ K,
      ‖f s' (t, x)‖ ≤ C * Real.exp (-δ * |t|)) :
    ∃ C, ∃ δ > 0, ∀ s ∈ S, ∀ t, ∀ x ∈ K, ‖f s (t, x)‖ ≤ C * Real.exp (-δ * |t|) := by
  refine hS.induction_on (p := fun S => ∃ C, ∃ δ > 0, ∀ s ∈ S, ∀ t, ∀ x ∈ K,
    ‖f s (t, x)‖ ≤ C * Real.exp (-δ * |t|)) ⟨0, 1, one_pos, by simp⟩
    (fun S T hST ⟨C, δ, hδ, hC⟩ => ⟨C, δ, hδ, fun s hs => hC s (hST hs)⟩)
    (fun S T ⟨C, δ, hδ, hC⟩ ⟨D, ε, hε, hD⟩ => ⟨|C| + |D|, min δ ε, lt_min hδ hε, fun s hs t x hx =>
      hs.elim (fun hs => (hC s hs t x hx).trans
        (mul_exp_le_mul_exp (le_add_of_nonneg_right (abs_nonneg _)) (min_le_left _ _) t)) fun hs =>
          (hD s hs t x hx).trans
            (mul_exp_le_mul_exp (le_add_of_nonneg_left (abs_nonneg _)) (min_le_right _ _) t)⟩)
    fun s hs => ?_
  obtain ⟨C, δ, hδ, hC⟩ := h s hs
  exact ⟨_, mem_nhdsWithin_of_mem_nhds hC, C, δ, hδ, fun s' hs' => hs'⟩

/-- **Families that decay exponentially in the time.**  A family which is smooth in the mean over
all times, and whose derivatives decay exponentially in the time, is jointly smooth, and all its
mixed derivatives decay exponentially. -/
theorem contDiffOn_prod_of_exp_decay {P X W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
    [FiniteDimensional ℝ W] (μ : Measure X) [μ.IsAddHaarMeasure] {V : Set P} {U : Set X}
    (hV : IsOpen V) (hU : IsOpen U) {f : P → ℝ × X → W}
    (hx : ∀ s ∈ V, ContDiffOn ℝ ∞ (f s) (univ ×ˢ U))
    (hb : ∀ s ∈ V, ∀ K ⊆ U, IsCompact K → ∀ m : ℕ, ∃ C, ∃ δ > 0, ∀ᶠ s' in 𝓝 s, ∀ t, ∀ x ∈ K,
      ‖iteratedFDeriv ℝ m (f s') (t, x)‖ ≤ C * Real.exp (-δ * |t|))
    (hs : ∀ K ⊆ U, IsCompact K → ∃ F : P → Lp W 2 (volume.prod (μ.restrict K)),
      ContDiffOn ℝ ∞ F V ∧ ∀ s ∈ V, F s =ᵐ[volume.prod (μ.restrict K)] f s) :
    ContDiffOn ℝ ∞ (fun p : ℝ × P × X => f p.2.1 (p.1, p.2.2)) (univ ×ˢ V ×ˢ U) ∧
      ∀ K ⊆ V ×ˢ U, IsCompact K → ∀ m : ℕ, ∃ C, ∃ δ > 0, ∀ t, ∀ p ∈ K,
        ‖iteratedFDeriv ℝ m (fun p : ℝ × P × X => f p.2.1 (p.1, p.2.2)) (t, p)‖ ≤
          C * Real.exp (-δ * |t|) := by
  obtain ⟨hA, hB⟩ := contDiffOn_prod_atInfinity μ hV hU hx hb hs
  set F : ℝ × P × X → W := fun p => f p.2.1 (p.1, p.2.2) with hFdef
  have hF : ContDiffOn ℝ ∞ F (univ ×ˢ V ×ˢ U) :=
    hA.comp (f := fun p : ℝ × P × X => (p.2.1, p.1, p.2.2)) (by fun_prop)
      fun p hp => ⟨hp.2.1, mem_univ _, hp.2.2⟩
  have hO : IsOpen (univ ×ˢ V ×ˢ U : Set (ℝ × P × X)) := isOpen_univ.prod (hV.prod hU)
  have hO1 : IsOpen (Ioo (-1) 1 ×ˢ V ×ˢ U : Set (ℝ × P × X)) := isOpen_Ioo.prod (hV.prod hU)
  have hbd (K : Set (ℝ × P × X)) (hKO : K ⊆ Ioo (-1) 1 ×ˢ V ×ˢ U) (hK : IsCompact K) (m : ℕ) :
      ∃ C, ∀ τ : ℝ, ∀ p ∈ K, ‖iteratedFDeriv ℝ m (fun q => F (τ + q.1, q.2)) p‖ ≤ C := by
    obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_slice_le (isOpen_univ.prod hO)
      (Φ := fun z : ℝ × ℝ × P × X => F (z.1 + z.2.1, z.2.2))
      (hF.comp (by fun_prop) fun z hz => ⟨mem_univ _, hz.2.2⟩) (S := Icc (-2) 2 ×ˢ K)
      (fun z hz => ⟨mem_univ _, mem_univ _, (hKO hz.2).2⟩) (isCompact_Icc.prod hK) m
    let O : Set (ℝ × ℝ × P × X) := {z | 1 + z.1 * z.2.1 ≠ 0} ∩ univ ×ˢ univ ×ˢ V ×ˢ U
    have hO2 : IsOpen O := (isOpen_ne_fun (by fun_prop) continuous_const).inter
      (isOpen_univ.prod hO)
    have hΦ : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × P × X =>
        atInfinity (f z.2.2.1) (z.1 / (1 + z.1 * z.2.1), z.2.2.2)) O := by
      have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × ℝ × P × X => z.1 / (1 + z.1 * z.2.1)) O :=
        ContDiffOn.div (by fun_prop) (by fun_prop) fun z hz => hz.1
      exact hB.comp (f := fun z : ℝ × ℝ × P × X => (z.2.2.1, z.1 / (1 + z.1 * z.2.1), z.2.2.2))
        (ContDiffOn.prodMk (by fun_prop) (h1.prodMk (by fun_prop)))
        fun z hz => ⟨hz.2.2.2.1, mem_univ _, hz.2.2.2.2⟩
    have hS : Icc (-(1 / 2)) (1 / 2) ×ˢ K ⊆ O := fun z hz => by
      refine ⟨?_, mem_univ _, mem_univ _, (hKO hz.2).2⟩
      have h1 := abs_le.2 hz.1
      have h2 := abs_lt.2 (hKO hz.2).1
      have h3 : |z.1 * z.2.1| < 1 := by
        rw [abs_mul]
        nlinarith [abs_nonneg z.1, abs_nonneg z.2.1]
      exact ne_of_gt (by linarith [(abs_lt.1 h3).1])
    obtain ⟨D, hD⟩ := exists_norm_iteratedFDeriv_slice_le hO2 hΦ hS (isCompact_Icc.prod hK) m
    refine ⟨max C D, fun τ p hp => ?_⟩
    rcases le_or_gt |τ| 2 with hτ | hτ
    · exact (hC (τ, p) ⟨abs_le.1 hτ, hp⟩).trans (le_max_left C D)
    · have h1 : (fun q => F (τ + q.1, q.2)) =ᶠ[𝓝 p]
          fun q => atInfinity (f q.2.1) (τ⁻¹ / (1 + τ⁻¹ * q.1), q.2.2) := by
        filter_upwards [hO1.mem_nhds (hKO hp)] with q hq
        have h0 : τ ≠ 0 := abs_pos.1 (two_pos.trans hτ)
        have h2 : τ + q.1 ≠ 0 := fun h => by
          rw [eq_neg_of_add_eq_zero_left h, abs_neg] at hτ
          linarith [abs_lt.2 hq.1]
        have h3 : τ⁻¹ / (1 + τ⁻¹ * q.1) = (τ + q.1)⁻¹ := by
          rw [show 1 + τ⁻¹ * q.1 = τ⁻¹ * (τ + q.1) by field_simp,
            div_mul_cancel_left₀ (inv_ne_zero h0)]
        rw [h3, atInfinity_of_ne _ (inv_ne_zero h2), inv_inv]
      rw [(h1.iteratedFDeriv ℝ m).eq_of_nhds]
      refine (hD (τ⁻¹, p) ⟨abs_le.1 ?_, hp⟩).trans (le_max_right C D)
      rw [abs_inv, one_div]
      exact inv_anti₀ two_pos hτ.le
  refine ⟨hF, fun K hKO hK m => ?_⟩
  have h1 (K' : Set (ℝ × P × X)) (hK' : K' ⊆ Ioo (-1) 1 ×ˢ V ×ˢ U) (hKc : IsCompact K') :
      ∃ C, ∃ δ > 0, ∀ t, ∀ q ∈ K', ‖F (t + q.1, q.2)‖ ≤ C * Real.exp (-δ * |t|) := by
    have h2 : ∀ s ∈ (fun q : ℝ × P × X => q.2.1) '' K', ∃ C, ∃ δ > 0, ∀ᶠ s' in 𝓝 s, ∀ t,
        ∀ x ∈ (fun q : ℝ × P × X => q.2.2) '' K', ‖f s' (t, x)‖ ≤ C * Real.exp (-δ * |t|) := by
      rintro _ ⟨q, hq, rfl⟩
      simpa using hb q.2.1 (hK' hq).2.1 _ (image_subset_iff.2 fun q hq => (hK' hq).2.2)
        (hKc.image (continuous_snd.comp continuous_snd)) 0
    obtain ⟨C, δ, hδ, hC⟩ := exists_norm_le_exp_of_eventually
      (hKc.image (continuous_fst.comp continuous_snd)) h2
    refine ⟨|C| * Real.exp δ, δ, hδ, fun t q hq => (hC q.2.1 (mem_image_of_mem _ hq) _ q.2.2
      (mem_image_of_mem _ hq)).trans ?_⟩
    have h3 : |t| - 1 ≤ |t + q.1| := by
      have h4 := abs_sub_abs_le_abs_sub t (-q.1)
      rw [abs_neg, sub_neg_eq_add] at h4
      linarith [abs_le.2 ⟨(hK' hq).1.1.le, (hK' hq).1.2.le⟩]
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
    nlinarith
  obtain ⟨C, δ, hδ, hC⟩ := exists_norm_iteratedFDeriv_le_exp hO1 (l := ⊤) (τ := fun t : ℝ => |t|)
    (f := fun t q => F (t + q.1, q.2)) (.of_forall abs_nonneg) (.of_forall fun t =>
      hF.comp (by fun_prop) fun q hq => ⟨mem_univ _, hq.2⟩)
    (fun K' hK' hKc m => by simpa using hbd K' hK' hKc m)
    (fun K' hK' hKc => by simpa using h1 K' hK' hKc) (K := {0} ×ˢ K) (prod_mono (by simp) hKO)
    (isCompact_singleton.prod hK) m
  refine ⟨C, δ, hδ, fun t p hp => ?_⟩
  have h2 : (fun q : ℝ × P × X => F (t + q.1, q.2)) = fun q => F (q + (t, 0)) :=
    funext fun q => by rw [Prod.add_def, add_comm q.1, add_zero]
  have h3 := eventually_top.1 hC t (0, p) ⟨rfl, hp⟩
  rwa [h2, iteratedFDeriv_comp_add_right, Prod.mk_add_mk, zero_add, add_zero] at h3

end FurtherProofs.InstantonKnot
