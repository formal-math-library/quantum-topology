/-
The charge which approximate solutions lose at the points where their energy concentrates.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.BoundedEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Loss
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.QuietTails
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Class

/-!
# The charge of bubbles

Approximate solutions of the perturbed equation of anti-self-duality which lose nothing on the ends
converge to a solution after they are changed near finitely many points.  Their charge is that of
the limit and a natural number, which is zero only if there are no such points.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IsQuietLimit.exists_integral_sub_eq`: the charge which
  is lost.
* `FurtherProofs.InstantonKnot.Perturbation.IsQuietLimit.exists_charge_eq`: the charges of the
  connections and of their limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M (3 + 1)} {F : QuaternionBundle T} {τ : M → ℝ} {P : Perturbation F}
  {𝓠 : Set (Perturbation F)} {ε₀ : ℝ} {ι : Type*} {l : Ultrafilter ι} {A : ι → M → FormSpace}
  {S : Set M} {B : M → FormSpace}

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- A larger bound. -/
theorem Perturbation.IsCutNear.mono {A A' : M → FormSpace} {Z K : Set M} {δ δ' : ℝ≥0∞}
    (h : P.IsCutNear τ A A' B Z K δ) (hδ : δ ≤ δ') : P.IsCutNear τ A A' B Z K δ' :=
  { h.toIsCut.mono hδ with
    exists_norm_le := h.exists_norm_le
    eLpNorm_error_le := fun p hp => (h.eLpNorm_error_le p hp).trans hδ
    exists_isClose := h.exists_isClose.imp fun _ hg => ⟨hg.1, hg.2.mono subset_rfl hδ⟩ }

/-- Small neighbourhoods of the points at which the energy concentrates. -/
private theorem exists_nhdsSet (h : P.IsApproximateSolution 𝓠 τ ε₀ l A) (hS : S.Finite) {K : ℝ≥0∞}
    (hK : K ≠ ⊤) {η : ℝ} (hη : 0 < η) : ∃ (Λ : ℝ) (W : Set M), 0 ≤ Λ ∧ W ∈ 𝓝ˢ S ∧
      (∃ L, IsCompact L ∧ W ⊆ L) ∧ (ENNReal.ofReal (Λ ^ 2) + K) * T.volume W ≤ ENNReal.ofReal η ∧
      ∀ᶠ n in l, ∀ y ∈ W, ∀ i,
        ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ε₀ * √(F.energyDensity (A n) y) := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  choose Λ V hV hn using h.exists_norm_le
  choose L hL hLx using fun x : M => exists_compact_mem_nhds x
  obtain ⟨b, hb⟩ := (hS.image Λ).bddAbove
  set C : ℝ≥0∞ := ENNReal.ofReal (max b 0 ^ 2) + K
  choose V' hV' hv using fun x => T.exists_volume_le x
    (ε := ENNReal.ofReal η / (C * hS.toFinset.card + 1))
    (ENNReal.div_pos (ENNReal.ofReal_pos.2 hη).ne' (by finiteness))
  refine ⟨max b 0, ⋃ x ∈ S, V x ∩ (V' x ∩ L x), le_max_right _ _,
    mem_nhdsSet_iff_forall.2 fun x hx => mem_of_superset (inter_mem (hV x) (inter_mem (hV' x)
      (hLx x))) (subset_biUnion_of_mem (u := fun x => V x ∩ (V' x ∩ L x)) hx),
    ⟨⋃ x ∈ S, L x, hS.isCompact_biUnion fun x _ => hL x,
      iUnion₂_mono fun x _ y hy => hy.2.2⟩, ?_, ?_⟩
  · have h1 : T.volume (⋃ x ∈ S, V x ∩ (V' x ∩ L x)) ≤ hS.toFinset.card *
        (ENNReal.ofReal η / (C * hS.toFinset.card + 1)) := by
      have h2 : ⋃ x ∈ S, V x ∩ (V' x ∩ L x) = ⋃ x ∈ hS.toFinset, V x ∩ (V' x ∩ L x) := by simp
      rw [h2, ← nsmul_eq_mul]
      exact (measure_biUnion_finset_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun x _ =>
        (measure_mono fun y hy => hy.2.1).trans (hv x))
    refine (mul_le_mul' le_rfl h1).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul' le_self_add le_rfl).trans ENNReal.mul_div_le
  · filter_upwards [(eventually_all_finite hS).2 fun x _ => hn x] with n h1 y hy i
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    exact (h1 x hx y hy.1 i).trans (add_le_add ((hb (mem_image_of_mem Λ hx)).trans
      (le_max_left _ _)) le_rfl)

/-- The charge which a connection loses on a compact set with much energy and little volume. -/
private theorem exists_int_mem_Icc {A A' : M → FormSpace} {Z : Set M} {Λ C δ v : ℝ} {η : ℝ≥0∞}
    (h : F.IsCut (F.endDensity τ) P.equation A A' Z η) (hE : finrank ℝ E = 4)
    (hA : F.IsConnection A) (hZ : IsCompact Z) (hε : 0 ≤ ε₀) (hε' : ε₀ ≤ 1 / 5)
    (hF : ∀ y ∈ Z, ∀ i, ‖F.selfDualCurvature A i y‖ ≤ Λ + ε₀ * √(F.energyDensity A y))
    (hv : Λ ^ 2 * T.volume.real Z ≤ v)
    (hC : ∫ x in Z, F.energyDensity A x ∂T.volume ≤ C)
    (hδ : ∫ x in Z, F.energyDensity A' x ∂T.volume ≤ δ) : ∃ k : ℤ,
      ∫ x, (F.chargeDensity A x - F.chargeDensity A' x) ∂T.volume = 2 * Real.pi ^ 2 * k ∧
        2 * Real.pi ^ 2 * k ≤ C + δ ∧
          ∫ x in Z, F.energyDensity A x ∂T.volume ≤ 8 * Real.pi ^ 2 * k + 12 * v + 4 * δ := by
  obtain ⟨k, hk, h1⟩ := h.exists_int_energy_le hE hA hZ
  have hi {C : M → FormSpace} (hC : F.IsConnection C) :
      IntegrableOn (F.energyDensity C) Z T.volume :=
    (QuaternionBundle.continuous_energyDensity hC).continuousOn.integrableOn_compact hZ
  have hc {C : M → FormSpace} (hC : F.IsConnection C) :
      IntegrableOn (F.chargeDensity C) Z T.volume :=
    (QuaternionBundle.continuous_chargeDensity hC).continuousOn.integrableOn_compact hZ
  have hA' := h.isConnection
  refine ⟨k, hk, ?_, ?_⟩
  · rw [← hk, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Z) fun x hx => ?_]
    · refine (setIntegral_mono ((hc hA).sub (hc hA')) ((hi hA).add (hi hA')) fun x => ?_).trans ?_
      · exact (sub_eq_add_neg _ _).trans_le (add_le_add ((le_abs_self _).trans
          (F.abs_chargeDensity_le A x)) ((neg_le_abs _).trans (F.abs_chargeDensity_le A' x)))
      · exact (integral_add (hi hA) (hi hA')).trans_le (add_le_add hC hδ)
    · obtain ⟨v, hv, h1⟩ := h.exists_curvature_eq hA hx
      simp only [QuaternionBundle.chargeDensity, h1, PropertyP.inner_conj hv, sub_self]
  · have hci : IntegrableOn (fun _ : M => 6 * Λ ^ 2) Z T.volume :=
      integrableOn_const hZ.measure_lt_top.ne
    have h2 : ∫ x in Z, ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 ∂T.volume ≤
        ∫ x in Z, (6 * Λ ^ 2 + 6 / 25 * F.energyDensity A x) ∂T.volume := by
      refine setIntegral_mono_on ?_ (hci.add ((hi hA).const_mul _)) h.isClosed.measurableSet
        fun x hx => ?_
      · refine (Integrable.sub (hi hA) ((hc hA).const_mul 2)).congr (ae_of_all _ fun x => ?_)
        rw [Pi.sub_apply, F.energyDensity_eq, add_sub_cancel_right]
      · have he := F.energyDensity_nonneg A x
        have h3 : (ε₀ * √(F.energyDensity A x)) ^ 2 ≤ F.energyDensity A x / 25 := by
          rw [mul_pow, Real.sq_sqrt he]
          nlinarith [pow_le_pow_left₀ hε hε' 2]
        have h4 (i) := pow_le_pow_left₀ (norm_nonneg _) (hF x hx i) 2
        rw [Fin.sum_univ_three]
        nlinarith [h4 0, h4 1, h4 2, sq_nonneg (Λ - ε₀ * √(F.energyDensity A x))]
    rw [integral_add hci ((hi hA).const_mul _), setIntegral_const, integral_const_mul,
      smul_eq_mul] at h2
    have h3 : 0 ≤ ∫ x in Z, F.energyDensity A x ∂T.volume :=
      integral_nonneg fun x => F.energyDensity_nonneg A x
    linarith

/-- **The charge of the bubbles.** -/
theorem Perturbation.IsQuietLimit.exists_integral_sub_eq (hB : P.IsQuietLimit τ ε₀ l A S B)
    (hE : finrank ℝ E = 4) (h : P.IsApproximateSolution 𝓠 τ ε₀ l A) (hε : 0 < ε₀)
    (hε' : ε₀ ≤ 1 / 5) : ∃ k : ℕ, (k = 0 ↔ S = ∅) ∧ ∀ᶠ n in l, ∃ A' Z K, IsCompact Z ∧
      P.IsCutNear τ (A n) A' B Z K 1 ∧
        ∫ x, (F.chargeDensity (A n) x - F.chargeDensity A' x) ∂T.volume = 2 * Real.pi ^ 2 * k := by
  have hA := h.isConnection
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨K, Z, -, -, hZ, hn⟩ := hB.exists_isCutNear 1 one_pos ∅ (by simp)
    obtain rfl := subset_empty_iff.1 hZ
    refine ⟨0, by simp, hn.mono fun n ⟨A', hA'⟩ => ⟨A', ∅, K, isCompact_empty, hA', ?_⟩⟩
    have h1 (x : M) : F.chargeDensity (A n) x - F.chargeDensity A' x = 0 := by
      obtain ⟨v, hv, h1⟩ := hA'.exists_curvature_eq (hA n) (notMem_empty x)
      simp only [QuaternionBundle.chargeDensity, h1, PropertyP.inner_conj hv, sub_self]
    simp [h1]
  obtain ⟨C, hC⟩ := h.exists_energy_le
  obtain ⟨Λ, W, hΛ, hW, ⟨L, hL, hWL⟩, hv, hWn⟩ := exists_nhdsSet h hB.finite
    (K := (P.bound : ℝ≥0∞) ^ 2) (by finiteness) (by positivity : 0 < ε₀ / 50)
  obtain ⟨K, Z, -, hSZ, hZW, hn⟩ := hB.exists_isCutNear (ENNReal.ofReal (ε₀ / 100))
    (ENNReal.ofReal_pos.2 (by positivity)) W hW
  set c : ℝ := 6 * C + ε₀
  have h1 : ∀ᶠ n in l, ∃ k ∈ Icc 1 ⌈c + ε₀⌉₊, ∃ A' Z K, IsCompact Z ∧
      P.IsCutNear τ (A n) A' B Z K 1 ∧ ∫ x, (F.chargeDensity (A n) x - F.chargeDensity A' x)
        ∂T.volume = 2 * Real.pi ^ 2 * (k : ℕ) := by
    obtain ⟨x₀, hx₀⟩ := hne
    filter_upwards [hn, hC, hWn, hB.lt_lintegral x₀ hx₀ Z (mem_interior_iff_mem_nhds.1 (hSZ hx₀))]
      with n ⟨A', hA'⟩ hCn hFn hlt
    have hZ : IsCompact Z := hL.of_isClosed_subset hA'.isClosed (hZW.trans hWL)
    have he {D : M → FormSpace} (hD : F.IsConnection D) : ENNReal.ofReal
        (∫ x in Z, F.energyDensity D x ∂T.volume) =
          ∫⁻ x in Z, ENNReal.ofReal (F.energyDensity D x) ∂T.volume :=
      ofReal_integral_eq_lintegral_ofReal ((QuaternionBundle.continuous_energyDensity
        hD).continuousOn.integrableOn_compact hZ) (ae_of_all _ (F.energyDensity_nonneg D))
    have hvZ := (mul_le_mul' le_rfl (measure_mono hZW)).trans hv
    rw [add_mul] at hvZ
    have hv1 : ENNReal.ofReal (Λ ^ 2) * T.volume Z ≤ ENNReal.ofReal (ε₀ / 50) :=
      le_self_add.trans hvZ
    have h1 : Λ ^ 2 * T.volume.real Z ≤ ε₀ / 50 := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        ENNReal.toReal_ofReal (by positivity)] at h
    have h2 : ∫ x in Z, F.energyDensity (A n) x ∂T.volume ≤ c := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((he (hA n)).trans_le ?_)
      calc _ ≤ ∫⁻ x in Z, (6 * F.endDensity τ (A n) x + ENNReal.ofReal (24 * Λ ^ 2)) ∂T.volume :=
            setLIntegral_mono' hA'.isClosed.measurableSet fun y hy =>
              QuaternionBundle.energyDensity_le_of_norm_le hε.le hε' (hFn y (hZW hy))
        _ ≤ 6 * C + 24 * ENNReal.ofReal (ε₀ / 50) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
            setLIntegral_const, ENNReal.ofReal_mul (by norm_num), mul_assoc, ENNReal.ofReal_ofNat]
          exact add_le_add (mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans hCn))
            (mul_le_mul' le_rfl hv1)
        _ ≤ ENNReal.ofReal c := by
          rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_ofNat 24, ← ENNReal.ofReal_coe_nnreal,
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by linarith)
    have h3 : ∫ x in Z, F.energyDensity A' x ∂T.volume ≤ ε₀ / 8 := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((he hA'.isConnection).trans_le
        ((P.setLIntegral_energyDensity_le hA'.isConnection τ Z).trans ?_))
      calc _ ≤ 3 * ENNReal.ofReal (ε₀ / 100) + (4 * ENNReal.ofReal (ε₀ / 100) ^ 2 +
            4 * ENNReal.ofReal (ε₀ / 50)) := by
            refine add_le_add (mul_le_mul' le_rfl hA'.lintegral_le) (add_le_add (mul_le_mul' le_rfl
              (pow_le_pow_left' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
                (hA'.eLpNorm_error_le 2 (by simp))) 2)) ?_)
            rw [mul_assoc]
            exact mul_le_mul' le_rfl (le_add_self.trans hvZ)
        _ ≤ ENNReal.ofReal (ε₀ / 8) := by
          rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_pow
            (by positivity), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
              (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have h4 : ε₀ < ∫ x in Z, F.energyDensity (A n) x ∂T.volume := by
      refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).1 (hlt.trans_le ?_)
      rw [he (hA n)]
      exact lintegral_mono fun x => (F.isEnergyPart_endDensity τ).le (A n) x
    obtain ⟨k, hk, h5, h6⟩ := exists_int_mem_Icc hA'.toIsCut hE (hA n) hZ hε.le hε'
      (fun y hy => hFn y (hZW hy)) h1 h2 h3
    have hk0 : 0 < (k : ℝ) := by
      have h7 : 0 < 8 * Real.pi ^ 2 * (k : ℝ) := by linarith
      exact pos_of_mul_pos_right h7 (by positivity)
    lift k to ℕ using (Int.cast_pos.1 hk0).le
    rw [Int.cast_natCast] at hk h5 hk0
    have h8 : 1 ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h9 : (k : ℝ) ≤ c + ε₀ := by linarith [le_mul_of_one_le_left hk0.le h8]
    exact ⟨k, ⟨Nat.cast_pos.1 hk0, Nat.cast_le.1 (h9.trans (Nat.le_ceil _))⟩, A', Z, K, hZ,
      hA'.mono (ENNReal.ofReal_le_one.2 (by linarith)), hk⟩
  obtain ⟨k, hk, hkn⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_Icc _ _)).1 h1
  exact ⟨k, iff_of_false (Nat.one_le_iff_ne_zero.1 hk.1) hne.ne_empty, hkn⟩

omit [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] in
/-- A connection which is cut off near `B` is in the class of `B`. -/
theorem Perturbation.IsCutNear.inClass {A A' : M → FormSpace} {Z K : Set M} {δ : ℝ≥0∞}
    (h : P.IsCutNear τ A A' B Z K δ) (hB : F.IsConnection B) (hδ : δ ≠ ⊤) : F.InClass B A' := by
  obtain ⟨g, hg, h1⟩ := h.exists_isClose
  exact ⟨g, hg, ⟨((QuaternionBundle.stronglyMeasurable_gaugeTransform hg.1
    h.isConnection.1.stronglyMeasurable).sub hB.1.stronglyMeasurable).aestronglyMeasurable,
      (h1.eLpNorm_le 2 (by simp)).trans_lt hδ.lt_top⟩, h1.exists_norm_le⟩

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {Φ : κ → T.End J}

/-- **The charges of the connections and of their limit.** -/
theorem Perturbation.IsQuietLimit.exists_charge_eq (hB : P.IsQuietLimit τ ε₀ l A S B)
    (hΦ : IsEndSystem τ Φ) (hE : finrank ℝ E = 4) (h : P.IsApproximateSolution 𝓠 τ ε₀ l A)
    (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 5) (hBE : F.HasBoundedEnergy τ B)
    (hBi : Integrable (F.chargeDensity B) T.volume) : ∃ k : ℕ, (k = 0 ↔ S = ∅) ∧
      ∀ᶠ n in l, Integrable (F.chargeDensity (A n)) T.volume → F.charge (A n) = F.charge B + k := by
  obtain ⟨k, hk, hn⟩ := hB.exists_integral_sub_eq hE h hε hε'
  obtain ⟨C, hC⟩ := h.exists_energy_le
  refine ⟨k, hk, ?_⟩
  filter_upwards [hn, hC] with n ⟨A', Z, K, hZ, hA', h1⟩ hCn hi
  have hA := h.isConnection n
  have hBc := hB.isSolution.isConnection
  obtain ⟨g, hg, h2⟩ := hA'.inClass hBc ENNReal.one_ne_top
  obtain ⟨u, hu⟩ := hA'.exists_gauge
  have hi' : Integrable (F.chargeDensity A') T.volume := (hi.sub
    (QuaternionBundle.exists_int_integral_chargeDensity_sub hE hA hA'.isConnection hZ hu).1).congr
      (ae_of_all _ fun x => sub_sub_cancel _ _)
  have hE' : F.HasBoundedEnergy τ A' := by
    refine P.hasBoundedEnergy hΦ hA'.isConnection ?_
      ((hA'.eLpNorm_error_le 2 (by simp)).trans_lt ENNReal.one_lt_top).ne
    have h3 := hA'.setLIntegral_le (F.isEnergyPart_endDensity τ) hA MeasurableSet.univ
    rw [setLIntegral_univ] at h3
    exact (h3.trans_lt (ENNReal.add_lt_top.2 ⟨((setLIntegral_le_lintegral _ _).trans
      hCn).trans_lt ENNReal.coe_lt_top, ENNReal.one_lt_top⟩)).ne
  have h4 := QuaternionBundle.charge_eq_of_isNear hΦ.isExhaustion
    (hA'.isConnection.gaugeTransform hg) hBc h2 (hE'.gaugeTransform hA'.isConnection hg) hBE
    (hi'.congr (ae_of_all _ fun x => (QuaternionBundle.chargeDensity_gaugeTransform
      (hA'.isConnection.1.isDiffAt x) (hg.1.isSmoothAt x)
        (QuaternionBundle.ne_zero_of_mem_gaugeGroup hg x)).symm)) hBi
  rw [QuaternionBundle.charge_gaugeTransform hA'.isConnection hg] at h4
  rw [integral_sub hi hi'] at h1
  rw [← h4, QuaternionBundle.charge, QuaternionBundle.charge, sub_eq_iff_eq_add'.1 h1, mul_add,
    inv_mul_cancel_left₀ (by positivity)]

end FurtherProofs.InstantonKnot
