/-
The charge which approximate solutions over an orbifold lose at the points where their energy
concentrates.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.BoundedEnergy
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Loss
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.QuietTails

/-!
# The charge of bubbles over orbifolds

Approximate solutions of the perturbed equation of anti-self-duality which lose nothing on the ends
converge to a solution after they are changed near finitely many points.  Four times the charge
which is lost near such a point is a positive multiple of `ν` if the order of the local group
divides `8 / ν`, so it is at least eight at a regular point.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isOpen_charge`: connections which are changed
  near a point lose a multiple of a quarter of `ν`.
* `FurtherProofs.Orbifold.Perturbation.IsQuietLimit.exists_integral_sub_eq`: the charge which
  is lost at each point.
* `FurtherProofs.Orbifold.Perturbation.IsQuietLimit.exists_charge_eq`: the charges of the
  connections and of their limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] {T : MetricFrame I M (3 + 1)} {F : QuaternionBundle T} {τ : M → ℝ}
  {P : Perturbation F} {𝓠 : Set (Perturbation F)} {ε₀ : ℝ} {ι : Type*} {l : Ultrafilter ι}
  {A : ι → M → FormSpace} {S : Set M} {B : M → FormSpace} {ν : ℕ}

variable (F) in
/-- **The charge which is lost near a point** is a multiple of a quarter of `ν`, if the order of the
local group divides `8 / ν`. -/
theorem QuaternionBundle.exists_isOpen_charge {x : M} (hν : ν ∣ 8)
    (hx : HasOrderAt I (8 / ν) (lift x)) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ O ∧ ∀ {A B : M → FormSpace} {u : M → ℍ[ℝ]} {Z : Set M},
      F.IsConnection A → F.IsConnection B → IsCompact Z → Z ⊆ V →
      (∀ y ∈ V \ Z, (F.IsSmoothAt u y ∧ ‖u y‖ = 1) ∧ B y = F.gaugeTransform u A y) →
        ∃ m : ℤ, (ν : ℤ) ∣ m ∧ ∫ y in V, (F.chargeDensity A y - F.chargeDensity B y) ∂T.volume =
          Real.pi ^ 2 / 4 * m := by
  obtain ⟨W, s, hxW, hWO, hW, q, hq⟩ := hx.exists_isUniformized
    (continuous_proj.continuousAt.preimage_mem_nhds (by rwa [proj_lift]))
  refine ⟨proj '' W, isOpenMap_proj _ hW.isOpen, ⟨_, hxW, proj_lift x⟩, image_subset_iff.2 hWO,
    fun hA hB hZ hZW hu => ?_⟩
  obtain ⟨k, hk⟩ :=
    QuaternionBundle.exists_int_card_mul_setIntegral_chargeDensity_sub hW hA hB hZ hZW hu
  have h1 : (ν : ℝ) * (s.card * q) = 8 := by
    exact_mod_cast (congrArg (ν * ·) hq).symm.trans (Nat.mul_div_cancel' hν)
  have h2 : (s.card : ℝ) ≠ 0 := by
    rintro h
    norm_num [h] at h1
  refine ⟨ν * (q * k), dvd_mul_right _ _, mul_left_cancel₀ h2 (hk.trans ?_)⟩
  push_cast
  linear_combination (-(Real.pi ^ 2 * k / 4)) * h1

omit [T2Space M] [I.Boundaryless] in
/-- A larger bound. -/
theorem Perturbation.IsCutNear.mono {A A' : M → FormSpace} {Z K : Set M} {δ δ' : ℝ≥0∞}
    (h : P.IsCutNear τ A A' B Z K δ) (hδ : δ ≤ δ') : P.IsCutNear τ A A' B Z K δ' :=
  { h.toIsCut.mono hδ with
    exists_norm_le := h.exists_norm_le
    eLpNorm_error_le := fun p hp => (h.eLpNorm_error_le p hp).trans hδ
    exists_isClose := h.exists_isClose.imp fun _ hg => ⟨hg.1, hg.2.mono subset_rfl hδ⟩ }

omit [T2Space M] in
/-- The density of the charge off the set where a connection is changed. -/
theorem QuaternionBundle.IsCut.chargeDensity_eq {A A' : M → FormSpace} {Z : Set M} {η : ℝ≥0∞}
    (h : F.IsCut (F.endDensity τ) P.equation A A' Z η) (hA : F.IsConnection A) {x : M}
    (hx : x ∉ Z) : F.chargeDensity A' x = F.chargeDensity A x := by
  obtain ⟨v, hv, h1⟩ := h.exists_curvature_eq hA hx
  simp only [QuaternionBundle.chargeDensity, h1, PropertyP.inner_conj hv]

/-- **Small neighbourhoods of finitely many points** at which the self-dual curvature is bounded, up
to a small multiple of the curvature. -/
theorem QuaternionBundle.exists_nhdsSet_norm_le (hS : S.Finite) {K : ℝ≥0∞} (hK : K ≠ ⊤)
    (h : ∀ x ∈ S, ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
      ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ε₀ * √(F.energyDensity (A n) y)) {η : ℝ} (hη : 0 < η) :
    ∃ (Λ : ℝ) (W : Set M), 0 ≤ Λ ∧ W ∈ 𝓝ˢ S ∧
      (∃ L, IsCompact L ∧ W ⊆ L) ∧ (ENNReal.ofReal (Λ ^ 2) + K) * T.volume W ≤ ENNReal.ofReal η ∧
      ∀ᶠ n in l, ∀ y ∈ W, ∀ i,
        ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ε₀ * √(F.energyDensity (A n) y) := by
  have := OrbifoldSpace.locallyCompactSpace_quotient I M
  choose! Λ V hV hn using h
  choose L hL hLx using fun x : M => exists_compact_mem_nhds x
  obtain ⟨b, hb⟩ := (hS.image Λ).bddAbove
  set C : ℝ≥0∞ := ENNReal.ofReal (max b 0 ^ 2) + K
  choose V' hV' hv using fun x => T.exists_volume_le x
    (ε := ENNReal.ofReal η / (C * hS.toFinset.card + 1))
    (ENNReal.div_pos (ENNReal.ofReal_pos.2 hη).ne' (by finiteness))
  refine ⟨max b 0, ⋃ x ∈ S, V x ∩ (V' x ∩ L x), le_max_right _ _,
    mem_nhdsSet_iff_forall.2 fun x hx => mem_of_superset (inter_mem (hV x hx) (inter_mem (hV' x)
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
  · filter_upwards [(eventually_all_finite hS).2 hn] with n h1 y hy i
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 hy
    exact (h1 x hx y hy.1 i).trans (add_le_add ((hb (mem_image_of_mem Λ hx)).trans
      (le_max_left _ _)) le_rfl)

/-- The energy on a compact set with little volume is bounded by the charge which is lost there. -/
private theorem energy_le {A A' : M → FormSpace} {Z : Set M} {Λ C δ v c : ℝ}
    (hA : F.IsConnection A) (hA' : F.IsConnection A') (hZ : IsCompact Z)
    (hε : 0 ≤ ε₀) (hε' : ε₀ ≤ 1 / 5)
    (hF : ∀ y ∈ Z, ∀ i, ‖F.selfDualCurvature A i y‖ ≤ Λ + ε₀ * √(F.energyDensity A y))
    (hv : Λ ^ 2 * T.volume.real Z ≤ v) (hC : ∫ x in Z, F.energyDensity A x ∂T.volume ≤ C)
    (hδ : ∫ x in Z, F.energyDensity A' x ∂T.volume ≤ δ)
    (hc : ∫ x in Z, (F.chargeDensity A x - F.chargeDensity A' x) ∂T.volume = c) :
    c ≤ C + δ ∧ ∫ x in Z, F.energyDensity A x ∂T.volume ≤ 4 * c + 12 * v + 4 * δ := by
  have hi {C : M → FormSpace} (hC : F.IsConnection C) :
      IntegrableOn (F.energyDensity C) Z T.volume :=
    (QuaternionBundle.continuous_energyDensity hC).continuousOn.integrableOn_compact hZ
  have hci {C : M → FormSpace} (hC : F.IsConnection C) :
      IntegrableOn (F.chargeDensity C) Z T.volume :=
    (QuaternionBundle.continuous_chargeDensity hC).continuousOn.integrableOn_compact hZ
  have h1 {C : M → FormSpace} (hC : F.IsConnection C) :
      |∫ x in Z, F.chargeDensity C x ∂T.volume| ≤ ∫ x in Z, F.energyDensity C x ∂T.volume :=
    abs_integral_le_integral_abs.trans (setIntegral_mono (hci hC).abs (hi hC)
      (F.abs_chargeDensity_le C))
  rw [integral_sub (hci hA) (hci hA')] at hc
  refine ⟨by linarith [abs_le.1 (h1 hA), abs_le.1 (h1 hA')], ?_⟩
  have hΛ : IntegrableOn (fun _ : M => 6 * Λ ^ 2) Z T.volume :=
    integrableOn_const hZ.measure_lt_top.ne
  have hec : IntegrableOn (fun x => 6 / 25 * F.energyDensity A x + 2 * F.chargeDensity A x) Z
      T.volume := ((hi hA).const_mul _).add ((hci hA).const_mul _)
  have h2 : ∫ x in Z, F.energyDensity A x ∂T.volume ≤ ∫ x in Z, (6 * Λ ^ 2 +
      (6 / 25 * F.energyDensity A x + 2 * F.chargeDensity A x)) ∂T.volume := by
    refine setIntegral_mono_on (hi hA) (hΛ.add hec) hZ.measurableSet fun x hx => ?_
    have he := F.energyDensity_nonneg A x
    have h3 : (ε₀ * √(F.energyDensity A x)) ^ 2 ≤ F.energyDensity A x / 25 := by
      rw [mul_pow, Real.sq_sqrt he]
      nlinarith [pow_le_pow_left₀ hε hε' 2]
    have h4 (i) := pow_le_pow_left₀ (norm_nonneg _) (hF x hx i) 2
    have h5 := F.energyDensity_eq A x
    rw [Fin.sum_univ_three] at h5
    nlinarith [h4 0, h4 1, h4 2, sq_nonneg (Λ - ε₀ * √(F.energyDensity A x))]
  rw [integral_add hΛ hec, integral_add ((hi hA).const_mul _) ((hci hA).const_mul _),
    setIntegral_const, integral_const_mul, integral_const_mul, smul_eq_mul] at h2
  have h3 : 0 ≤ ∫ x in Z, F.energyDensity A x ∂T.volume :=
    integral_nonneg fun x => F.energyDensity_nonneg A x
  linarith [abs_le.1 (h1 hA')]

/-- **The charge of the bubbles**: near each point a positive multiple of a quarter of `ν` is lost, if
the orders of the local groups divide `8 / ν`. -/
theorem Perturbation.IsQuietLimit.exists_integral_sub_eq (hB : P.IsQuietLimit τ ε₀ l A S B)
    (hM : S.Nonempty → HasIndexStep ν I M) (h : P.IsApproximateSolution 𝓠 τ l A) (hε : 0 < ε₀)
    (hε' : ε₀ ≤ 1 / 5) : ∃ m : S → ℕ, (∀ x, ν ∣ m x ∧ m x ≠ 0) ∧ ∀ᶠ n in l, ∃ A' Z K,
      IsCompact Z ∧ P.IsCutNear τ (A n) A' B Z K 1 ∧
        ∫ x, (F.chargeDensity (A n) x - F.chargeDensity A' x) ∂T.volume =
          Real.pi ^ 2 / 4 * (∑ᶠ x, m x : ℕ) := by
  have hA := h.isConnection
  have := hB.finite.to_subtype
  obtain ⟨C, hC⟩ := h.exists_energy_le
  obtain ⟨Λ, W, hΛ, hW, ⟨L, hL, hWL⟩, hv, hWn⟩ := QuaternionBundle.exists_nhdsSet_norm_le
    hB.finite (K := (P.bound : ℝ≥0∞) ^ 2) (by finiteness) (fun x _ => h.exists_norm_le x hε)
    (by positivity : 0 < ε₀ / 50)
  obtain ⟨U, hU, hUU⟩ := hB.finite.t2_separation
  choose V hVo hxV hVU hVc using fun x : S => QuaternionBundle.exists_isOpen_charge F
    (hM ⟨x, x.2⟩).1 ((hM ⟨x, x.2⟩).2 (lift (x : M))) ((hU x).2.mem_nhds (hU x).1)
  have hVV : Pairwise (Function.onFun Disjoint V) := fun x y hxy =>
    (hUU x.2 y.2 (Subtype.coe_injective.ne hxy)).mono (hVU x) (hVU y)
  obtain ⟨K, Z, -, hSZ, hZW', hn⟩ := hB.exists_isCutNear (ENNReal.ofReal (ε₀ / 100))
    (ENNReal.ofReal_pos.2 (by positivity)) (W ∩ ⋃ x, V x) (inter_mem hW
      ((isOpen_iUnion hVo).mem_nhdsSet.2 fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxV _⟩))
  have hZW := hZW'.trans inter_subset_left
  have hZV := hZW'.trans inter_subset_right
  obtain ⟨A', hA'⟩ := hn.choice
  have hZ : IsCompact Z := hL.of_isClosed_subset hA'.exists.choose_spec.isClosed (hZW.trans hWL)
  set c : ℝ := 6 * C + ε₀
  have h1 (x : S) : ∃ m ∈ {m ∈ Icc 1 ⌈c + ε₀⌉₊ | ν ∣ m}, ∀ᶠ n in l,
      ∫ y in V x, (F.chargeDensity (A n) y - F.chargeDensity (A' n) y) ∂T.volume =
        Real.pi ^ 2 / 4 * (m : ℕ) := by
    refine (Ultrafilter.eventually_exists_mem_iff
      ((finite_Icc _ _).subset (sep_subset _ _))).1 ?_
    have hZx : IsCompact (Z ∩ V x) := hZ.inter_of_subset_iUnion hVo hVV hZV x
    filter_upwards [hA', hC, hWn, hB.lt_lintegral x x.2 (Z ∩ V x)
      (inter_mem (mem_interior_iff_mem_nhds.1 (hSZ x.2)) ((hVo x).mem_nhds (hxV x)))]
      with n hA' hCn hFn hlt
    have he {D : M → FormSpace} (hD : F.IsConnection D) : ENNReal.ofReal
        (∫ y in Z ∩ V x, F.energyDensity D y ∂T.volume) =
          ∫⁻ y in Z ∩ V x, ENNReal.ofReal (F.energyDensity D y) ∂T.volume :=
      ofReal_integral_eq_lintegral_ofReal ((QuaternionBundle.continuous_energyDensity
        hD).continuousOn.integrableOn_compact hZx) (ae_of_all _ (F.energyDensity_nonneg D))
    have hvZ := (mul_le_mul' le_rfl
      (measure_mono ((inter_subset_left (t := V x)).trans hZW))).trans hv
    rw [add_mul] at hvZ
    have hv1 : ENNReal.ofReal (Λ ^ 2) * T.volume (Z ∩ V x) ≤ ENNReal.ofReal (ε₀ / 50) :=
      le_self_add.trans hvZ
    have h1 : Λ ^ 2 * T.volume.real (Z ∩ V x) ≤ ε₀ / 50 := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hv1
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
        ENNReal.toReal_ofReal (by positivity)] at h
    have h2 : ∫ y in Z ∩ V x, F.energyDensity (A n) y ∂T.volume ≤ c := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((he (hA n)).trans_le ?_)
      calc _ ≤ ∫⁻ y in Z ∩ V x, (6 * F.endDensity τ (A n) y + ENNReal.ofReal (24 * Λ ^ 2))
              ∂T.volume :=
            setLIntegral_mono' hZx.measurableSet fun y hy =>
              QuaternionBundle.energyDensity_le_of_norm_le hε.le hε' (hFn y (hZW hy.1))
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
    have h3 : ∫ y in Z ∩ V x, F.energyDensity (A' n) y ∂T.volume ≤ ε₀ / 8 := by
      refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((he hA'.isConnection).trans_le
        ((P.setLIntegral_energyDensity_le hA'.isConnection τ _).trans ?_))
      calc _ ≤ 3 * ENNReal.ofReal (ε₀ / 100) + (4 * ENNReal.ofReal (ε₀ / 100) ^ 2 +
            4 * ENNReal.ofReal (ε₀ / 50)) := by
            refine add_le_add (mul_le_mul' le_rfl ((lintegral_mono_set inter_subset_left).trans
              hA'.lintegral_le)) (add_le_add (mul_le_mul' le_rfl
                (pow_le_pow_left' ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans
                  (hA'.eLpNorm_error_le 2 (by simp [errorExponents]))) 2)) ?_)
            rw [mul_assoc]
            exact mul_le_mul' le_rfl (le_add_self.trans hvZ)
        _ ≤ ENNReal.ofReal (ε₀ / 8) := by
          rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_pow
            (by positivity), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
              (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by nlinarith)
    have h4 : ε₀ < ∫ y in Z ∩ V x, F.energyDensity (A n) y ∂T.volume := by
      refine (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le).1 (hlt.trans_le ?_)
      rw [he (hA n)]
      exact lintegral_mono fun x => (F.isEnergyPart_endDensity τ).le (A n) x
    obtain ⟨u, hu⟩ := hA'.exists_gauge
    obtain ⟨m, hνm, hm⟩ := hVc x (hA n) hA'.isConnection hZx inter_subset_right
      fun y hy => hu y fun h => hy.2 ⟨h, hy.1⟩
    obtain ⟨h5, h6⟩ := energy_le (hA n) hA'.isConnection hZx hε.le hε'
      (fun y hy => hFn y (hZW hy.1)) h1 h2 h3 (Eq.trans
        (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hVo x).measurableSet inter_subset_right
          fun y hy => sub_eq_zero.2 (hA'.chargeDensity_eq (hA n) fun h => hy.2 ⟨h, hy.1⟩).symm).symm
        hm)
    have hm0 : 0 < (m : ℝ) := by
      have h7 : 0 < Real.pi ^ 2 / 4 * (m : ℝ) := by linarith
      exact pos_of_mul_pos_right h7 (by positivity)
    lift m to ℕ using (Int.cast_pos.1 hm0).le
    rw [Int.cast_natCast] at hm h5 hm0
    have h8 : 1 ≤ Real.pi ^ 2 / 4 := by nlinarith [Real.pi_gt_three]
    have h9 : (m : ℝ) ≤ c + ε₀ := by linarith [le_mul_of_one_le_left hm0.le h8]
    exact ⟨m, ⟨⟨Nat.cast_pos.1 hm0, Nat.cast_le.1 (h9.trans (Nat.le_ceil _))⟩,
      Int.natCast_dvd_natCast.1 hνm⟩, hm⟩
  choose m hm hmn using h1
  refine ⟨m, fun x => ⟨(hm x).2, Nat.one_le_iff_ne_zero.1 (hm x).1.1⟩, ?_⟩
  filter_upwards [hA', eventually_all.2 hmn] with n hA' hn
  have h0 {y : M} (hy : y ∉ Z) : F.chargeDensity (A n) y - F.chargeDensity (A' n) y = 0 :=
    sub_eq_zero.2 (hA'.chargeDensity_eq (hA n) hy).symm
  have hi : Integrable (fun y => F.chargeDensity (A n) y - F.chargeDensity (A' n) y) T.volume :=
    ((QuaternionBundle.continuous_chargeDensity (hA n)).sub
      (QuaternionBundle.continuous_chargeDensity hA'.isConnection)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hZ fun y => h0)
  refine ⟨A' n, Z, K, hZ, hA'.mono (ENNReal.ofReal_le_one.2 (by linarith)), ?_⟩
  have := Fintype.ofFinite S
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => h0 fun h => hy (hZV h),
    integral_iUnion_fintype (fun x => (hVo x).measurableSet) hVV fun x => hi.integrableOn,
    finsum_eq_sum_of_fintype, Finset.sum_congr rfl fun x _ => hn x]
  push_cast
  rw [Finset.mul_sum]

omit [T2Space M] [I.Boundaryless] in
/-- A connection which is close to `B` modulo gauge transformations is in the class of `B`. -/
theorem QuaternionBundle.InClass.of_isClose {A : M → FormSpace} {K : Set M} {δ : ℝ≥0∞}
    (h : ∃ g ∈ F.gaugeGroup, T.IsClose K (F.gaugeTransform g A) B δ) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hδ : δ ≠ ⊤) : F.InClass B A := by
  obtain ⟨g, hg, h1⟩ := h
  exact ⟨g, hg, ⟨((QuaternionBundle.stronglyMeasurable_gaugeTransform hg.1
    hA.1.stronglyMeasurable).sub hB.1.stronglyMeasurable).aestronglyMeasurable,
      (h1.eLpNorm_le 2 (by simp)).trans_lt hδ.lt_top⟩, h1.exists_norm_le⟩

omit [T2Space M] [I.Boundaryless] in
/-- A connection which is cut off near `B` is in the class of `B`. -/
theorem Perturbation.IsCutNear.inClass {A A' : M → FormSpace} {Z K : Set M} {δ : ℝ≥0∞}
    (h : P.IsCutNear τ A A' B Z K δ) (hB : F.IsConnection B) (hδ : δ ≠ ⊤) : F.InClass B A' :=
  .of_isClose h.exists_isClose h.isConnection hB hδ

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {Φ : κ → T.End J}

omit [T2Space M] in
/-- **The energy of connections between two times.** -/
theorem Perturbation.hasBoundedEnergy (P : Perturbation F) (hΦ : IsEndSystem τ Φ)
    {A : M → FormSpace} (hA : F.IsConnection A) (h : ∫⁻ x, F.endDensity τ A x ∂T.volume ≠ ⊤)
    (hP : eLpNorm (P.equation A) 2 T.volume ≠ ⊤) : F.HasBoundedEnergy τ A := by
  obtain ⟨C, hC⟩ := hΦ.exists_volume_Icc_le
  set K : ℝ≥0∞ := 3 * ∫⁻ x, F.endDensity τ A x ∂T.volume +
    (4 * eLpNorm (P.equation A) 2 T.volume ^ 2 + 4 * P.bound ^ 2 * C)
  have hK : K ≠ ⊤ := by finiteness
  refine ⟨K.toReal, (eventually_ge_atTop 1).mono fun n hn => ?_⟩
  have h1 := P.setLIntegral_energyDensity_le hA τ {x | τ x ∈ Icc (n : ℝ) (n + 1)}
  have h2 : T.volume {x | τ x ∈ Icc (n : ℝ) (n + 1)} ≤ C := by
    refine (measure_mono fun x hx => ?_).trans ((hC n (n + 1)).trans_eq (by simp))
    exact ⟨(Nat.cast_pos.2 hn).trans_le hx.1, hx⟩
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (F.energyDensity_nonneg A))
    (QuaternionBundle.continuous_energyDensity hA).aestronglyMeasurable]
  refine ENNReal.toReal_mono hK (h1.trans (add_le_add ?_ (add_le_add ?_ ?_)))
  · exact mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
  · exact mul_le_mul' le_rfl (pow_le_pow_left' (eLpNorm_mono_measure _ Measure.restrict_le_self) 2)
  · exact mul_le_mul' le_rfl h2

/-- **The charges of the connections and of their limit.**  Four times the charge which is lost is a
multiple of `ν`, and zero only if the energy concentrates nowhere. -/
theorem Perturbation.IsQuietLimit.exists_charge_eq (hB : P.IsQuietLimit τ ε₀ l A S B)
    (hΦ : IsEndSystem τ Φ) (hM : S.Nonempty → HasIndexStep ν I M)
    (h : P.IsApproximateSolution 𝓠 τ l A) (hε : 0 < ε₀) (hε' : ε₀ ≤ 1 / 5)
    (hBE : F.HasBoundedEnergy τ B) (hBi : Integrable (F.chargeDensity B) T.volume) :
    ∃ m : ℕ, ν ∣ m ∧ (m = 0 ↔ S = ∅) ∧ ∀ᶠ n in l,
      Integrable (F.chargeDensity (A n)) T.volume → F.charge (A n) = F.charge B + m / 4 := by
  obtain ⟨m, hm, hn⟩ := hB.exists_integral_sub_eq hM h hε hε'
  obtain ⟨C, hC⟩ := h.exists_energy_le
  have := hB.finite.fintype
  rw [finsum_eq_sum_of_fintype] at hn
  refine ⟨∑ x, m x, Finset.dvd_sum fun x _ => (hm x).1, ⟨fun h0 => ?_, ?_⟩, ?_⟩
  · exact eq_empty_of_forall_notMem fun x hx =>
      (hm ⟨x, hx⟩).2 (Finset.sum_eq_zero_iff.1 h0 _ (Finset.mem_univ _))
  · rintro rfl
    simp
  filter_upwards [hn, hC] with n ⟨A', Z, K, hZ, hA', h1⟩ hCn hi
  have hA := h.isConnection n
  have hBc := hB.isSolution.isConnection
  obtain ⟨g, hg, h2⟩ := hA'.inClass hBc ENNReal.one_ne_top
  have hi' : Integrable (F.chargeDensity A') T.volume := by
    refine (hi.sub (((QuaternionBundle.continuous_chargeDensity hA).sub
      (QuaternionBundle.continuous_chargeDensity hA'.isConnection)).integrable_of_hasCompactSupport
        (HasCompactSupport.intro hZ fun x hx => ?_))).congr
          (ae_of_all _ fun x => sub_sub_cancel _ _)
    exact sub_eq_zero.2 (hA'.chargeDensity_eq hA hx).symm
  have hE' : F.HasBoundedEnergy τ A' := by
    refine P.hasBoundedEnergy hΦ hA'.isConnection ?_
      ((hA'.eLpNorm_error_le 2 (by simp [errorExponents])).trans_lt ENNReal.one_lt_top).ne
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
  rw [← h4, QuaternionBundle.charge, QuaternionBundle.charge, sub_eq_iff_eq_add'.1 h1]
  field_simp

end FurtherProofs.Orbifold
