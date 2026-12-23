/-
The energy in a flat tube about a thin circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.CurvatureSection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ShellInequality

/-!
# The energy in a flat tube about a thin circle

An approximate solution which is given off the part of a flat tube near the axis, and whose charge
there is not negative, has small energy in the tube and is near the rigid connection.  The tube is
cut into many shells.  The energy is bounded, so it is small in one of them, and then it is small in
the whole tube.

## Main results

* `FurtherProofs.InstantonKnot.FlatTube.exists_energy_le`: the energy is small.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

/-- If a bounded quantity `S`, at least the sum of many parts, is small whenever one of the parts is
small, then it is small. -/
private theorem exists_forall_le_of_sum_le {C δ₀ : ℝ} (Λ : ℝ) (hC : 0 ≤ C) (hδ₀ : 0 < δ₀) :
    ∃ m : ℕ, 0 < m ∧ ∃ δ > 0, ∀ (E : ℕ → ℝ) (S ε : ℝ), (∀ k < m, 0 ≤ E k) →
      ∑ k ∈ Finset.range m, E k ≤ S → S ≤ Λ → 0 ≤ ε → ε ≤ δ →
      (∀ k < m, E k ≤ δ₀ → S ≤ C * (E k + ε)) → S ≤ 2 * C * ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (max (2 * C) ((2 * C + 1) * (|Λ| / δ₀)))
  have h1 : 2 * C < m := (le_max_left _ _).trans_lt hm
  have hm0 : (0 : ℝ) < m := (by positivity : (0 : ℝ) ≤ 2 * C).trans_lt h1
  have h2 : (2 * C + 1) * (|Λ| / m) ≤ δ₀ := by
    have h := ((le_max_right _ _).trans_lt hm).le
    rw [← mul_div_assoc, div_le_iff₀ hδ₀] at h
    rw [← mul_div_assoc, div_le_iff₀ hm0]
    linarith
  refine ⟨m, Nat.cast_pos.1 hm0, δ₀ / (2 * C + 1), by positivity, fun E S ε hE hS hΛ hε hδ h => ?_⟩
  have h3 : (2 * C + 1) * ε ≤ δ₀ := by
    rw [le_div_iff₀ (by positivity)] at hδ
    linarith
  replace hE : ∀ k ∈ Finset.range m, 0 ≤ E k := fun k hk => hE k (Finset.mem_range.1 hk)
  have hS0 : 0 ≤ S := (Finset.sum_nonneg hE).trans hS
  obtain ⟨k, hk, hkE⟩ : ∃ k ∈ Finset.range m, E k ≤ S / m := by
    refine Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 (Nat.cast_pos.1 hm0).ne') ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hm0.ne']
    exact hS
  have h4 : E k ≤ |Λ| / m := hkE.trans (by gcongr; exact hΛ.trans (le_abs_self Λ))
  have h5 : 0 ≤ |Λ| / m := by positivity
  have h6 : 0 ≤ C * (|Λ| / m) := by positivity
  have h7 : S ≤ δ₀ := by
    refine (h k (Finset.mem_range.1 hk) (by linarith)).trans ?_
    linarith [mul_le_mul_of_nonneg_left h4 hC]
  have h8 := Finset.sum_le_sum fun j hj => h j (Finset.mem_range.1 hj) <|
    ((Finset.single_le_sum hE hj).trans hS).trans h7
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h8
  have h9 : (m : ℝ) * S ≤ m * (2 * C * ε) := by
    linarith [mul_le_mul_of_nonneg_left hS hC, mul_le_mul_of_nonneg_right h1.le hS0]
  exact le_of_mul_le_mul_left h9 hm0

/-- The estimate for the energy `G s` and the charge `c s` up to the distance `s` from the axis. -/
private theorem exists_sub_le {C e₀ : ℝ} (hC : 0 ≤ C) (he₀ : 0 < e₀) :
    ∃ κ > 0, ∃ δ > 0, ∃ C' ≥ 0, ∀ {G c : ℝ → ℝ} {r r₀ ε : ℝ}, 0 < r → r ≤ κ * r₀ → 0 ≤ ε → ε ≤ δ →
      (∀ s s', r ≤ s → s ≤ s' → s' ≤ r₀ →
        0 ≤ G s' - G s ∧ 2 * (c s' - c s) ≤ G s' - G s ∧ G s' - G s ≤ ε + 2 * (c s' - c s)) →
      -ε ≤ c r → c r₀ ≤ Real.pi ^ 2 / 2 + 1 + ε →
      (∀ s, 2 * r ≤ s → 32 * s ≤ r₀ → G (32 * s) - G (s / 2) ≤ e₀ → |c (8 * s)| ≤ Real.pi ^ 2 →
        |c (8 * s)| ≤ C * (G (32 * s) - G (s / 2) + ε) ∧
        G r₀ - G (8 * s) ≤ C * (G (32 * s) - G (s / 2) + ε)) →
      64 * r ≤ r₀ ∧ |c (16 * r)| ≤ Real.pi ^ 2 ∧ G r₀ - G r ≤ e₀ ∧ |c r| ≤ C' * ε ∧
        G r₀ - G r ≤ C' * ε := by
  obtain ⟨m, hm, δ, hδ, h⟩ := exists_forall_le_of_sum_le (C := 3 * C + 3) (Real.pi ^ 2 + 7)
    (by positivity) he₀
  refine ⟨(64 ^ m)⁻¹, by positivity, min (min δ (1 / 2)) (e₀ / (2 * (3 * C + 3))), by positivity,
    C * (2 * (3 * C + 3) + 1) + 2 * (3 * C + 3) + 1, by positivity,
    fun {G c r r₀ ε} hr hκ hε hεδ hG hc hc' H => ?_⟩
  have hε1 : ε ≤ 1 / 2 := hεδ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hπ : 4 ≤ Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at hκ
  have hpow (k : ℕ) (hk : k ≤ m) : r * 64 ^ k ≤ r₀ := hκ.trans' (by gcongr; norm_num)
  have hpow' (k : ℕ) : r ≤ r * 64 ^ k := le_mul_of_one_le_right hr.le (one_le_pow₀ (by norm_num))
  have hr0 : r ≤ r₀ := (hpow' 0).trans (hpow 0 m.zero_le)
  have hcs (s : ℝ) (hs : r ≤ s) (hs' : s ≤ r₀) : |c s| ≤ Real.pi ^ 2 := by
    have h1 := hG r s le_rfl hs hs'
    have h2 := hG s r₀ hs hs' le_rfl
    rw [abs_le]
    constructor <;> linarith
  have hS := hG r r₀ le_rfl hr0 le_rfl
  have hk (k : ℕ) (hk : k < m) (he : G (r * 64 ^ (k + 1)) - G (r * 64 ^ k) ≤ e₀) :
      |c (16 * (r * 64 ^ k))| ≤ C * (G (r * 64 ^ (k + 1)) - G (r * 64 ^ k) + ε) ∧
      G r₀ - G r ≤ (3 * C + 3) * (G (r * 64 ^ (k + 1)) - G (r * 64 ^ k) + ε) := by
    have h0 := hpow (k + 1) hk
    have h0' := hpow' k
    rw [pow_succ] at h0
    have h1 := H (2 * (r * 64 ^ k)) (by linarith) (by linarith)
    rw [show 32 * (2 * (r * 64 ^ k)) = r * 64 ^ (k + 1) by ring,
      show 2 * (r * 64 ^ k) / 2 = r * 64 ^ k by ring,
      show 8 * (2 * (r * 64 ^ k)) = 16 * (r * 64 ^ k) by ring] at h1
    have h2 := h1 he (hcs _ (by linarith) (by linarith))
    have h3 := hG r (16 * (r * 64 ^ k)) le_rfl (by linarith) (by linarith)
    have h4 := hG (r * 64 ^ k) (r * 64 ^ (k + 1)) h0' (by rw [pow_succ]; linarith) (hpow _ hk)
    refine ⟨h2.1, ?_⟩
    linarith [le_abs_self (c (16 * (r * 64 ^ k)))]
  have h1 : G r₀ - G r ≤ 2 * (3 * C + 3) * ε := by
    refine h (fun k => G (r * 64 ^ (k + 1)) - G (r * 64 ^ k)) _ ε (fun k hk => ?_) ?_ (by linarith)
      hε (hεδ.trans ((min_le_left _ _).trans (min_le_left _ _))) fun k hk' he => (hk k hk' he).2
    · exact (hG _ _ (hpow' k) (by rw [pow_succ]; linarith [hpow' k]) (hpow _ hk)).1
    · rw [Finset.sum_range_sub (fun k => G (r * 64 ^ k)), pow_zero, mul_one]
      linarith [(hG _ _ (hpow' m) (hpow m le_rfl) le_rfl).1]
  have h64 : 64 * r ≤ r₀ := by linarith [hpow 1 hm]
  have h2 := hk 0 hm
  have h3 := hG (64 * r) r₀ (by linarith) h64 le_rfl
  have h4 := hG r (16 * r) le_rfl (by linarith) (by linarith)
  have h5 : 2 * (3 * C + 3) * ε ≤ e₀ := by
    have h6 := hεδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h6
    linarith
  rw [show r * 64 ^ (0 + 1) = 64 * r by ring, show r * 64 ^ 0 = r by ring] at h2
  replace h2 := (h2 (by linarith)).1
  have h6 := mul_le_mul_of_nonneg_left (show G (64 * r) - G r + ε ≤ (2 * (3 * C + 3) + 1) * ε by
    linarith) hC
  have h7 : 0 ≤ C * (2 * (3 * C + 3) + 1) * ε := by positivity
  have h8 : 0 ≤ 2 * (3 * C + 3) * ε := by positivity
  refine ⟨h64, hcs _ (by linarith) (by linarith), h1.trans h5, abs_le.2 ⟨?_, ?_⟩, ?_⟩
  · linarith
  · linarith [le_abs_self (c (16 * r))]
  · linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]

section Rigid

variable {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {ℓ c ρ r₀ η C : ℝ} {U : FlatTube T ℓ c (-1) ρ} {F : QuaternionBundle T}
  {τ : (M → FormSpace) → M → FormSpace} {A B : M → FormSpace}

/-- The square of the equation is continuous. -/
theorem IsRigid.continuous_equation (h : U.IsRigid F τ B r₀ η C) (hA : F.IsConnection A) :
    Continuous fun x => ∑ i : Fin 3, ‖F.selfDualCurvature A i x + τ A x i.succ‖ ^ 2 := by
  have h1 := ((QuaternionBundle.isSmooth_selfDualCurvature hA.1).add
    (h.isSmooth_term hA)).continuous_norm.pow 2
  refine h1.congr fun x => (PiLp.norm_sq_eq_of_L2 _ _).trans ?_
  rw [Fin.sum_univ_succ]
  simp [selfDualForm, h.term_apply_zero hA]

variable [T2Space M] [CompactSpace M]

/-- The energy between two distances from the axis, and the charge there. -/
theorem IsRigid.energy_sub (h : U.IsRigid F τ B r₀ η C) (hℓ : 0 < ℓ) (hρ : r₀ < ρ)
    (hA : F.IsConnection A) {r ε s s' : ℝ} (hg : ∫ x in (U.core r)ᶜ, ∑ i : Fin 3,
      ‖F.selfDualCurvature A i x + τ A x i.succ‖ ^ 2 ∂T.volume ≤ ε)
    (hs : r ≤ s) (hs' : s ≤ s') (hr : s' ≤ r₀) :
    ∫ x in U.core s' \ U.core s, F.energyDensity A x ∂T.volume =
      ∫ x in U.core s', F.energyDensity A x ∂T.volume -
        ∫ x in U.core s, F.energyDensity A x ∂T.volume ∧
    2 * (∫ x in U.core s', F.chargeDensity A x ∂T.volume -
        ∫ x in U.core s, F.chargeDensity A x ∂T.volume) ≤
      ∫ x in U.core s' \ U.core s, F.energyDensity A x ∂T.volume ∧
    ∫ x in U.core s' \ U.core s, F.energyDensity A x ∂T.volume ≤
      ε + 2 * (∫ x in U.core s', F.chargeDensity A x ∂T.volume -
        ∫ x in U.core s, F.chargeDensity A x ∂T.volume) := by
  have hm (t : ℝ) (ht : t ≤ r₀) : MeasurableSet (U.core t) :=
    (U.isCompact_core hℓ neg_one_lt_zero (ht.trans_lt hρ)).isClosed.measurableSet
  have hi {f : M → ℝ} (hf : Continuous f) (D : Set M) : IntegrableOn f D T.volume :=
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)).integrableOn
  have he := QuaternionBundle.continuous_energyDensity hA
  have hq := QuaternionBundle.continuous_chargeDensity hA
  have h1 := setIntegral_sdiff (hm s (hs'.trans hr)) (hi he (U.core s')) (U.core_mono hs')
  have h2 := setIntegral_sdiff (hm s (hs'.trans hr)) (hi hq (U.core s')) (U.core_mono hs')
  refine ⟨h1, ?_, ?_⟩
  · rw [← h2, ← integral_const_mul]
    refine integral_mono ((hi hq _).const_mul 2) (hi he _) fun x => ?_
    have h3 : 0 ≤ ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 := by positivity
    linarith [F.energyDensity_eq A x]
  · rw [← h2, ← integral_const_mul, ← sub_le_iff_le_add, ← integral_sub (hi he _)
      ((hi hq _).const_mul 2)]
    refine le_trans (le_of_eq ?_) ((setIntegral_mono_set (hi (h.continuous_equation hA) _)
      (ae_of_all _ fun x => by positivity)
      (show U.core s' \ U.core s ⊆ (U.core r)ᶜ from fun x hx hx' =>
        hx.2 (U.core_mono hs hx')).eventuallyLE).trans hg)
    refine setIntegral_congr_fun ((hm s' hr).diff (hm s (hs'.trans hr))) fun x hx => ?_
    simp [F.energyDensity_eq A x, h.term_eq_zero hA (U.core_mono hr hx.1)]

/-- The charge near the axis is bounded. -/
theorem IsRigid.integral_core_le (h : U.IsRigid F τ B r₀ η C) (hℓ : 0 < ℓ) (hρ : r₀ < ρ)
    (hA : F.IsConnection A) {r ε : ℝ} (hg : ∫ x in (U.core r)ᶜ, ∑ i : Fin 3,
      ‖F.selfDualCurvature A i x + τ A x i.succ‖ ^ 2 ∂T.volume ≤ ε) (hr : r ≤ r₀) :
    ∫ x in U.core r₀, F.chargeDensity A x ∂T.volume ≤ Real.pi ^ 2 / 2 + 1 + ε := by
  have hi {f : M → ℝ} (hf : Continuous f) : Integrable f T.volume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hq {A : M → FormSpace} (hA : F.IsConnection A) :=
    hi (QuaternionBundle.continuous_chargeDensity hA)
  have hg' := h.continuous_equation hA
  have ht : Continuous fun x => ‖τ A x‖ ^ 2 := (h.isSmooth_term hA).continuous_norm.pow 2
  have h1 := (QuaternionBundle.integral_chargeDensity_sub_eq_zero hA h.isConnection
    (HasCompactSupport.of_compactSpace _)).2
  rw [integral_sub (hq h.isConnection) (hq hA), ← integral_add_compl
    (U.isCompact_core hℓ neg_one_lt_zero hρ).isClosed.measurableSet (hq hA)] at h1
  have h2 : -∫ x in (U.core r₀)ᶜ, F.chargeDensity A x ∂T.volume ≤ ε + 1 := by
    rw [← integral_neg]
    refine (integral_mono (hq hA).neg.integrableOn ((hi hg').add (hi ht)).integrableOn
      fun x => ?_).trans ?_
    · have h3 := F.energyDensity_eq A x
      have h4 := F.energyDensity_nonneg A x
      have h5 : ∑ i : Fin 3, ‖τ A x i.succ‖ ^ 2 ≤ ‖τ A x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
        exact le_add_of_nonneg_left (sq_nonneg _)
      have h6 : ∑ i, ‖F.selfDualCurvature A i x‖ ^ 2 ≤
          ∑ i : Fin 3, (2 * ‖F.selfDualCurvature A i x + τ A x i.succ‖ ^ 2 +
            2 * ‖τ A x i.succ‖ ^ 2) := Finset.sum_le_sum fun i _ => by
        have h7 := norm_sub_le (F.selfDualCurvature A i x + τ A x i.succ) (τ A x i.succ)
        rw [add_sub_cancel_right] at h7
        linarith [pow_le_pow_left₀ (norm_nonneg _) h7 2, sq_nonneg
          (‖F.selfDualCurvature A i x + τ A x i.succ‖ - ‖τ A x i.succ‖)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h6
      simp only [Pi.neg_apply, Pi.add_apply]
      linarith
    · rw [integral_add' (hi hg').integrableOn (hi ht).integrableOn]
      refine add_le_add ((setIntegral_mono_set (hi hg').integrableOn
        (ae_of_all _ fun x => by positivity)
        (compl_subset_compl.2 (U.core_mono hr)).eventuallyLE).trans hg) ?_
      exact (setIntegral_le_integral (hi ht) (ae_of_all _ fun x => by positivity)).trans
        (h.integral_norm_term_sq_le hA)
  linarith [h.integral_chargeDensity_le]

end Rigid

variable (I : ModelWithCorners ℝ E H) [I.Boundaryless] (M : Type*) [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M]
  [BorelSpace M]

/-- **An approximate solution off a thin circle** has small energy in the tube about the circle and
is near the rigid connection. -/
theorem exists_energy_le (η C K e₀ : ℝ) (hη : 0 < η) (he₀ : 0 < e₀) : ∃ κ > 0, ∃ δ > 0, ∃ C' : ℝ,
    ∀ {T : MetricFrame I M 4} {ℓ c ρ r₀ r ε : ℝ} {U : FlatTube T ℓ c (-1) ρ}
      {F : QuaternionBundle T} {τ : (M → FormSpace) → M → FormSpace} {A B : M → FormSpace},
      U.IsRigid F τ B r₀ η C → 0 < ℓ → 0 < c → r₀ < ρ → 0 < r → r ≤ κ * r₀ → F.IsConnection A →
      0 ≤ ε → ε ≤ δ →
      ∫ x in (U.core r)ᶜ, ∑ i : Fin 3,
        ‖F.selfDualCurvature A i x + τ A x i.succ‖ ^ 2 ∂T.volume ≤ ε →
      -ε ≤ ∫ x in U.core r, F.chargeDensity A x ∂T.volume →
      (∀ s, 2 * r ≤ s → 32 * s ≤ r₀ → ∀ e ≤ e₀,
        ∫ x in U.core (32 * s) \ U.core (s / 2), F.energyDensity A x ∂T.volume ≤ e →
        ∃ φ : ℝ → ℝ, U.IsShellBound F A s φ ∧ (∀ x, φ x ^ 2 ≤ K * (e + ε)) ∧
          s⁻¹ * ∫ x in (0 : ℝ)..ℓ, φ x ^ 2 ≤ K * (e + ε)) →
      |∫ x in U.core r, F.chargeDensity A x ∂T.volume| ≤ C' * ε ∧
      ∫ x in U.core r₀ \ U.core r, F.energyDensity A x ∂T.volume ≤ C' * ε ∧
      ∃ u ∈ F.gaugeGroup, ∫ x in (U.core (16 * r))ᶜ,
        ‖F.gaugeTransform u A x - B x‖ ^ 4 ∂T.volume ≤ C' * ε ^ 2 := by
  obtain ⟨δ₁, hδ₁, C₁, h1⟩ := exists_energy_le_of_isShellBound I M η C hη
  let b : ℝ := min e₀ (min δ₁ (δ₁ ^ 2) / (2 * (|K| + 1)))
  have hb : 0 < b := by positivity
  have hD : 0 ≤ |C₁| * (|K| + 1) := by positivity
  obtain ⟨κ, hκ, δ₂, hδ₂, C', hC', h2⟩ := exists_sub_le hD hb
  refine ⟨min κ 1, lt_min hκ one_pos, min δ₂ b, lt_min hδ₂ hb,
    C' + |C₁| * ((|K| + 1) * (C' + 1)) ^ 2,
    fun {T ℓ c ρ r₀ r ε U F τ A B} hU hℓ hc₀ hρ hr hrκ hA hε hεδ hg hc hs => ?_⟩
  have hr₀ : 0 < r₀ := (mul_pos_iff_of_pos_left (lt_min hκ one_pos)).1 (hr.trans_le hrκ)
  have hrr : r ≤ r₀ := hrκ.trans (mul_le_of_le_one_left hr₀.le (min_le_right _ _))
  replace hrκ : r ≤ κ * r₀ := hrκ.trans (by gcongr; exact min_le_left _ _)
  let G (s : ℝ) : ℝ := ∫ x in U.core s, F.energyDensity A x ∂T.volume
  let c (s : ℝ) : ℝ := ∫ x in U.core s, F.chargeDensity A x ∂T.volume
  have hG (s s' : ℝ) (h : r ≤ s) (h' : s ≤ s') (h0 : s' ≤ r₀) :
      0 ≤ G s' - G s ∧ 2 * (c s' - c s) ≤ G s' - G s ∧ G s' - G s ≤ ε + 2 * (c s' - c s) := by
    have h3 := hU.energy_sub hℓ hρ hA hg h h' h0
    exact ⟨(integral_nonneg (F.energyDensity_nonneg A)).trans_eq h3.1, h3.1 ▸ h3.2.1,
      h3.1 ▸ h3.2.2⟩
  have key (s : ℝ) (h : 2 * r ≤ s) (h0 : 32 * s ≤ r₀) (hb : G (32 * s) - G (s / 2) ≤ b)
      (hπ : |c (8 * s)| ≤ Real.pi ^ 2) :
      |c (8 * s)| ≤ |C₁| * (|K| + 1) * (G (32 * s) - G (s / 2) + ε) ∧
      G r₀ - G (8 * s) ≤ |C₁| * (|K| + 1) * (G (32 * s) - G (s / 2) + ε) ∧
      ∃ u ∈ F.gaugeGroup, ∫ x in (U.core (8 * s))ᶜ, ‖F.gaugeTransform u A x - B x‖ ^ 4 ∂T.volume ≤
        |C₁| * ((|K| + 1) * (G (32 * s) - G (s / 2) + ε)) ^ 2 := by
    have hs0 : 0 < s := by linarith
    obtain ⟨φ, hφ, hφK, hφi⟩ := hs s h h0 _ (hb.trans (min_le_left _ _))
      (hU.energy_sub hℓ hρ hA hg (by linarith) (by linarith) h0).1.le
    have ha := (hG (s / 2) (32 * s) (by linarith) (by linarith) h0).1
    set a : ℝ := G (32 * s) - G (s / 2) + ε
    have hεa : ε ≤ a := le_add_of_nonneg_left ha
    have ha0 : 0 ≤ a := hε.trans hεa
    have hKa : K * a ≤ (|K| + 1) * a := by gcongr; linarith [le_abs_self K]
    have hab : (|K| + 1) * a ≤ min δ₁ (δ₁ ^ 2) := by
      have h4 := hb.trans (min_le_right _ _)
      have h5 := hεδ.trans ((min_le_right _ _).trans (min_le_right _ _))
      rw [le_div_iff₀ (by positivity)] at h4 h5
      linarith
    have h4 : ∫ x in (U.core (8 * s))ᶜ, ∑ i : Fin 3,
        ‖F.selfDualCurvature A i x + τ A x i.succ‖ ^ 2 ∂T.volume ≤ (|K| + 1) * a :=
      (setIntegral_mono_set ((hU.continuous_equation hA).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn (ae_of_all _ fun x => by positivity)
        (compl_subset_compl.2 (U.core_mono (by linarith))).eventuallyLE).trans
        (hg.trans (hεa.trans (le_mul_of_one_le_left ha0 (by linarith [abs_nonneg K]))))
    have h5 : C₁ * ((|K| + 1) * a) ≤ |C₁| * (|K| + 1) * a := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    obtain ⟨h6, h7, u, hu, h8⟩ := h1 hU hℓ hc₀ hρ hs0 (by linarith) hA hφ (fun x =>
      (abs_le_of_sq_le_sq' ((hφK x).trans (hKa.trans (hab.trans (min_le_right _ _)))) hδ₁.le).2)
      (hab.trans (min_le_left _ _)) (hφi.trans hKa) h4 hπ
    exact ⟨h6.trans h5, ((hU.energy_sub hℓ hρ hA hg (by linarith) (by linarith)
      le_rfl).1.symm.trans_le h7).trans h5, u, hu, h8.trans (by gcongr; exact le_abs_self _)⟩
  obtain ⟨h64, hπ, hSb, hcr, hS⟩ := h2 hr hrκ hε (hεδ.trans (min_le_left _ _)) hG hc
    (hU.integral_core_le hℓ hρ hA hg hrr) fun s h h' hb' hπ' =>
      ⟨(key s h h' hb' hπ').1, (key s h h' hb' hπ').2.1⟩
  have h3 := (hG (64 * r) r₀ (by linarith) h64 le_rfl).1
  have h4 := key (2 * r) le_rfl (by linarith)
  rw [show 32 * (2 * r) = 64 * r by ring, show 2 * r / 2 = r by ring,
    show 8 * (2 * r) = 16 * r by ring] at h4
  obtain ⟨-, -, u, hu, h5⟩ := h4 (by linarith) hπ
  have h6 : C' * ε ≤ (C' + |C₁| * ((|K| + 1) * (C' + 1)) ^ 2) * ε := by
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  have h7 : 0 ≤ G (64 * r) - G r := (hG r (64 * r) le_rfl (by linarith) h64).1
  have h8 : G (64 * r) - G r + ε ≤ (C' + 1) * ε := by linarith
  refine ⟨hcr.trans h6, ?_, u, hu, h5.trans ?_⟩
  · exact (hU.energy_sub hℓ hρ hA hg le_rfl hrr le_rfl).1.trans_le (hS.trans h6)
  · calc |C₁| * ((|K| + 1) * (G (64 * r) - G r + ε)) ^ 2
        ≤ |C₁| * ((|K| + 1) * ((C' + 1) * ε)) ^ 2 := by gcongr
      _ = |C₁| * ((|K| + 1) * (C' + 1)) ^ 2 * ε ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        exact le_add_of_nonneg_left hC'

end FurtherProofs.InstantonKnot.FlatTube
