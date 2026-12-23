/-
Solutions off a thin tube about a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ShellBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.ShellSum

/-!
# Solutions off a thin tube

Let a connection on a rigid closed four-manifold solve the equation off a thin tube about a circle.
If the charge in the tube is not negative, the connection is flat in the rest of the tube of fixed
radius, and off the thin tube it is the rigid connection, up to a gauge transformation.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.exists_eq_of_solution`.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [I.Boundaryless] (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **A solution off a thin tube is the rigid connection.** -/
theorem exists_eq_of_solution (η C : ℝ) (hη : 0 < η) : ∃ κ > 0,
    ∀ {T : MetricFrame I M 4} {ℓ c ρ r₀ r : ℝ} {U : FlatTube T ℓ c (-1) ρ}
      {F : QuaternionBundle T} {τ : (M → FormSpace) → M → FormSpace} {A B : M → FormSpace},
      U.IsRigid F τ B r₀ η C → r₀ ≤ ℓ → 0 < c → r₀ < ρ → 0 < r → r ≤ κ * r₀ →
      F.IsConnection A →
      (∀ x ∉ U.core r, ∀ i : Fin 3, F.selfDualCurvature A i x + τ A x i.succ = 0) →
      0 ≤ ∫ x in U.core r, F.chargeDensity A x ∂T.volume →
      ∫ x in U.core r, F.chargeDensity A x ∂T.volume = 0 ∧
      (∀ x ∈ U.core r₀, x ∉ U.core r → ∀ i j, F.curvature A i j x = 0) ∧
      ∃ u ∈ F.gaugeGroup, ∀ x ∉ U.core (16 * r), F.gaugeTransform u A x = B x := by
  obtain ⟨e₀, he₀, K, hK⟩ := exists_isShellBound I M
  obtain ⟨κ, hκ, δ, hδ, C', h⟩ := exists_energy_le I M η C K e₀ hη he₀
  refine ⟨min κ (1 / 16), by positivity, ?_⟩
  intro T ℓ c ρ r₀ r U F τ A B hR hℓ hc0 hr₀ hr hrκ hA hs hq
  have hr₀0 : 0 < r₀ := pos_of_mul_pos_right (hr.trans_le hrκ) (by positivity)
  have hr16 : 16 * r ≤ r₀ := by
    have := mul_le_mul_of_nonneg_right (min_le_right κ (1 / 16)) hr₀0.le
    linarith
  have hrr₀ : r < r₀ := by linarith
  have hℓ0 : 0 < ℓ := hr₀0.trans_le hℓ
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  have hc (s : ℝ) (hs : s < ρ) : IsCompact (U.core s) := U.isCompact_core hℓ0 (by norm_num) hs
  have h0 : ∫ x in (U.core r)ᶜ, ∑ i : Fin 3,
      ‖F.selfDualCurvature A i x + τ A x i.succ‖ ^ 2 ∂T.volume ≤ 0 := by
    rw [setIntegral_congr_fun (g := fun _ => 0) (hc r (hrr₀.trans hr₀)).measurableSet.compl
      fun x hx => by simp [hs x hx]]
    simp
  -- the shells on which the energy is small
  have hsh : ∀ s, 2 * r ≤ s → 32 * s ≤ r₀ → ∀ e ≤ e₀,
      ∫ x in U.core (32 * s) \ U.core (s / 2), F.energyDensity A x ∂T.volume ≤ e →
      ∃ φ : ℝ → ℝ, U.IsShellBound F A s φ ∧ (∀ x, φ x ^ 2 ≤ K * (e + 0)) ∧
        s⁻¹ * ∫ x in (0 : ℝ)..ℓ, φ x ^ 2 ≤ K * (e + 0) := by
    intro s hs1 hs2 e he hse
    have h4 : ∀ x ∈ U.core (32 * s), x ∉ U.core (s / 2) → ∀ i, F.selfDualCurvature A i x = 0 := by
      intro x hx hx' i
      have h5 := hs x (fun h => hx' (U.core_mono (by linarith) h)) i
      rwa [hR.term_eq_zero hA (U.core_mono hs2 hx), PiLp.zero_apply, add_zero] at h5
    simpa using hK U F hc0 (by linarith) (by linarith) (by linarith) hA h4 he hse
  obtain ⟨h1, h2, u, hu, h3⟩ := h hR hℓ0 hc0 hr₀ hr
    (hrκ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hr₀0.le)) hA le_rfl hδ.le h0
    (by simpa using hq) hsh
  refine ⟨abs_nonpos_iff.1 (h1.trans_eq (mul_zero _)), fun x hx hxr i j => ?_, u, hu,
    fun x hx => ?_⟩
  · -- the energy in the tube
    have hE := F.continuous_energyDensity hA
    have h4 : F.energyDensity A x = 0 := by
      refine Measure.eqOn_of_ae_eq (s := U.core r₀ \ U.core r) (g := fun _ => 0) (μ := T.volume)
        ((setIntegral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun x => F.energyDensity_nonneg A x)
          (hE.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn).1
          (le_antisymm (h2.trans_eq (mul_zero _))
            (integral_nonneg fun x => F.energyDensity_nonneg A x)))
        hE.continuousOn continuousOn_const ?_ ⟨hx, hxr⟩
      rintro _ ⟨⟨v, hv, rfl⟩, hvr⟩
      have hv' : r < ‖v.2‖ := not_le.1 fun h => hvr (mem_image_of_mem _ h)
      have hw {w : ℝ × EuclideanSpace ℝ (Fin 3)} (h : ‖w.2‖ ≤ r₀) : w ∈ tubeDomain (-1) ρ :=
        ⟨neg_one_lt_zero.trans_le (norm_nonneg _), h.trans_lt hr₀⟩
      have hp : Tendsto (fun a : ℝ => U.map (v.1, a • v.2)) (𝓝[<] 1) (𝓝 (U.map v)) := by
        have h5 : Continuous fun a : ℝ => (v.1, a • v.2) := by fun_prop
        have h6 := (U.contMDiffAt_map (hw hv)).continuousAt.tendsto
        refine h6.comp (((h5.tendsto' 1 v ?_)).mono_left nhdsWithin_le_nhds)
        simp
      have h7 : r / ‖v.2‖ < 1 := (div_lt_one (hr.trans hv')).2 hv'
      refine mem_closure_of_tendsto hp ?_
      filter_upwards [Ioo_mem_nhdsLT h7] with a ha
      have ha0 : 0 < a := lt_of_le_of_lt (by positivity) ha.1
      have h8 : ‖a • v.2‖ = a * ‖v.2‖ := by rw [norm_smul, Real.norm_of_nonneg ha0.le]
      have h9 : r < ‖a • v.2‖ ∧ ‖a • v.2‖ < r₀ := by
        rw [h8]
        exact ⟨(div_lt_iff₀ (hr.trans hv')).1 ha.1,
          (mul_lt_of_lt_one_left (hr.trans hv') ha.2).trans_le hv⟩
      have h10 := hw (w := (v.1, a • v.2)) h9.2.le
      rw [mem_interior_iff_mem_nhds, ← U.map_nhds (U.scale_ne_zero hℓ0 h10) h10,
        mem_map]
      filter_upwards [((isOpen_lt continuous_const continuous_snd.norm).inter
        (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds h9] with w hw'
      have h11 : ‖w.2‖ ≤ r₀ := le_of_lt hw'.2
      exact ⟨mem_image_of_mem _ h11, fun h => not_le_of_gt hw'.1
        ((U.map_mem_core_iff neg_one_lt_zero (hrr₀.trans hr₀) (hw h11)).1 h)⟩
    have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      sq_nonneg _).1 ((F.two_mul_energyDensity A x).symm.trans (by rw [h4, mul_zero])) i
        (Finset.mem_univ i)
    have h6 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h5 j (Finset.mem_univ j)
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h6)
  · -- the connection off the thin tube
    have h4 := ((hA.gaugeTransform hu).sub hR.isConnection).1.continuous_norm
    have hO : IsOpen (U.core (16 * r))ᶜ := (hc _ (hr16.trans_lt hr₀)).isClosed.isOpen_compl
    have h5 (x : M) : 0 ≤ ‖F.gaugeTransform u A x - B x‖ ^ 4 := by positivity
    have h6 := Measure.eqOn_open_of_ae_eq (f := fun x => ‖F.gaugeTransform u A x - B x‖ ^ 4)
      (g := fun _ => 0) (μ := T.volume) ((setIntegral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ h5) ((h4.pow 4).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).integrableOn).1
        (le_antisymm (h3.trans_eq (by simp)) (integral_nonneg h5))) hO
      (h4.pow 4).continuousOn continuousOn_const hx
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff four_ne_zero |>.1 h6))

end FurtherProofs.InstantonKnot.FlatTube
