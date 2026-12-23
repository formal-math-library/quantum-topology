/-
Approximate solutions with a quiet shell about a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Energy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Transgression
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Core
import Canon.Lemmas.FurtherProofs.InstantonKnot.ThinCircle.Filling

/-!
# The inequality for one shell

Let a connection on a closed four-manifold solve the equation off a tube about a circle, up to a
small error, and let its curvature be small on a shell about the circle.  If the manifold is rigid,
the energy between the shell and the edge of the tube and the charge inside the shell are small, and
off the tube the connection is near the rigid one.

## Main result

* `FurtherProofs.InstantonKnot.FlatTube.exists_energy_le_of_isShellBound`.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.FlatTube

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  [I.Boundaryless] (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

variable {I M} in
omit [MeasurableSpace E] [BorelSpace E] [T2Space M] [CompactSpace M] in
/-- The difference of two curvatures is measurable. -/
private theorem stronglyMeasurable_curvature_sub {T : MetricFrame I M 4} {F : QuaternionBundle T}
    {A B : M → FormSpace} (hA : F.IsConnection A) (hB : F.IsConnection B) (i j : Fin 4) :
    StronglyMeasurable fun x => F.curvature A i j x - F.curvature B i j x := by
  have ha := hA.sub hB
  have h (x : M) : F.curvature A i j x - F.curvature B i j x =
      F.covExtDeriv B (A - B) i j x + ⁅(A - B) x i, (A - B) x j⁆ := by
    have h1 := QuaternionBundle.curvature_add (hB.1.isDiffAt x) (ha.1.isDiffAt x) i j
    rw [show (fun y => B y + (A - B) y) = A from funext fun y => add_sub_cancel _ _] at h1
    rw [h1]
    abel
  have hm {w : M → FormSpace} (hw : StronglyMeasurable w) (k : Fin 4) :
      StronglyMeasurable fun x => w x k := (PiLp.continuous_apply 2 _ k).comp_stronglyMeasurable hw
  have hB' := hm hB.1.stronglyMeasurable
  have ha' := hm ha.1.stronglyMeasurable
  have hd (k l : Fin 4) := hm (ha.1.stronglyMeasurable_deriv k) l
  simp only [h, QuaternionBundle.covExtDeriv, MetricBundle.extDeriv, Ring.lie_def]
  exact ((((hd i j).sub (hd j i)).add (((hB' i).mul (ha' j)).sub ((ha' j).mul (hB' i)))).sub
    (((hB' j).mul (ha' i)).sub ((ha' i).mul (hB' j)))).add
      (((ha' i).mul (ha' j)).sub ((ha' j).mul (ha' i)))

/-- **The inequality for one shell.** -/
theorem exists_energy_le_of_isShellBound (η C : ℝ) (hη : 0 < η) : ∃ δ > 0, ∃ C' : ℝ,
    ∀ {T : MetricFrame I M 4} {ℓ c ρ r₀ r ε : ℝ} {U : FlatTube T ℓ c (-1) ρ}
      {F : QuaternionBundle T} {τ : (M → FormSpace) → M → FormSpace} {A B : M → FormSpace}
      {φ : ℝ → ℝ}, U.IsRigid F τ B r₀ η C → 0 < ℓ → 0 < c → r₀ < ρ → 0 < r →
      16 * r ≤ r₀ → F.IsConnection A → U.IsShellBound F A r φ → (∀ s, φ s ≤ δ) → ε ≤ δ →
      r⁻¹ * ∫ s in (0 : ℝ)..ℓ, φ s ^ 2 ≤ ε →
      ∫ x in (U.core (8 * r))ᶜ, ∑ i : Fin 3,
        ‖F.selfDualCurvature A i x + τ A x i.succ‖ ^ 2 ∂T.volume ≤ ε →
      |∫ x in U.core (8 * r), F.chargeDensity A x ∂T.volume| ≤ Real.pi ^ 2 →
      |∫ x in U.core (8 * r), F.chargeDensity A x ∂T.volume| ≤ C' * ε ∧
      ∫ x in U.core r₀ \ U.core (8 * r), F.energyDensity A x ∂T.volume ≤ C' * ε ∧
      ∃ u ∈ F.gaugeGroup, ∫ x in (U.core (8 * r))ᶜ, ‖F.gaugeTransform u A x - B x‖ ^ 4 ∂T.volume ≤
        C' * ε ^ 2 := by
  obtain ⟨δ, hδ, C₀, h₀⟩ := exists_filling I M
  set K := 1 + 3 * |C₀| with hK
  have hK0 : 0 < K := by positivity
  have hK1 : K ≤ K ^ 2 := le_self_pow₀ (le_add_of_nonneg_right (by positivity)) two_ne_zero
  refine ⟨min δ (η / K), lt_min hδ (by positivity), |C₀| + |C| * K ^ 2, ?_⟩
  intro T ℓ c ρ r₀ r ε U F τ A B φ hR hℓ hc hr₀ hr hr' hA hφ hφδ hε hφε he hq
  have hφ0 : 0 ≤ r⁻¹ * ∫ s in (0 : ℝ)..ℓ, φ s ^ 2 := mul_nonneg (inv_nonneg.2 hr.le)
    (intervalIntegral.integral_nonneg hℓ.le fun _ _ => sq_nonneg _)
  have hε0 : 0 ≤ ε := hφ0.trans hφε
  have : IsFiniteMeasure T.volume := CompactSpace.isFiniteMeasure
  have hc8 : IsCompact (U.core (8 * r)) := U.isCompact_core hℓ (by norm_num) (by linarith)
  have hc0 : IsCompact (U.core r₀) := U.isCompact_core hℓ (by norm_num) hr₀
  have hsub : U.core (8 * r) ⊆ U.core r₀ := U.core_mono (by linarith)
  obtain ⟨A', hA', hAA', hA'e⟩ := h₀ U F hℓ hc hr (by linarith) hA hφ
    (fun s => (hφδ s).trans (min_le_left _ _)) (hφε.trans (hε.trans (min_le_left _ _))) hq
  have hA'e' : ∫ x in U.core (8 * r), F.energyDensity A' x ∂T.volume ≤ |C₀| * ε :=
    hA'e.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hφ0).trans
      (mul_le_mul_of_nonneg_left hφε (abs_nonneg _)))
  -- the new connection off the core
  have hev : ∀ x ∉ U.core (8 * r), A' =ᶠ[nhds x] A := fun x hx => by
    filter_upwards [hc8.isClosed.isOpen_compl.mem_nhds hx] with y hy using hAA' y hy
  have hτ : τ A' = τ A := hR.term_congr fun x hx => hAA' x fun h => hx (hsub h)
  have hie (B : M → FormSpace) (hB : F.IsConnection B) (s : Set M) :
      IntegrableOn (F.energyDensity B) s T.volume :=
    ((F.continuous_energyDensity hB).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  have hiq (B : M → FormSpace) (hB : F.IsConnection B) (s : Set M) :
      IntegrableOn (F.chargeDensity B) s T.volume :=
    ((F.continuous_chargeDensity hB).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).integrableOn
  -- it is an approximate solution
  have h1 : ∫ x, ∑ i : Fin 3, ‖F.selfDualCurvature A' i x + τ A' x i.succ‖ ^ 2 ∂T.volume ≤
      K * ε := by
    set f := fun x => ∑ i : Fin 3, ‖F.selfDualCurvature A' i x + τ A' x i.succ‖ ^ 2 with hf
    by_cases hfi : Integrable f T.volume
    · rw [← integral_add_compl hc8.measurableSet hfi, hK, add_mul, one_mul, add_comm]
      refine add_le_add ?_ ?_
      · refine le_trans (le_of_eq (setIntegral_congr_fun hc8.measurableSet.compl fun x hx => ?_)) he
        simp only [hf, hτ, QuaternionBundle.selfDualCurvature,
          QuaternionBundle.curvature_congr (hev x hx)]
      · calc ∫ x in U.core (8 * r), f x ∂T.volume
            ≤ ∫ x in U.core (8 * r), 3 * F.energyDensity A' x ∂T.volume := by
              refine setIntegral_mono_on hfi.integrableOn ((hie A' hA' _).const_mul 3)
                hc8.measurableSet fun x hx => ?_
              have h2 := abs_le.1 (F.abs_chargeDensity_le A' x)
              have h3 := F.energyDensity_eq A' x
              simp only [hf, hR.term_eq_zero hA' (hsub hx), PiLp.zero_apply, add_zero]
              linarith
          _ = 3 * ∫ x in U.core (8 * r), F.energyDensity A' x ∂T.volume := integral_const_mul _ _
          _ ≤ 3 * |C₀| * ε := by linarith
    · rw [integral_undef hfi]
      positivity
  obtain ⟨u, hu, hu1, hu2⟩ := hR.exists_gaugeTransform hA'
    ((mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) hK0.le).trans_eq
      (mul_div_cancel₀ _ hK0.ne')) h1
  have hCK : C * (K * ε) ≤ |C| * K ^ 2 * ε := by
    rw [← mul_assoc]
    gcongr
    exact le_abs_self C
  have hCK0 : 0 ≤ |C| * K ^ 2 * ε := by positivity
  have hC0 : 0 ≤ |C₀| * ε := by positivity
  have huA := hA'.gaugeTransform hu
  refine ⟨?_, ?_, u, hu, ?_⟩
  · -- the charge near the axis
    obtain ⟨hi, h2⟩ := QuaternionBundle.integral_chargeDensity_sub_eq_zero hA hA'
      (HasCompactSupport.of_compactSpace _)
    have h3 : ∫ x in (U.core (8 * r))ᶜ, (F.chargeDensity A' x - F.chargeDensity A x) ∂T.volume =
        0 := by
      rw [setIntegral_congr_fun (g := fun _ => 0) hc8.measurableSet.compl fun x hx => by
        simp [QuaternionBundle.chargeDensity_congr (hev x hx)]]
      simp
    have h4 := integral_add_compl hc8.measurableSet hi
    rw [h2, h3, add_zero, integral_sub (hiq A' hA' _) (hiq A hA _), sub_eq_zero] at h4
    rw [← h4]
    calc |∫ x in U.core (8 * r), F.chargeDensity A' x ∂T.volume|
        ≤ ∫ x in U.core (8 * r), |F.chargeDensity A' x| ∂T.volume := abs_integral_le_integral_abs
      _ ≤ ∫ x in U.core (8 * r), F.energyDensity A' x ∂T.volume :=
          setIntegral_mono (hiq A' hA' _).abs (hie A' hA' _) fun x => F.abs_chargeDensity_le A' x
      _ ≤ (|C₀| + |C| * K ^ 2) * ε := by linarith
  · -- the energy in the tube
    set G := fun x => ∑ i, ∑ j,
      ‖F.curvature (F.gaugeTransform u A') i j x - F.curvature B i j x‖ ^ 2 with hG
    have h2 : ∀ x ∈ U.core r₀ \ U.core (8 * r), 2 * F.energyDensity A x = G x := by
      intro x hx
      simp only [hG, hR.curvature_eq_zero hx.1, sub_zero]
      rw [← F.two_mul_energyDensity, QuaternionBundle.energyDensity_gaugeTransform
        (hA'.1.isDiffAt x) (hu.1.isSmoothAt x) (QuaternionBundle.ne_zero_of_mem_gaugeGroup hu x)]
      simp only [QuaternionBundle.energyDensity, QuaternionBundle.curvature_congr (hev x hx.2)]
    have hGi : Integrable G T.volume := by
      refine (((integrableOn_univ.1 (hie _ huA univ)).add (integrableOn_univ.1
        (hie B hR.isConnection univ))).const_mul 4).mono' ?_ (ae_of_all _ fun x => ?_)
      · refine (Finset.stronglyMeasurable_fun_sum _ fun i _ =>
          Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_).aestronglyMeasurable
        exact (stronglyMeasurable_curvature_sub huA hR.isConnection i j).norm.pow 2
      · have h3 (i j : Fin 4) :
            ‖F.curvature (F.gaugeTransform u A') i j x - F.curvature B i j x‖ ^ 2 ≤
              2 * (‖F.curvature (F.gaugeTransform u A') i j x‖ ^ 2 + ‖F.curvature B i j x‖ ^ 2) :=
          (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (add_sq_le ..)
        rw [Real.norm_of_nonneg (by positivity)]
        calc G x ≤ ∑ i, ∑ j, 2 * (‖F.curvature (F.gaugeTransform u A') i j x‖ ^ 2 +
              ‖F.curvature B i j x‖ ^ 2) :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h3 i j
          _ = 2 * (2 * F.energyDensity (F.gaugeTransform u A') x + 2 * F.energyDensity B x) := by
              rw [F.two_mul_energyDensity, F.two_mul_energyDensity]
              simp only [← Finset.mul_sum, Finset.sum_add_distrib]
          _ = _ := by
              simp only [Pi.add_apply]
              ring
    have h3 : 2 * ∫ x in U.core r₀ \ U.core (8 * r), F.energyDensity A x ∂T.volume ≤
        ∫ x, G x ∂T.volume := by
      rw [← integral_const_mul, setIntegral_congr_fun
        (hc0.measurableSet.diff hc8.measurableSet) h2]
      exact setIntegral_le_integral hGi (ae_of_all _ fun x => by positivity)
    have h4 := hu1.trans hCK
    linarith
  · -- the distance off the tube
    have h2 : ∀ x ∈ (U.core (8 * r))ᶜ, ‖F.gaugeTransform u A x - B x‖ ^ 4 =
        ‖F.gaugeTransform u A' x - B x‖ ^ 4 := fun x hx => by
      simp only [QuaternionBundle.gaugeTransform, hAA' x hx]
    rw [setIntegral_congr_fun hc8.measurableSet.compl h2]
    have h3 := setIntegral_le_integral (s := (U.core (8 * r))ᶜ) (μ := T.volume)
      (f := fun x => ‖F.gaugeTransform u A' x - B x‖ ^ 4) ?_ (ae_of_all _ fun x => by positivity)
    · refine (h3.trans hu2).trans ?_
      rw [mul_pow, ← mul_assoc]
      gcongr
      exact (mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg K)).trans
        (le_add_of_nonneg_left (abs_nonneg C₀))
    · exact ((huA.sub hR.isConnection).1.continuous_norm.pow 4).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)

end FurtherProofs.InstantonKnot.FlatTube
