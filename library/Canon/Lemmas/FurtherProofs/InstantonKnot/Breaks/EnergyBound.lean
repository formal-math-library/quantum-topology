/-
The charge bounds the energy of solutions on four-manifolds with ends, for all metrics near a given
one.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.SolutionCharge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Charge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Ends
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.EnergyComparison
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.FamilySpaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.OtherEnergy

/-!
# The energy of solutions with bounded charges

Let the metric and the perturbation of the equation of anti-self-duality vary on a compact part of a
four-manifold with cylindrical ends.  Then a bound for the charges of solutions with non-degenerate
limits is one for their energies.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.lintegral_endDensity_le`: the energy for one
  metric.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_lintegral_endDensity_le`: the energy
  for all metrics near a given one.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- The energies of a connection for two metrics on a compact set. -/
private theorem exists_energyDensity_le (F : QuaternionBundle T) (G : T.Stretch) {K : Set M}
    (hK : IsCompact K) : ∃ C : ℝ, ∀ x ∈ K, ∀ A, F.forms.IsSmoothAt A x →
      F.energyDensity A x ≤ C * (F.stretch G).energyDensity (G.components A) x := by
  obtain ⟨c, hc⟩ := G.inv.exists_abs_le hK
  refine ⟨(16 * c ^ 2) ^ 2, fun x hx A hA => (F.energyDensity_le_distortion_mul G hA).trans ?_⟩
  have h0 := (G.det_pos x).ne'
  have h1 : ∑ i, ∑ j, (G.toFun x)⁻¹ i j ^ 2 ≤ 16 * c ^ 2 := by
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
      sq_le_sq' (abs_le.1 (hc x hx i j)).1 (abs_le.1 (hc x hx i j)).2).trans_eq ?_
    simp
    ring
  calc _ = (∑ i, ∑ j, (G.toFun x)⁻¹ i j ^ 2) ^ 2 *
        (F.stretch G).energyDensity (G.components A) x := by
        rw [MetricFrame.Stretch.distortion, (F.stretch G).energyDensity_eq,
          F.chargeDensity_stretch G hA]
        field_simp
    _ ≤ _ := by
        gcongr
        exact (F.stretch G).energyDensity_nonneg _ x

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The energies of a connection for the metrics of a family. -/
private theorem Ends.exists_endDensity_le {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G)
    {R : ℝ} (hR : 0 ≤ R) (h : ∀ l x, R < W.time x → (G l).toFun x = 1) (l₀ : Λ) :
    ∃ C : ℝ≥0, ∀ᶠ l in 𝓝 l₀, ∀ A, F.IsConnection A → ∀ x, F.endDensity W.time A x ≤
      C * (F.stretch (G l)).endDensity (W.stretch hR (h l)).time ((G l).components A) x := by
  have hK := W.isEndSystem.isCompact_le R
  obtain ⟨C, hC⟩ := exists_energyDensity_le F (G l₀) hK
  refine ⟨max 1 (4 * |C|).toNNReal, (hG.eventually_energyDensity_le F hK l₀).mono
    fun l hl A hA x => ?_⟩
  rcases le_or_gt (W.time x) R with hx | hx
  · refine ((F.isEnergyPart_endDensity W.time).le A x).trans ?_
    rw [endDensity, if_neg (by simpa using hx), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((hC x hx A (hA.1.isSmoothAt x)).trans ?_)
    have h2 := (hl x hx A (hA.1.isSmoothAt x)).2
    have h3 := (F.stretch (G l)).energyDensity_nonneg ((G l).components A) x
    calc _ ≤ |C| * (4 * (F.stretch (G l)).energyDensity ((G l).components A) x) :=
          mul_le_mul (le_abs_self C) h2 ((F.stretch (G l₀)).energyDensity_nonneg _ x) (abs_nonneg C)
      _ = 4 * |C| * (F.stretch (G l)).energyDensity ((G l).components A) x := by ring
      _ ≤ _ := by
          gcongr
          simp
  · have h2 (i : Fin 3) : (F.stretch (G l)).curvature ((G l).components A) 0 i.succ x =
        F.curvature A 0 i.succ x := by
      rw [F.curvature_stretch (G l) (hA.1.isSmoothAt x), h l x hx, PropertyP.rotated_one]
    rw [endDensity, endDensity, if_pos (hR.trans_lt hx), if_pos (by simpa using hx)]
    simp only [h2]
    exact le_mul_of_one_le_left' (by simp)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [J.Boundaryless] [∀ k, ConnectedSpace (N k).Slice]

/-- **The charge bounds the energy of a solution** if on the ends the perturbation is that of the
slices. -/
theorem Ends.lintegral_endDensity_le [Fintype κ] (hN : ∀ k, (N k).term.IsRegular)
    {Q : (M → FormSpace) → M → FormSpace} (hQ : ∀ k, (W.toEnd k).IsSliceTermAfter Q 0)
    {A : M → FormSpace} (h : F.IsSolution Q A) {b : ℝ} (hb : ∀ x, ‖Q A x‖ ≤ b)
    {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x) :
    ∫⁻ x, F.endDensity W.time A x ∂T.volume ≤ ENNReal.ofReal (4 * Real.pi ^ 2 * F.charge A +
      b ^ 2 * T.volume.real {x | W.time x ≤ 0} + 4 * ∑ k, ((N k).term.bound : ℝ)) := by
  have hA := h.isConnection
  have hi := W.integrable_chargeDensity hN hA hx fun k => ⟨0, (hQ k).isSolutionAfter h⟩
  set K := {x | W.time x ≤ 0}
  have hKc : IsCompact K := W.isEndSystem.isCompact_le 0
  have hK : K = (⋃ k, (W.endAt k).map.target)ᶜ :=
    ((congrArg compl W.isEndSystem.iUnion_target).trans (by ext; simp [K])).symm
  have hO (k : κ) : (W.endAt k).map.source = {t | 0 < ε k * t} ×ˢ univ := Set.ext fun p =>
    ((W.endAt k).mem_source_map p).trans (by simp)
  have hO' (k : κ) : {t | 0 < ε k * t}.OrdConnected :=
    (convex_halfSpace_gt (LinearMap.mulLeft ℝ (ε k)).isLinear 0).ordConnected
  have hP (k : κ) (p : ℝ × (N k).Slice) (hp : p ∈ (W.endAt k).map.source) (i : Fin 3) :
      Q A ((W.endAt k).map p) i.succ =
        (N k).term.toFun (timeSlice (A ∘ (W.endAt k).map) p.1) p.2 i :=
    congrArg (fun a : FormSpace => a i.succ)
      (hQ k A hA p.1 p.2 (((W.endAt k).mem_source_map p).1 hp))
  have hE := (continuous_energyDensity hA).continuousOn.integrableOn_compact (μ := T.volume) hKc
  have h1 : IntegrableOn (fun x => ∑ i : Fin 3, ‖Q A x i.succ‖ ^ 2) K T.volume :=
    (hE.sub (hi.integrableOn.const_mul 2)).congr (ae_of_all _ fun x => by
      simp [h.energyDensity_eq x])
  have h2 := h.energy_le hi (fun k => (W.endAt k).isIdentification) hO hO' W.isEndSystem.disjoint
    (fun k => (N k).term) hP hK h1
  have h3 (k : κ) := (h.setIntegral_sum_sq_le hi.integrableOn (W.endAt k).isIdentification (hO k)
    (hO' k) (N k).term (hP k)).1
  have h4 : ∫ x in K, ∑ i : Fin 3, ‖Q A x i.succ‖ ^ 2 ∂T.volume ≤ b ^ 2 * T.volume.real K := by
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hKc.measure_lt_top
      fun x _ => ?_)
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine le_trans ?_ (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have h5 : 0 ≤ ∫ x in K, F.energyDensity A x ∂T.volume :=
    integral_nonneg (F.energyDensity_nonneg A)
  have h6 (k : κ) (_ : k ∈ Finset.univ) : 0 ≤ ∫ x in (W.endAt k).map.target,
      ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h7 (k : κ) (x : M) (hx : x ∈ (W.endAt k).map.target) : 0 < W.time x :=
    W.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨k, hx⟩)
  rw [← lintegral_add_compl _ hKc.measurableSet, hK, compl_compl, ← hK,
    lintegral_iUnion (fun k => (W.endAt k).map.open_target.measurableSet) W.isEndSystem.disjoint,
    tsum_fintype]
  calc _ = ENNReal.ofReal (∫ x in K, F.energyDensity A x ∂T.volume) +
        ∑ k, ENNReal.ofReal (∫ x in (W.endAt k).map.target,
          ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume) := by
        rw [ofReal_integral_eq_lintegral_ofReal hE (ae_of_all _ (F.energyDensity_nonneg A))]
        congr 1
        · exact setLIntegral_congr_fun hKc.measurableSet fun x hx => by
            rw [endDensity, if_neg (not_lt.2 hx)]
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [ofReal_integral_eq_lintegral_ofReal (h3 k)
            (ae_of_all _ fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)]
          exact setLIntegral_congr_fun (W.endAt k).map.open_target.measurableSet fun x hx => by
            rw [endDensity, if_pos (h7 k x hx)]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg h6, ← ENNReal.ofReal_add h5 (Finset.sum_nonneg h6)]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [Finset.sum_nonneg h6]

variable [SigmaCompactSpace M]

/-- **The charge bounds the energy of solutions**, for all metrics near a given one. -/
theorem Ends.exists_lintegral_endDensity_le [Finite κ] (hN : ∀ k, (N k).term.IsRegular)
    {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) {K : Set M} (hK : IsCompact K)
    (hGK : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (l₀ : Λ) (R : ℝ) (b : ℝ≥0) (C : ℝ) :
    ∃ C' : ℝ≥0, ∀ᶠ l in 𝓝 l₀, ∀ (Q : (M → FormSpace) → M → FormSpace) (A : M → FormSpace)
      (x : ∀ k, (N k).CriticalClass), (∀ k, (W.toEnd k).IsSliceTermAfter Q R) →
      F.IsConnection A → (∀ x, ‖Q A x‖ ≤ b) → F.theory.equation (G l) A + Q A = 0 →
      A ∈ W.withLimits x → F.charge A ≤ C →
        ∫⁻ x, F.endDensity W.time A x ∂T.volume ≤ C' := by
  have := Fintype.ofFinite κ
  obtain ⟨r, hr⟩ := hK.bddAbove_image W.isEndSystem.contMDiff.continuous.continuousOn
  set R' := max (max R r) 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have h1 (l : Λ) (x : M) (hx : R' < W.time x) : (G l).toFun x = 1 :=
    hGK l x fun h => ((hr ⟨x, h, rfl⟩).trans ((le_max_right R r).trans (le_max_left _ _))).not_gt hx
  obtain ⟨c, hc⟩ := W.exists_endDensity_le hG hR' h1 l₀
  obtain ⟨v, -, hv⟩ := hG.exists_volume_le hK hGK l₀
  have hL := W.isEndSystem.isCompact_le R'
  set L := {x | W.time x ≤ R'}
  refine ⟨v * (c * (4 * Real.pi ^ 2 * C + b ^ 2 * (v * T.volume.real L) +
    4 * ∑ k, ((N k).term.bound : ℝ)).toNNReal), (hc.and hv).mono fun l hl Q A x hQ hA hb h hx hAC =>
      ?_⟩
  have hs : (F.stretch (G l)).IsSolution (fun A => Q ((G l).inv.components A))
      ((G l).components A) := by
    refine ⟨(F.isConnection_components (G l)).2 hA, fun i y => ?_⟩
    rw [(G l).components_inv]
    exact congrArg (fun a : FormSpace => a i.succ) (congrFun h y)
  have h2 := (W.stretch hR' (h1 l)).lintegral_endDensity_le hN (fun k => by
    have h3 := W.isSliceTermAfter_stretch hR' (h1 l) (hQ k)
    rwa [max_eq_right (sub_nonpos.2 ((le_max_left R r).trans (le_max_left _ _)))] at h3) hs
      (b := b) (fun y => by rw [(G l).components_inv]; exact hb y)
        ((W.mem_withLimits_stretch hR' (h1 l) hA x).2 hx)
  have h3 : (T.stretch (G l)).volume.real {x | (W.stretch hR' (h1 l)).time x ≤ 0} ≤
      v * T.volume.real L := by
    have h4 : {x | (W.stretch hR' (h1 l)).time x ≤ 0} = L := by simp [L]
    rw [h4]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hL.measure_lt_top.ne)
      (hl.2.1 L)).trans_eq ENNReal.toReal_mul
  calc _ ≤ v * ∫⁻ x, F.endDensity W.time A x ∂(T.stretch (G l)).volume :=
        (lintegral_mono' hl.2.2 le_rfl).trans_eq (lintegral_smul_measure _ _)
    _ ≤ v * (c * ∫⁻ x, (F.stretch (G l)).endDensity (W.stretch hR' (h1 l)).time
        ((G l).components A) x ∂(T.stretch (G l)).volume) :=
        mul_le_mul' le_rfl ((lintegral_mono (hl.1 A hA)).trans_eq
          (lintegral_const_mul' _ _ ENNReal.coe_ne_top))
    _ ≤ _ := by
        rw [ENNReal.coe_mul, ENNReal.coe_mul]
        refine mul_le_mul' le_rfl (mul_le_mul' le_rfl (h2.trans (ENNReal.ofReal_le_ofReal ?_)))
        rw [charge_stretch (G l) hA]
        gcongr

end FurtherProofs.InstantonKnot.QuaternionBundle
