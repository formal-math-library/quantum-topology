/-
The charge bounds the energy of solutions on four-orbifolds with ends, for all metrics near a given
one.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.SolutionCharge
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Frames
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Charge
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Ends
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.FamilySpaces
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.OtherEnergy

/-!
# The energy of solutions with bounded charges

Let the metric and the perturbation of the equation of anti-self-duality vary on a compact part of a
four-orbifold with cylindrical ends.  Then a bound for the charges of solutions with non-degenerate
limits is one for their energies.  It is the same for all bundles.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.lintegral_endDensity_le_of_lintegral`: the energy
  for one metric.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_forall_lintegral_endDensity_le`: the energy
  for all metrics near a given one.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open FurtherProofs.InstantonKnot (timeSlice)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- Right inverses of matrices near the identity. -/
private theorem abs_le_two {A B : Matrix (Fin 4) (Fin 4) ℝ} (h : A * B = 1)
    (hA : ∀ i j, |A i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| ≤ 1 / 8) (i j : Fin 4) :
    |B i j| ≤ 2 := by
  obtain ⟨p, hp⟩ := Finite.exists_max fun p : Fin 4 × Fin 4 => |B p.1 p.2|
  have h1 : B p.1 p.2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) p.1 p.2 - ∑ k, (A - 1) p.1 k * B k p.2 := by
    rw [← Matrix.mul_apply, Matrix.sub_mul, h, Matrix.one_mul, Matrix.sub_apply, sub_sub_cancel]
  have h2 : |∑ k, (A - 1) p.1 k * B k p.2| ≤ ∑ _k : Fin 4, 1 / 8 * |B p.1 p.2| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (hA p.1 k) (hp (k, p.2)) (abs_nonneg _) (by norm_num)
  have h3 : |(1 : Matrix (Fin 4) (Fin 4) ℝ) p.1 p.2| ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h4 := abs_sub ((1 : Matrix (Fin 4) (Fin 4) ℝ) p.1 p.2) (∑ k, (A - 1) p.1 k * B k p.2)
  rw [← h1] at h4
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h2
  simp only [nsmul_eq_mul] at h2
  push_cast at h2
  exact (hp (i, j)).trans (by linarith)

/-- The inverse matrices of the metrics of a family. -/
private theorem exists_sum_inv_sq_le {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) {K : Set M} (hK : IsCompact K)
    (l₀ : Λ) : ∃ c : ℝ≥0, ∀ᶠ l in 𝓝 l₀, ∀ x ∈ K, ∑ i, ∑ j, ((G l).toFun x)⁻¹ i j ^ 2 ≤ c := by
  obtain ⟨c, hc⟩ := (G l₀).inv.exists_abs_le hK
  refine ⟨(16 * (8 * c) ^ 2).toNNReal, (hG.eventually_abs_mul_inv_sub_le hK l₀
    (by norm_num : (0 : ℝ) < 1 / 8)).mono fun l hl x hx => ?_⟩
  have h0 (l : Λ) : IsUnit ((G l).toFun x).det := ((G l).det_pos x).ne'.isUnit
  have h1 : (G l).toFun x * ((G l₀).toFun x)⁻¹ * ((G l₀).toFun x * ((G l).toFun x)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_right _ _ (h0 l₀),
      Matrix.mul_nonsing_inv _ (h0 l)]
  have h2 (i j : Fin 4) : |((G l).toFun x)⁻¹ i j| ≤ 8 * c := by
    have h3 : ((G l).toFun x)⁻¹ i j =
        ∑ k, ((G l₀).toFun x)⁻¹ i k * ((G l₀).toFun x * ((G l).toFun x)⁻¹) k j := by
      rw [← Matrix.mul_apply, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (h0 l₀), Matrix.one_mul]
    rw [h3]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans_eq
      (b := ∑ _k : Fin 4, c * 2) (by simp; ring))
    rw [abs_mul]
    exact mul_le_mul (hc x hx i k) (abs_le_two h1 (hl x hx) k j) (abs_nonneg _)
      ((abs_nonneg _).trans (hc x hx i k))
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    sq_le_sq' (abs_le.1 (h2 i j)).1 (abs_le.1 (h2 i j)).2).trans
      (le_trans ?_ (Real.le_coe_toNNReal _))
  simp
  linarith

/-- The energies of a connection for two metrics. -/
private theorem energyDensity_le_sq_mul (F : QuaternionBundle T) (G : T.Stretch) {x : M} {c : ℝ≥0}
    (h : ∑ i, ∑ j, (G.toFun x)⁻¹ i j ^ 2 ≤ c) {A : M → FormSpace} (hA : F.forms.IsSmoothAt A x) :
    F.energyDensity A x ≤ c ^ 2 * (F.stretch G).energyDensity (G.components A) x := by
  refine (F.energyDensity_le_distortion_mul G hA).trans ?_
  have h0 := (G.det_pos x).ne'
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
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  (W : F.Ends N ε)
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

omit [J.Boundaryless] in
private theorem Ends.endDensity_le {G : T.Stretch} {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ x, R < W.time x → G.toFun x = 1) {c : ℝ≥0}
    (hc : ∀ x, W.time x ≤ R → ∑ i, ∑ j, (G.toFun x)⁻¹ i j ^ 2 ≤ c) {A : M → FormSpace}
    (hA : F.IsConnection A) (x : M) : F.endDensity W.time A x ≤ (max 1 (c ^ 2) : ℝ≥0) *
      (F.stretch G).endDensity (W.stretch hR h).time (G.components A) x := by
  rcases le_or_gt (W.time x) R with hx | hx
  · refine ((F.isEnergyPart_endDensity W.time).le A x).trans ?_
    rw [endDensity, if_neg (by simpa using hx), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal
      ((energyDensity_le_sq_mul F G (hc x hx) (hA.1.isSmoothAt x)).trans ?_)
    gcongr
    · exact (F.stretch G).energyDensity_nonneg _ x
    · exact_mod_cast le_max_right _ _
  · have h2 (i : Fin 3) : (F.stretch G).curvature (G.components A) 0 i.succ x =
        F.curvature A 0 i.succ x := by
      rw [F.curvature_stretch G (hA.1.isSmoothAt x), h x hx, PropertyP.rotated_one]
    rw [endDensity, endDensity, if_pos (hR.trans_lt hx), if_pos (by simpa using hx)]
    simp only [h2]
    exact le_mul_of_one_le_left' (by simp)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [∀ k, ConnectedSpace (N k).Slice]

/-- **The charge bounds the energy of a solution** if on the ends the perturbation is that of the
slices, and elsewhere it is bounded in the mean. -/
theorem Ends.lintegral_endDensity_le_of_lintegral [Fintype κ] (hN : ∀ k, (N k).term.IsRegular)
    {Q : (M → FormSpace) → M → FormSpace} (hQ : ∀ k, (W.toEnd k).IsSliceTermAfter Q 0)
    {A : M → FormSpace} (h : F.IsSolution Q A) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∫⁻ x in {x | W.time x ≤ 0}, ‖Q A x‖ₑ ^ 2 ∂T.volume ≤ ENNReal.ofReal b)
    {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x) :
    0 ≤ 2 * Real.pi ^ 2 * F.charge A + b + 4 * ∑ k, ((N k).term.bound : ℝ) ∧
      ∫⁻ x, F.endDensity W.time A x ∂T.volume ≤ ENNReal.ofReal (2 * Real.pi ^ 2 * F.charge A +
        b + 4 * ∑ k, ((N k).term.bound : ℝ)) := by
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
  have h4 : ∫ x in K, ∑ i : Fin 3, ‖Q A x i.succ‖ ^ 2 ∂T.volume ≤ b := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => Finset.sum_nonneg fun i _ =>
      sq_nonneg _) h1.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal hb0 ((lintegral_mono fun x => ?_).trans hb)
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      Fin.sum_univ_succ]
    exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left (sq_nonneg _))
  have h5 : 0 ≤ ∫ x in K, F.energyDensity A x ∂T.volume :=
    integral_nonneg (F.energyDensity_nonneg A)
  have h6 (k : κ) (_ : k ∈ Finset.univ) : 0 ≤ ∫ x in (W.endAt k).map.target,
      ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume :=
    integral_nonneg fun x => Finset.sum_nonneg fun i _ => sq_nonneg _
  have h7 (k : κ) (x : M) (hx : x ∈ (W.endAt k).map.target) : 0 < W.time x :=
    W.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨k, hx⟩)
  have h8 : ∫ x in K, F.energyDensity A x ∂T.volume + ∑ k, ∫ x in (W.endAt k).map.target,
      ∑ i : Fin 3, ‖F.curvature A 0 i.succ x‖ ^ 2 ∂T.volume ≤
        2 * Real.pi ^ 2 * F.charge A + b + 4 * ∑ k, ((N k).term.bound : ℝ) := by
    linarith [Finset.sum_nonneg h6]
  refine ⟨(add_nonneg h5 (Finset.sum_nonneg h6)).trans h8, ?_⟩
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
        exact ENNReal.ofReal_le_ofReal h8

/-- **The charge bounds the energy of a solution** if on the ends the perturbation is that of the
slices. -/
theorem Ends.lintegral_endDensity_le [Fintype κ] (hN : ∀ k, (N k).term.IsRegular)
    {Q : (M → FormSpace) → M → FormSpace} (hQ : ∀ k, (W.toEnd k).IsSliceTermAfter Q 0)
    {A : M → FormSpace} (h : F.IsSolution Q A) {b : ℝ} (hb : ∀ x, ‖Q A x‖ ≤ b)
    {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x) :
    0 ≤ 2 * Real.pi ^ 2 * F.charge A + b ^ 2 * T.volume.real {x | W.time x ≤ 0} +
        4 * ∑ k, ((N k).term.bound : ℝ) ∧
      ∫⁻ x, F.endDensity W.time A x ∂T.volume ≤ ENNReal.ofReal (2 * Real.pi ^ 2 * F.charge A +
        b ^ 2 * T.volume.real {x | W.time x ≤ 0} + 4 * ∑ k, ((N k).term.bound : ℝ)) := by
  refine W.lintegral_endDensity_le_of_lintegral hN hQ h (by positivity)
    ((lintegral_mono (g := fun _ => ENNReal.ofReal (b ^ 2)) fun x => ?_).trans_eq ?_) hx
  · rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2)
  · rw [setLIntegral_const, ENNReal.ofReal_mul (sq_nonneg b), Measure.real, ENNReal.ofReal_toReal
      (W.isEndSystem.isCompact_le 0).measure_lt_top.ne]

/-- **The charge bounds the energy of solutions**, for all metrics near a given one and on all
bundles with the same times on the ends.  So charges of solutions are not far below zero. -/
theorem Ends.exists_forall_lintegral_endDensity_le [Finite κ] (hN : ∀ k, (N k).term.IsRegular)
    {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) {K : Set M} (hK : IsCompact K)
    (hGK : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (l₀ : Λ) (R : ℝ) (b : ℝ≥0) (C : ℝ) :
    ∃ C' : ℝ≥0, ∀ᶠ l in 𝓝 l₀, ∀ {T' : MetricFrame I M 4} {F' : QuaternionBundle T'}
      (hT : T'.IsIdentification T (.refl M)) (W' : F'.Ends N ε), W'.time = W.time →
      ∀ (Q : (M → FormSpace) → M → FormSpace) (A : M → FormSpace) (x : ∀ k, (N k).CriticalClass),
        (∀ k, (W'.toEnd k).IsSliceTermAfter Q R) → F'.IsConnection A → (∀ x, ‖Q A x‖ ≤ b) →
        F'.theory.equation (hT.carryMetric (G l)) A + Q A = 0 → A ∈ W'.withLimits x →
        -C' ≤ F'.charge A ∧
          (F'.charge A ≤ C → ∫⁻ x, F'.endDensity W'.time A x ∂T'.volume ≤ C') := by
  have := Fintype.ofFinite κ
  obtain ⟨r, hr⟩ := hK.bddAbove_image W.isEndSystem.contMDiff.continuous.continuousOn
  set R' := max (max R r) 0
  have hR' : 0 ≤ R' := le_max_right _ _
  have h1 (l : Λ) (x : M) (hx : R' < W.time x) : (G l).toFun x = 1 :=
    hGK l x fun h => ((hr ⟨x, h, rfl⟩).trans ((le_max_right R r).trans (le_max_left _ _))).not_gt hx
  have hL := W.isEndSystem.isCompact_le R'
  set L := {x | W.time x ≤ R'}
  obtain ⟨c, hc⟩ := exists_sum_inv_sq_le hG hL l₀
  obtain ⟨v, -, hv⟩ := hG.exists_volume_le hK l₀ hGK
  set B : ℝ := b ^ 2 * (v * T.volume.real L) + 4 * ∑ k, ((N k).term.bound : ℝ)
  refine ⟨v * (max 1 (c ^ 2) * (2 * Real.pi ^ 2 * C + B).toNNReal) + B.toNNReal,
    (hc.and hv).mono fun l hl T' F' hT W' hW Q A x hQ hA hb h hx => ?_⟩
  have h1' (x : M) (hx : R' < W'.time x) : (hT.carryMetric (G l)).toFun x = 1 := h1 l x (hW ▸ hx)
  have hs : (F'.stretch (hT.carryMetric (G l))).IsSolution
      (fun A => Q ((hT.carryMetric (G l)).inv.components A))
      ((hT.carryMetric (G l)).components A) := by
    refine ⟨(F'.isConnection_components _).2 hA, fun i y => ?_⟩
    rw [MetricFrame.Stretch.components_inv]
    exact congrArg (fun a : FormSpace => a i.succ) (congrFun h y)
  obtain ⟨h2, he⟩ := (W'.stretch hR' h1').lintegral_endDensity_le hN (fun k => by
    have h3 := W'.isSliceTermAfter_stretch hR' h1' (hQ k)
    rwa [max_eq_right (sub_nonpos.2 ((le_max_left R r).trans (le_max_left _ _)))] at h3) hs
      (b := b) (fun y => by rw [MetricFrame.Stretch.components_inv]; exact hb y)
        ((W'.mem_withLimits_stretch hR' h1' hA x).2 hx)
  -- the volumes
  have h3 : (T'.stretch (hT.carryMetric (G l))).volume = (T.stretch (G l)).volume := by
    rw [MetricFrame.Stretch.volume_stretch, MetricFrame.Stretch.volume_stretch, hT.volume_eq]
    rfl
  have h4 : (T'.stretch (hT.carryMetric (G l))).volume.real {x | (W'.stretch hR' h1').time x ≤ 0} ≤
      v * T.volume.real L := by
    have h4 : {x | (W'.stretch hR' h1').time x ≤ 0} = L := by simp [L, hW]
    rw [h4, h3]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hL.measure_lt_top.ne)
      (hl.2.1 L)).trans_eq ENNReal.toReal_mul
  have h5 := add_le_add_left (mul_le_mul_of_nonneg_left h4 (sq_nonneg (b : ℝ)))
    (4 * ∑ k, ((N k).term.bound : ℝ))
  rw [charge_stretch _ hA, add_assoc] at h2 he
  refine ⟨?_, fun hAC => ?_⟩
  · rcases le_total 0 (F'.charge A) with h6 | h6
    · exact (neg_nonpos.2 (NNReal.coe_nonneg _)).trans h6
    · refine neg_le.1 (le_trans (b := B) ?_ ((Real.le_coe_toNNReal B).trans
        (NNReal.coe_le_coe.2 le_add_self)))
      have h7 : 0 ≤ 2 * Real.pi ^ 2 - 1 := by nlinarith [Real.pi_gt_three]
      linarith [mul_nonneg h7 (neg_nonneg.2 h6)]
  calc _ ≤ v * ∫⁻ x, F'.endDensity W'.time A x ∂(T'.stretch (hT.carryMetric (G l))).volume := by
        rw [hT.volume_eq, h3]
        exact (lintegral_mono' hl.2.2 le_rfl).trans_eq (lintegral_smul_measure _ _)
    _ ≤ v * ((max 1 (c ^ 2) : ℝ≥0) * ∫⁻ x, (F'.stretch (hT.carryMetric (G l))).endDensity
        (W'.stretch hR' h1').time ((hT.carryMetric (G l)).components A) x
          ∂(T'.stretch (hT.carryMetric (G l))).volume) :=
        mul_le_mul' le_rfl ((lintegral_mono (W'.endDensity_le hR' h1' (fun x hx =>
          hl.1 x (show W.time x ≤ R' from hW ▸ hx)) hA)).trans_eq
            (lintegral_const_mul' _ _ ENNReal.coe_ne_top))
    _ ≤ v * ((max 1 (c ^ 2) : ℝ≥0) * (2 * Real.pi ^ 2 * C + B).toNNReal) := by
        gcongr
        exact he.trans (ENNReal.ofReal_le_ofReal (add_le_add (by gcongr) h5))
    _ ≤ _ := by
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
        exact le_self_add

/-- **The charge bounds the energy of solutions**, for all metrics near a given one. -/
theorem Ends.exists_lintegral_endDensity_le [Finite κ] (hN : ∀ k, (N k).term.IsRegular)
    {G : Λ → T.Stretch} (hG : MetricFrame.IsSmoothFamily G) {K : Set M} (hK : IsCompact K)
    (hGK : ∀ l, ∀ x ∉ K, (G l).toFun x = 1) (l₀ : Λ) (R : ℝ) (b : ℝ≥0) (C : ℝ) :
    ∃ C' : ℝ≥0, ∀ᶠ l in 𝓝 l₀, ∀ (Q : (M → FormSpace) → M → FormSpace) (A : M → FormSpace)
      (x : ∀ k, (N k).CriticalClass), (∀ k, (W.toEnd k).IsSliceTermAfter Q R) →
      F.IsConnection A → (∀ x, ‖Q A x‖ ≤ b) → F.theory.equation (G l) A + Q A = 0 →
      A ∈ W.withLimits x → F.charge A ≤ C →
        ∫⁻ x, F.endDensity W.time A x ∂T.volume ≤ C' :=
  (W.exists_forall_lintegral_endDensity_le hN hG hK hGK l₀ R b C).imp fun _ h => h.mono
    fun _ h Q A x hQ hA hb he hx =>
      (h F.toMetricBundle.isIdentification_refl.toIsIdentification W rfl Q A x hQ hA hb he hx).2

end FurtherProofs.Orbifold.QuaternionBundle
