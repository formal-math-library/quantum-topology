/-
Connections which are joined along a shell.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Cancel
import Canon.Lemmas.Topology.ConnectedBetween

/-!
# Connections which are joined along a shell

Two connections on the two sides of a shell, which a gauge transformation of the shell turns into
each other, have together the charge of a connection up to an integer.  If this integer is zero, the
gauge transformation extends over one of the sides, and the connections are joined.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_int_charge_joined`: the charge, and the
  joined connection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (quaternionBasis)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A B C : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {v w : M → ℍ[ℝ]} {O K K₁ : Set M} {x : M}

/-- The transform by the inverse. -/
theorem gaugeTransform_inv_gaugeTransform (hw : F.IsSmoothAt w x) (h0 : w x ≠ 0) :
    F.gaugeTransform (fun y => (w y)⁻¹) (F.gaugeTransform w A) x = A x := by
  rw [← gaugeTransform_mul_apply hw.isDiffAt (isSmoothAt_inv hw h0).isDiffAt h0]
  refine (gaugeTransform_congr (w := 1) ?_).trans (congrFun (gaugeTransform_one A) x)
  filter_upwards [hw.continuousAt_norm.eventually_ne (norm_ne_zero_iff.2 h0)] with y hy
  exact mul_inv_cancel₀ (norm_ne_zero_iff.1 hy)

/-- The transform of a connection at a point depends on the connection at this point only. -/
theorem gaugeTransform_eq_of_eq (h : A x = B x) :
    F.gaugeTransform w A x = F.gaugeTransform w B x := by
  simp only [gaugeTransform, h]

variable [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]

/-- A connection off a compact set is one of the bundle off a neighbourhood. -/
private theorem exists_isConnection_eq_off (hK : IsCompact K) (hKK₁ : K ⊆ interior K₁)
    (hA : ∀ x ∉ K, F.forms.IsSmoothAt A x ∧ ∀ i, (A x i).re = 0) :
    ∃ A', F.IsConnection A' ∧ ∀ x ∉ K₁, A' x = A x := by
  obtain ⟨φ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    hK.isClosed (isOpen_interior (s := K₁)).isClosed_compl (disjoint_compl_right_iff_subset.2 hKK₁)
  refine ⟨fun x => φ x • A x, ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩,
    fun x hx => ?_⟩
  · by_cases hx : x ∈ K
    · refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      rw [hy, zero_smul, Pi.zero_apply]
    · exact (hA x hx).1.smul φ.contMDiff.contMDiffAt
  · by_cases hx : x ∈ K
    · simp [(h0.filter_mono (nhds_le_nhdsSet hx)).self_of_nhds]
    · simp [(hA x hx).2 i]
  · have h2 := h1.filter_mono (nhds_le_nhdsSet
      (show x ∈ (interior K₁)ᶜ from fun h => hx (interior_subset h)))
    simp only [h2.self_of_nhds, one_smul]

variable [I.Boundaryless]

/-- A gauge transformation of a shell is a section off a smaller shell. -/
private theorem exists_isSmooth_shell (hO : IsOpen O) (hOc : IsPreconnected O) (hK : IsCompact K)
    (hKO : K ⊆ O) (hv : ∀ x ∈ O \ K, F.IsSmoothAt v x) :
    ∃ (O₁ K₁ : Set M) (w : M → ℍ[ℝ]), IsOpen O₁ ∧ IsPreconnected O₁ ∧ O₁ ⊆ O ∧ IsCompact K₁ ∧
      K ⊆ interior K₁ ∧ K₁ ⊆ O₁ ∧ F.IsSmooth w ∧ ∀ x ∈ O₁, x ∉ K₁ → w x = v x := by
  have : LocallyConnectedSpace H := I.toHomeomorph.isOpenEmbedding.locallyConnectedSpace
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨O₁, hO₁, hO₁c, hKO₁, hO₁O⟩ := hOc.exists_between hO hK hKO
  obtain ⟨K₁, hK₁, hKK₁, hK₁O₁⟩ := exists_compact_between hK hO₁ hKO₁
  obtain ⟨φ, h0, h1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞)) I
    (hK.isClosed.union hO.isClosed_compl) (isClosed_closure.sdiff (isOpen_interior (s := K₁)))
    (s := K ∪ Oᶜ) (t := closure O₁ \ interior K₁) (disjoint_left.2 fun x hx hx1 =>
      hx.elim (fun h => hx1.2 (hKK₁ h)) fun h => h (hO₁O hx1.1))
  refine ⟨O₁, K₁, fun x => φ x • v x, hO₁, hO₁c, subset_closure.trans hO₁O, hK₁, hKK₁, hK₁O₁,
    MetricBundle.isSmooth_iff.2 fun x => ?_, fun x hx hx1 => ?_⟩
  · by_cases hx : x ∈ O \ K
    · exact (hv x hx).smul φ.contMDiff.contMDiffAt
    · have h2 : x ∈ K ∪ Oᶜ := by
        by_contra h
        exact hx ⟨not_not.1 fun h3 => h (.inr h3), fun h3 => h (.inl h3)⟩
      refine (MetricBundle.isSmooth_zero.isSmoothAt x).congr_of_eventuallyEq ?_
      filter_upwards [h0.filter_mono (nhds_le_nhdsSet h2)] with y hy
      rw [hy, zero_smul, Pi.zero_apply]
  · have h2 := h1.filter_mono (nhds_le_nhdsSet (show x ∈ closure O₁ \ interior K₁ from
      ⟨subset_closure hx, fun h => hx1 (interior_subset h)⟩))
    simp only [h2.self_of_nhds, one_smul]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- **Connections which are joined along a shell.**  The connection `A` off a compact part `K` of
the connected open set `O` is joined to the connection `B` on `O` by a gauge transformation near the
boundary.  The charge of the two parts differs from that of the bundle by an integer; if it is zero,
the gauge transformation extends over `O`, and the two parts form a connection of the bundle. -/
theorem exists_int_charge_joined (hE : finrank ℝ E = 4) (hO : IsOpen O)
    (hOc : IsPreconnected O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hA : ∀ x ∉ K, F.forms.IsSmoothAt A x ∧ ∀ i, (A x i).re = 0) (hB : F.IsConnection B)
    (hv : ∀ x ∈ O \ K, F.IsSmoothAt v x ∧ ‖v x‖ = 1 ∧ B x = F.gaugeTransform v A x)
    (hC : F.IsConnection C) :
    ∃ n : ℤ, ∫ x in Oᶜ, F.chargeDensity A x ∂T.volume + ∫ x in O, F.chargeDensity B x ∂T.volume =
        ∫ x, F.chargeDensity C x ∂T.volume + 2 * Real.pi ^ 2 * n ∧
      (n = 0 → ∃ (D : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) (w : M → ℍ[ℝ]) (L : Set M),
        F.IsConnection D ∧ (∀ x ∉ O, D x = A x) ∧
        (∀ x ∈ O, F.IsSmoothAt w x ∧ ‖w x‖ = 1 ∧ B x = F.gaugeTransform w D x) ∧
        IsClosed L ∧ L ⊆ O ∧ ∀ x ∉ L, w x = v x) := by
  classical
  obtain ⟨O₁, K₁, w, hO₁, hO₁c, hO₁O, hK₁, hKK₁, hK₁O₁, hw, hwv⟩ :=
    exists_isSmooth_shell hO hOc hK hKO fun x hx => (hv x hx).1
  obtain ⟨A', hA', hA'A⟩ := exists_isConnection_eq_off hK hKK₁ hA
  have hKK₁' : K ⊆ K₁ := hKK₁.trans interior_subset
  have hv' {x : M} (hx : x ∈ O) (hx1 : x ∉ K₁) := hv x ⟨hx, fun h => hx1 (hKK₁' h)⟩
  -- the zeros of the section
  obtain ⟨w₁, L, hw₁, hL, hKL, hLO₁, hw₁L, hr, hfin⟩ := MetricBundle.exists_forall_isRegularAt hE hw
    hO₁ hK₁ hK₁O₁ fun x hx hx1 => norm_ne_zero_iff.1 (by
      rw [hwv x hx hx1, (hv' (hO₁O hx) hx1).2.1]
      exact one_ne_zero)
  have hw₁v {x : M} (hx : x ∈ O₁) (hx1 : x ∉ L) : w₁ x = v x :=
    (hw₁L x hx1).trans (hwv x hx fun h => hx1 (hKL h))
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : ℝ) = ∑ p ∈ hfin.toFinset,
      (SignType.sign (quaternionBasis.det fun l => F.deriv l w₁ p) : ℝ) :=
    ⟨∑ p ∈ hfin.toFinset, SignType.sign (quaternionBasis.det fun l => F.deriv l w₁ p), by
      push_cast
      rfl⟩
  have h1 : ∫ x in O₁, (F.chargeDensity B x - F.chargeDensity A' x) ∂T.volume =
      2 * Real.pi ^ 2 * n := by
    rw [hn]
    refine setIntegral_chargeDensity_sub_eq_sum hE hA' hB hw₁ hO₁ hr hfin hL hLO₁ fun x hx hx1 => ?_
    have hx2 : x ∉ K₁ := fun h => hx1 (hKL h)
    rw [(hv' (hO₁O hx) hx2).2.2, gaugeTransform_eq_of_eq (hA'A x hx2).symm]
    refine gaugeTransform_congr ?_
    filter_upwards [hO₁.mem_nhds hx, hL.isClosed.isOpen_compl.mem_nhds hx1] with y hy hy1
    rw [hw₁v hy hy1, (hv' (hO₁O hy) fun h => hy1 (hKL h)).2.1, inv_one, one_smul]
  refine ⟨n, ?_, fun hn0 => ?_⟩
  · have hi {A : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} (hA : F.IsConnection A) :
        Integrable (F.chargeDensity A) T.volume :=
      (continuous_chargeDensity hA).integrable_of_hasCompactSupport (.of_compactSpace _)
    have h2 := (setIntegral_chargeDensity_sub_eq_zero hA' hC isOpen_univ isCompact_univ subset_rfl
      fun x _ hx => (hx (mem_univ x)).elim).2
    have h3 : ∫ x in Oᶜ, F.chargeDensity A x ∂T.volume =
        ∫ x in Oᶜ, F.chargeDensity A' x ∂T.volume :=
      setIntegral_congr_fun hO.measurableSet.compl fun x hx => by
        refine (chargeDensity_congr ?_).symm
        filter_upwards [hK₁.isClosed.isOpen_compl.mem_nhds fun h => hx (hO₁O (hK₁O₁ h))] with y hy
          using hA'A y hy
    have h4 : ∫ x in O, (F.chargeDensity B x - F.chargeDensity A' x) ∂T.volume =
        ∫ x in O₁, (F.chargeDensity B x - F.chargeDensity A' x) ∂T.volume := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO.measurableSet hO₁O fun x hx => ?_
      have hx1 : x ∉ K₁ := fun h => hx.2 (hK₁O₁ h)
      have h5 : B =ᶠ[𝓝 x] F.gaugeTransform v A' := by
        filter_upwards [hO.mem_nhds hx.1, hK₁.isClosed.isOpen_compl.mem_nhds hx1] with y hy hy1
        exact (hv' hy hy1).2.2.trans (gaugeTransform_eq_of_eq (hA'A y hy1).symm)
      have h6 := hv' hx.1 hx1
      rw [chargeDensity_congr h5, chargeDensity_gaugeTransform (hA'.1.isDiffAt x) h6.1
        (norm_ne_zero_iff.1 (h6.2.1.trans_ne one_ne_zero)), sub_self]
    rw [Measure.restrict_univ, integral_sub (hi hC) (hi hA'), sub_eq_zero] at h2
    rw [integral_sub (hi hB).integrableOn (hi hA').integrableOn, h1, sub_eq_iff_eq_add] at h4
    rw [h3, h4, h2, ← integral_add_compl hO.measurableSet (hi hA')]
    ring
  · obtain ⟨u, L₁, hu, hL₁, hL₁O₁, huL₁, hu0⟩ := exists_isSmooth_forall_ne_zero hE hw₁ hO₁ hO₁c hr
      hfin (by rw [← hn, hn0, Int.cast_zero])
    let w₂ : M → ℍ[ℝ] := fun x => if x ∈ O₁ then ‖u x‖⁻¹ • u x else v x
    have hL₂ : IsClosed (L ∪ L₁) := (hL.union hL₁).isClosed
    have hL₂O : L ∪ L₁ ⊆ O := (union_subset hLO₁ hL₁O₁).trans hO₁O
    have hw₂O {x : M} (hx : x ∈ O₁) : w₂ x = ‖u x‖⁻¹ • u x := if_pos hx
    have hw₂v {x : M} (hx : x ∉ L ∪ L₁) : w₂ x = v x := by
      by_cases hx1 : x ∈ O₁
      · have h2 : u x = v x := (huL₁ x fun h => hx (.inr h)).trans (hw₁v hx1 fun h => hx (.inl h))
        rw [hw₂O hx1, h2, (hv' (hO₁O hx1) fun h => hx (.inl (hKL h))).2.1, inv_one, one_smul]
      · exact if_neg hx1
    have hw₂ {x : M} (hx : x ∈ O) : F.IsSmoothAt w₂ x ∧ ‖w₂ x‖ = 1 := by
      by_cases hx1 : x ∈ O₁
      · refine ⟨(isSmoothAt_normalize (hu.isSmoothAt x) (hu0 x hx1)).congr_of_eventuallyEq ?_, ?_⟩
        · filter_upwards [hO₁.mem_nhds hx1] with y hy using hw₂O hy
        · rw [hw₂O hx1]
          exact norm_smul_inv_norm (hu0 x hx1)
      · have hx2 : x ∉ L ∪ L₁ := fun h => hx1 (union_subset hLO₁ hL₁O₁ h)
        have h2 := hv' hx fun h => hx1 (hK₁O₁ h)
        refine ⟨h2.1.congr_of_eventuallyEq ?_, (hw₂v hx2).symm ▸ h2.2.1⟩
        filter_upwards [hL₂.isOpen_compl.mem_nhds hx2] with y hy using hw₂v hy
    let D : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := fun x =>
      if x ∈ O then F.gaugeTransform (fun y => (w₂ y)⁻¹) B x else A x
    have hw₂0 {x : M} (hx : x ∈ O) : w₂ x ≠ 0 :=
      norm_ne_zero_iff.1 ((hw₂ hx).2.trans_ne one_ne_zero)
    have hDO {x : M} (hx : x ∈ O) : D x = F.gaugeTransform (fun y => (w₂ y)⁻¹) B x := if_pos hx
    have hDA {x : M} (hx : x ∉ L ∪ L₁) : D x = A x := by
      by_cases hx1 : x ∈ O
      · have h2 := hv' hx1 fun h => hx (.inl (hKL h))
        rw [hDO hx1, gaugeTransform_eq_of_eq h2.2.2, ← gaugeTransform_inv_gaugeTransform (A := A)
          h2.1 (norm_ne_zero_iff.1 (h2.2.1.trans_ne one_ne_zero))]
        refine gaugeTransform_congr ?_
        filter_upwards [hL₂.isOpen_compl.mem_nhds hx] with y hy
        rw [hw₂v hy]
      · exact if_neg hx1
    have hDn {x : M} (hx : x ∉ O) : D =ᶠ[𝓝 x] A := by
      filter_upwards [hL₂.isOpen_compl.mem_nhds fun h => hx (hL₂O h)] with y hy using hDA hy
    have hDs {x : M} (hx : x ∈ O) := hB.isSmoothAt_gaugeTransform (x := x)
      (u := fun y => (w₂ y)⁻¹) (by
        filter_upwards [hO.mem_nhds hx] with y hy
        exact ⟨isSmoothAt_inv (hw₂ hy).1 (hw₂0 hy), by simp [(hw₂ hy).2]⟩)
    refine ⟨D, w₂, L ∪ L₁, ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x => ?_⟩,
      fun x hx => if_neg hx, fun x hx => ⟨(hw₂ hx).1, (hw₂ hx).2, ?_⟩, hL₂, hL₂O, fun x => hw₂v⟩
    · by_cases hx : x ∈ O
      · refine (hDs hx).1.congr_of_eventuallyEq ?_
        filter_upwards [hO.mem_nhds hx] with y hy using hDO hy
      · exact (hA x fun h => hx (hKO h)).1.congr_of_eventuallyEq (hDn hx)
    · by_cases hx : x ∈ O
      · rw [hDO hx]
        exact (hDs hx).2
      · rw [(hDn hx).self_of_nhds]
        exact (hA x fun h => hx (hKO h)).2
    · rw [gaugeTransform_eq_of_eq (hDO hx), ← gaugeTransform_inv_gaugeTransform (A := B)
        (isSmoothAt_inv (hw₂ hx).1 (hw₂0 hx)) (inv_ne_zero (hw₂0 hx))]
      simp only [inv_inv]

end FurtherProofs.InstantonKnot.QuaternionBundle
