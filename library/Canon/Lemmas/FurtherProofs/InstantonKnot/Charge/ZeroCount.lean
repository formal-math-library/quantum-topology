/-
The number of zeros of a section in an open set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Limits

/-!
# The number of zeros in an open set

Let a section of a bundle of quaternion algebras over a four-manifold have finitely many zeros in an
open set, none of them degenerate.  Their number, counted with the signs of the Jacobians, is the
change of the charge under the normalised section, and depends only on the section off a compact
part of the open set.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.setIntegral_chargeDensity_sub_eq_sum`: the change
  of the charge.
* `FurtherProofs.InstantonKnot.QuaternionBundle.sum_sign_eq_sum_sign`: the number of zeros.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory Module
open FurtherProofs.PropertyP (quaternionBasis)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {v w : M → ℍ[ℝ]} {O L : Set M}

/-- Connections which agree in an open set off a compact part have the same charge there. -/
theorem setIntegral_chargeDensity_sub_eq_zero (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hO : IsOpen O) (hL : IsCompact L) (hLO : L ⊆ O) (h : ∀ x ∈ O, x ∉ L → B x = A x) :
    IntegrableOn (fun x => F.chargeDensity B x - F.chargeDensity A x) O T.volume ∧
      ∫ x in O, (F.chargeDensity B x - F.chargeDensity A x) ∂T.volume = 0 := by
  classical
  let C : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ] := fun x => if x ∈ O then B x else A x
  have hCO : ∀ x ∈ O, C =ᶠ[𝓝 x] B := fun x hx => by
    filter_upwards [hO.mem_nhds hx] with y hy using if_pos hy
  have hCL : ∀ x ∉ L, C x = A x := fun x hx => by
    by_cases hxO : x ∈ O
    · exact (if_pos hxO).trans (h x hxO hx)
    · exact if_neg hxO
  have hCL' : ∀ x ∉ L, C =ᶠ[𝓝 x] A := fun x hx => by
    filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with y hy using hCL y hy
  have hC : F.IsConnection C := by
    refine ⟨MetricBundle.isSmooth_iff.2 fun x => ?_, fun x i => ?_⟩
    · by_cases hx : x ∈ O
      · exact (hB.1.isSmoothAt x).congr_of_eventuallyEq (hCO x hx)
      · exact (hA.1.isSmoothAt x).congr_of_eventuallyEq (hCL' x fun h1 => hx (hLO h1))
    · by_cases hx : x ∈ O
      · rw [(hCO x hx).self_of_nhds]
        exact hB.2 x i
      · rw [hCL x fun h1 => hx (hLO h1)]
        exact hA.2 x i
  have h1 := integral_chargeDensity_sub_eq_zero hA hC (HasCompactSupport.intro hL fun x hx =>
    by rw [hCL x hx, sub_self])
  have h2 := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := T.volume) (s := O)
    (f := fun x => F.chargeDensity C x - F.chargeDensity A x) fun x hx => by
      rw [chargeDensity_congr (hCL' x fun h1 => hx (hLO h1)), sub_self]
  have h3 : ∀ x ∈ O, F.chargeDensity C x - F.chargeDensity A x =
      F.chargeDensity B x - F.chargeDensity A x := fun x hx => by
    rw [chargeDensity_congr (hCO x hx)]
  exact ⟨h1.1.integrableOn.congr_fun h3 hO.measurableSet,
    (setIntegral_congr_fun hO.measurableSet h3).symm.trans (h2.trans h1.2)⟩

omit [BorelSpace E] [MeasurableSpace E] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A smaller open set on which a section is bounded from below near the boundary. -/
theorem exists_forall_le_norm (hw : F.IsSmooth w) (hO : IsOpen O)
    (hwf : {x ∈ O | w x = 0}.Finite) (hL : IsCompact L) (hLO : L ⊆ O) :
    ∃ O₁ L₁ : Set M, IsOpen O₁ ∧ O₁ ⊆ O ∧ IsCompact L₁ ∧ L₁ ⊆ O₁ ∧ L ⊆ L₁ ∧
      {x ∈ O | w x = 0} ⊆ L₁ ∧ ∃ c > 0, ∀ x ∈ O₁, x ∉ L₁ → c ≤ ‖w x‖ := by
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L₁, hL₁, hZL₁, hL₁O⟩ := exists_compact_between (hL.union hwf.isCompact) hO
    (union_subset hLO fun x hx => hx.1)
  obtain ⟨L₂, hL₂, hL₁₂, hL₂O⟩ := exists_compact_between hL₁ hO hL₁O
  obtain ⟨c, hc, hcw⟩ := (hL₂.diff (isOpen_interior (s := L₁))).exists_forall_le'
    (f := fun x => ‖w x‖) hw.continuous_norm.continuousOn (a := 0) fun x hx => norm_pos_iff.2
      fun h0 => hx.2 (hZL₁ (.inr ⟨hL₂O hx.1, h0⟩))
  exact ⟨interior L₂, L₁, isOpen_interior, interior_subset.trans hL₂O, hL₁, hL₁₂,
    fun x hx => interior_subset (hZL₁ (.inl hx)), fun x hx => interior_subset (hZL₁ (.inr hx)), c,
    hc, fun x hx hx1 => hcw x ⟨interior_subset hx, fun h1 => hx1 (interior_subset h1)⟩⟩

/-- **The change of the charge is the number of zeros.** -/
theorem setIntegral_chargeDensity_sub_eq_sum (hE : finrank ℝ E = 4) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hw : F.IsSmooth w) (hO : IsOpen O) (hwr : ∀ x ∈ O, F.IsRegularAt w x)
    (hwf : {x ∈ O | w x = 0}.Finite) (hL : IsCompact L) (hLO : L ⊆ O)
    (h : ∀ x ∈ O, x ∉ L → B x = F.gaugeTransform (fun y => ‖w y‖⁻¹ • w y) A x) :
    ∫ x in O, (F.chargeDensity B x - F.chargeDensity A x) ∂T.volume =
      2 * Real.pi ^ 2 * ∑ p ∈ hwf.toFinset,
        (SignType.sign (quaternionBasis.det fun l => F.deriv l w p) : ℝ) := by
  obtain ⟨O₁, L₁, hO₁, hO₁O, hL₁, hL₁O₁, hLL₁, hZL₁, c, hc, hcw⟩ :=
    exists_forall_le_norm hw hO hwf hL hLO
  have hwf' : {x ∈ O₁ | w x = 0}.Finite := hwf.subset fun x hx => ⟨hO₁O hx.1, hx.2⟩
  obtain ⟨C, hC, hCL, hCi, hCs⟩ := exists_isConnection_setIntegral_charge_sub hE hA hw hO₁
    (fun x hx => hwr x (hO₁O hx)) hwf' hL₁ hL₁O₁ hc hcw
  have hBC : ∀ x ∈ O₁, x ∉ L₁ → C x = B x := fun x hx hx1 =>
    (hCL x hx hx1).trans (h x (hO₁O hx) fun h1 => hx1 (hLL₁ h1)).symm
  have h0 := setIntegral_chargeDensity_sub_eq_zero hB hC hO₁ hL₁ hL₁O₁ hBC
  have h1 := integral_sub hCi h0.1
  simp only [sub_sub_sub_cancel_left] at h1
  have hf0 : hwf'.toFinset = hwf.toFinset := Finset.ext fun x => by
    simp only [Finite.mem_toFinset]
    exact ⟨fun hx => ⟨hO₁O hx.1, hx.2⟩, fun hx => ⟨hL₁O₁ (hZL₁ hx), hx.2⟩⟩
  rw [h0.2, sub_zero, hCs, hf0] at h1
  rw [← h1]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hO.measurableSet hO₁O fun x hx => ?_
  have hx1 : x ∉ L₁ := fun h2 => hx.2 (hL₁O₁ h2)
  have h0 : w x ≠ 0 := fun h2 => hx1 (hZL₁ ⟨hx.1, h2⟩)
  have h2 : B =ᶠ[𝓝 x] F.gaugeTransform (fun y => ‖w y‖⁻¹ • w y) A := by
    filter_upwards [hO.mem_nhds hx.1, hL.isClosed.isOpen_compl.mem_nhds fun h3 => hx1 (hLL₁ h3)]
      with y hy hy1 using h y hy hy1
  rw [chargeDensity_congr h2, chargeDensity_gaugeTransform (hA.1.isDiffAt x)
    (isSmoothAt_normalize (hw.isSmoothAt x) h0) (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h0))
      h0), sub_self]

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- **The number of zeros of a section** in an open set, counted with signs, depends only on the
section off a compact part. -/
theorem sum_sign_eq_sum_sign (hE : finrank ℝ E = 4) (hv : F.IsSmooth v) (hw : F.IsSmooth w)
    (hO : IsOpen O) (hvr : ∀ x ∈ O, F.IsRegularAt v x) (hwr : ∀ x ∈ O, F.IsRegularAt w x)
    (hvf : {x ∈ O | v x = 0}.Finite) (hwf : {x ∈ O | w x = 0}.Finite) (hL : IsCompact L)
    (hLO : L ⊆ O) (h : ∀ x ∈ O, x ∉ L → w x = v x) :
    ∑ p ∈ hwf.toFinset, (SignType.sign (quaternionBasis.det fun l => F.deriv l w p) : ℝ) =
      ∑ p ∈ hvf.toFinset, (SignType.sign (quaternionBasis.det fun l => F.deriv l v p) : ℝ) := by
  borelize E M
  obtain ⟨O₁, L₁, hO₁, hO₁O, hL₁, hL₁O₁, hLL₁, hZL₁, c, hc, hcv⟩ :=
    exists_forall_le_norm hv hO hvf (hL.union hwf.isCompact)
      (union_subset hLO fun x hx => hx.1)
  have hvf' : {x ∈ O₁ | v x = 0}.Finite := hvf.subset fun x hx => ⟨hO₁O hx.1, hx.2⟩
  have hwf' : {x ∈ O₁ | w x = 0}.Finite := hwf.subset fun x hx => ⟨hO₁O hx.1, hx.2⟩
  obtain ⟨B, hB, hBL, -, hBs⟩ := exists_isConnection_setIntegral_charge_sub hE F.isConnection_zero
    hv hO₁ (fun x hx => hvr x (hO₁O hx)) hvf' hL₁ hL₁O₁ hc hcv
  have h1 := setIntegral_chargeDensity_sub_eq_sum hE F.isConnection_zero hB hw hO₁
    (fun x hx => hwr x (hO₁O hx)) hwf' hL₁ hL₁O₁ fun x hx hx1 => by
      rw [hBL x hx hx1]
      refine gaugeTransform_congr ?_
      filter_upwards [hO₁.mem_nhds hx, hL₁.isClosed.isOpen_compl.mem_nhds hx1] with y hy hy1
      rw [h y (hO₁O hy) fun h2 => hy1 (hLL₁ (.inl h2))]
  have hv0 : hvf'.toFinset = hvf.toFinset := Finset.ext fun x => by
    simp only [Finite.mem_toFinset]
    exact ⟨fun hx => ⟨hO₁O hx.1, hx.2⟩, fun hx => ⟨hL₁O₁ (hZL₁ hx), hx.2⟩⟩
  have hw0 : hwf'.toFinset = hwf.toFinset := Finset.ext fun x => by
    simp only [Finite.mem_toFinset]
    exact ⟨fun hx => ⟨hO₁O hx.1, hx.2⟩, fun hx => ⟨hL₁O₁ (hLL₁ (.inr hx)), hx.2⟩⟩
  rw [← hv0, ← hw0]
  exact mul_left_cancel₀ (by positivity) (h1.symm.trans hBs)

end FurtherProofs.InstantonKnot.QuaternionBundle
