/-
Convergence of connections under bundle isomorphisms, read off from convergent local gauges.
-/
import Canon.Gauge.MatrixBundle.Isomorphism
import Canon.Lemmas.Gauge.Patching.LimitForms

/-!
# Convergence under isomorphisms from local gauges

If isomorphisms of bundles are, near each point and in one member of the cover, the inverses of
local gauges in which the forms of the connections tend to that of a connection on the second
bundle with all derivatives, the pulled back connections converge smoothly on compact sets: in
another member the local gauges are multiplied by a transition function.

## Main results

* `Gauge.MatrixBundle.IsomorphismOn.convergesSmoothly_of_localGauges`: the criterion.
-/

open Set Filter
open scoped Manifold ContDiff Topology Ring

set_option maxSynthPendingDepth 3

noncomputable section

namespace Gauge.MatrixBundle

open SmoothConvergence Gauge.MatrixBundle.Connection

universe w w'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {G : Submonoid 𝔸} {P : MatrixBundle.{w} I M G} {P' : MatrixBundle.{w'} I M G} {V O : Set M}
  {σ : P.ι → M → 𝔸} {x : M} {z : E}

/-- In a local gauge which is one in a member of the cover the form of a connection is its form
there. -/
theorem Connection.gaugedForm_eq_chartForm (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G)
    (A : P.Connection) (hO : IsOpen O) (hσ : P.IsLocalGauge O σ) {j : P.ι}
    (hσj : ∀ y ∈ O ∩ P.baseSet j, σ j y = 1) (hz : z ∈ (extChartAt I x).target)
    (hy : (extChartAt I x).symm z ∈ O ∩ P.baseSet j) :
    A.gaugedForm σ x z = A.chartForm j x z := by
  have hd : fderiv ℝ (σ j ∘ (extChartAt I x).symm) z = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq (f₁ := σ j ∘ (extChartAt I x).symm)
      (f := fun _ => (1 : 𝔸)), fderiv_fun_const, Pi.zero_apply]
    filter_upwards [(continuousOn_extChartAt_symm x).isOpen_inter_preimage
      (isOpen_extChartAt_target x) (hO.inter (P.isOpen_baseSet j)) |>.mem_nhds ⟨hz, hy⟩] with w hw
    exact hσj _ hw.2
  rw [A.gaugedForm_eq hG hO hσ hz hy.1 hy.2]
  ext v
  rw [Connection.gaugedFormAt_apply, hd, hσj _ hy, Ring.inverse_one]
  simp

namespace IsomorphismOn

variable [CompleteSpace 𝔸] [FiniteDimensional ℝ E] [FiniteDimensional ℝ 𝔸]

/-- **Convergence from local gauges.**  If near every point of `V` the isomorphisms are eventually
the inverses of local gauges in which the forms of `A n` tend to that of `A'` with all derivatives,
then the pull-backs converge smoothly on compact subsets of `V`. -/
theorem convergesSmoothly_of_localGauges (hG : ∀ a ∈ G, IsUnit a ∧ a⁻¹ʳ ∈ G)
    (Φ : ℕ → IsomorphismOn P' P V) (hV : IsOpen V) (A : ℕ → P.Connection) (A' : P'.Connection)
    (h : ∀ y ∈ V, ∃ (O : Set M) (j : P'.ι) (c : M) (τ : ℕ → P.ι → M → 𝔸),
      IsOpen O ∧ y ∈ O ∧ O ⊆ P'.baseSet j ∧ O ⊆ (extChartAt I c).source ∧
      (∀ᶠ n in atTop, P.IsLocalGauge O (τ n)) ∧
      (∀ᶠ n in atTop, ∀ i, ∀ x ∈ O ∩ P.baseSet i ∩ V, (Φ n).toFun i j x = (τ n i x)⁻¹ʳ) ∧
      ∀ x ∈ O, TendstoNear atTop (fun n => (A n).gaugedForm (τ n) c) (A'.chartForm j c)
        (extChartAt I c x)) :
    ConvergesSmoothly Φ A A' := by
  refine convergesSmoothly_of_near hV fun i a x z hz => ?_
  obtain ⟨⟨⟨hzt, hzi⟩, -, hza⟩, hzV⟩ := hz
  obtain ⟨O, j, c, τ, hO, hyO, hOj, hOc, hτ, hΦ, hconv⟩ := h _ hzV
  set T : M → 𝔸 := P'.transition a j with hT
  set W : Set M := O ∩ P'.baseSet a ∩ V with hW
  have hWo : IsOpen W := (hO.inter (P'.isOpen_baseSet a)).inter hV
  have hTG : ∀ y ∈ W, T y ∈ G := fun y hy => P'.transition_mem a j y ⟨hy.1.2, hOj hy.1.1⟩
  have hTs : ∀ y ∈ W, ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ T y := fun y hy =>
    (P'.contMDiffOn_transition a j).contMDiffAt
      (((P'.isOpen_baseSet a).inter (P'.isOpen_baseSet j)).mem_nhds ⟨hy.1.2, hOj hy.1.1⟩)
  have hρ : ∀ᶠ n in atTop, P.IsLocalGauge W (τ n) := hτ.mono fun n hn =>
    ⟨fun i => (hn.contMDiffOn i).mono fun y hy => ⟨hy.1.1.1, hy.2⟩,
      fun i y hy => hn.mem i y ⟨hy.1.1.1, hy.2⟩,
      fun i k y hy => hn.mul_eq i k y ⟨hy.1.1.1, hy.2⟩⟩
  have hρ' : P'.IsLocalGauge W (P'.transition j) :=
    ⟨fun i => ((isLocalGauge_transition j).contMDiffOn i).mono fun y hy => ⟨hOj hy.1.1.1, hy.2⟩,
      fun i y hy => (isLocalGauge_transition j).mem i y ⟨hOj hy.1.1.1, hy.2⟩,
      fun i k y hy => (isLocalGauge_transition j).mul_eq i k y ⟨hOj hy.1.1.1, hy.2⟩⟩
  have hρT := hρ'.mul_left hWo hTG hTs
  have hWa : ∀ y ∈ W ∩ P'.baseSet a, T y * P'.transition j a y = 1 := fun y hy => by
    rw [hT, P'.transition_mul a j a y ⟨⟨hy.2, hOj hy.1.1.1⟩, hy.2⟩, P'.transition_self a y hy.2]
  have hyW : (extChartAt I x).symm z ∈ W := ⟨⟨hyO, hza⟩, hzV⟩
  have hD : IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' (W ∩ P.baseSet i)) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x)
      (hWo.inter (P.isOpen_baseSet i))
  have hDW : IsOpen ((extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' W) :=
    (continuousOn_extChartAt_symm x).isOpen_inter_preimage (isOpen_extChartAt_target x) hWo
  have hγ := tendstoNear_gaugedForm hG hWo hρ (fun y hy => hOc hy.1.1)
    (fun y hy => hconv y hy.1.1) hzt hyW
  have hTz : TendstoNear (atTop : Filter ℕ) (fun _ : ℕ => T ∘ (extChartAt I x).symm)
      (T ∘ (extChartAt I x).symm) z :=
    tendstoNear_const hDW ⟨hzt, hyW⟩ fun w hw => (differentiableAt_comp_symm hWo
      (fun y hy => (hTs y hy).contMDiffWithinAt) hw.1 hw.2).contDiffWithinAt
  have hinv := hTz.comp Units.isOpen
    (fun b ⟨u, hu⟩ => (hu ▸ contDiffAt_ringInverse ℝ u :
      ContDiffAt ℝ ∞ (Ring.inverse : 𝔸 → 𝔸) b).contDiffWithinAt) (hG _ (hTG _ hyW)).1
  have hdT : TendstoNear (atTop : Filter ℕ) (fun _ : ℕ => fderiv ℝ (T ∘ (extChartAt I x).symm))
      (fderiv ℝ (T ∘ (extChartAt I x).symm)) z :=
    SmoothConvergence.TendstoNear.fderiv hTz
  have key := ((hTz.prodMk hinv).prodMk (hdT.prodMk hγ)).comp isOpen_univ
    (Φ := fun p : (𝔸 × 𝔸) × ((E →L[ℝ] 𝔸) × (E →L[ℝ] 𝔸)) =>
      (ContinuousLinearMap.mul ℝ 𝔸 p.1.1).comp
          (((ContinuousLinearMap.mul ℝ 𝔸).flip p.1.2).comp p.2.2) -
        ((ContinuousLinearMap.mul ℝ 𝔸).flip p.1.2).comp p.2.1)
    (ContDiff.contDiffOn ((((ContinuousLinearMap.mul ℝ 𝔸).contDiff.comp contDiff_fst.fst).clm_comp
        ((((ContinuousLinearMap.mul ℝ 𝔸).flip).contDiff.comp contDiff_fst.snd).clm_comp
          contDiff_snd.snd)).sub
      ((((ContinuousLinearMap.mul ℝ 𝔸).flip).contDiff.comp contDiff_fst.snd).clm_comp
        contDiff_snd.fst))) (mem_univ _)
  refine key.congr (hD.mem_nhds ⟨hzt, hyW, hzi⟩) ?_ fun w hw => ?_
  · filter_upwards [hρ, hΦ] with n hn hn' w hw
    show (ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1)).symm _ = _
    rw [ofSubsingleton_symm_formInChartB_pullbackForm hG (Φ n) (A n) hWo
      (hn.mul_left hWo hTG hTs) (fun y hy => ?_) hw.1 hw.2,
      (A n).gaugedForm_mul hG hWo hn hTG hTs (hn.mul_left hWo hTG hTs) hw.1 hw.2.1]
    · rfl
    · obtain ⟨⟨⟨hyo, hya⟩, hyV⟩, hyi⟩ := hy
      have hyj := hOj hyo
      rw [(Φ n).compatible i i j a y ⟨⟨⟨hyi, hyi⟩, hyj, hya⟩, hyV⟩, P.transition_self i y hyi,
        one_mul, hn' i y ⟨⟨hyo, hyi⟩, hyV⟩]
      have hu := (hG _ (hn.mem i y ⟨⟨⟨hyo, hya⟩, hyV⟩, hyi⟩)).1
      have h1 : IsUnit (T y) := (hG _ (hTG y ⟨⟨hyo, hya⟩, hyV⟩)).1
      refine (h1.mul hu).mul_left_cancel ?_
      rw [Ring.mul_inverse_cancel _ (h1.mul hu), mul_assoc, ← mul_assoc (τ n i y),
        Ring.mul_inverse_cancel _ hu, one_mul, hWa y ⟨⟨⟨hyo, hya⟩, hyV⟩, hya⟩]
  · have hwj : (extChartAt I x).symm w ∈ P'.baseSet j := hOj hw.2.1.1.1
    have hwc : (extChartAt I x).symm w ∈ (extChartAt I c).source := hOc hw.2.1.1.1
    show (ContinuousAlternatingMap.ofSubsingleton ℝ E 𝔸 (0 : Fin 1)).symm _ = _
    refine (show A'.chartForm a x w = _ from ?_)
    rw [← A'.gaugedForm_eq_chartForm hG hWo hρT hWa hw.1 ⟨hw.2.1, hw.2.1.1.2⟩,
      A'.gaugedForm_mul hG hWo hρ' hTG hTs hρT hw.1 hw.2.1,
      A'.gaugedForm_change_chart hG hWo hρ' hw.1 hw.2.1 hwc,
      A'.gaugedForm_eq_chartForm hG hWo hρ' (fun y hy => P'.transition_self j y hy.2)
        ((extChartAt I c).map_source hwc)
        (by rw [(extChartAt I c).left_inv hwc]; exact ⟨hw.2.1, hwj⟩)]
    rfl

end IsomorphismOn

end Gauge.MatrixBundle
