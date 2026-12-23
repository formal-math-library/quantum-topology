/-
Integrals over configurations of one point against bump functions.
-/
import Canon.Lemmas.Jacobi.ConfigurationPartition
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Integrals of bumps over configurations of one point

A form of top degree on one point that vanishes outside a compact subset of the domain of one
chart is integrated in that chart alone, by a partition of unity equal to one of the functions
there.  So two forms whose integrals against all smooth functions agree are equal wherever they
are continuous.

## Main results

* `Gauge.AxelrodSinger.integral_chart_of_isIntegralOverConfigurations`.
* `Gauge.AxelrodSinger.eq_of_isIntegralOverConfigurations_smul`.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter
open scoped Manifold ContDiff Topology
open Jacobi.Diagram (IsIntegralOverConfigurations configurationChartFrame configurationSign
  configurationChartDomain weightedIntegrand)

noncomputable section

namespace Gauge.AxelrodSinger

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M]

/-- A form on one point read in the chart at `y₀`, with the sign of its frame. -/
def pointReading (o : Manifold.Orientation (𝓡 3) M) (y₀ : M)
    (F : (Fin 1 → M) → (Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  configurationSign o (fun _ : Fin 1 => y₀) (fun _ => (extChartAt (𝓡 3) y₀).symm z) *
    F (fun _ => (extChartAt (𝓡 3) y₀).symm z)
      (configurationChartFrame (fun _ : Fin 1 => y₀) fun _ => (extChartAt (𝓡 3) y₀).symm z)

/-- A partition of unity subordinate to the charts whose function at `y₀` is one on the given
closed part of the chart at `y₀`. -/
theorem exists_partition_eq_one (y₀ : M) {K : Set M} (hK : IsClosed K)
    (hKy : K ⊆ (chartAt (EuclideanSpace ℝ (Fin 3)) y₀).source) :
    ∃ ρ : SmoothPartitionOfUnity M (𝓡 3) M univ,
      ρ.IsSubordinate (fun c => (chartAt (EuclideanSpace ℝ (Fin 3)) c).source) ∧
      (∀ x ∈ K, ρ y₀ x = 1) ∧ ∀ c, c ≠ y₀ → ∀ x ∈ K, ρ c x = 0 := by
  classical
  set U : M → Set M := fun c =>
    if c = y₀ then (chartAt E₃ c).source else (chartAt E₃ c).source ∩ Kᶜ
  have hU : ∀ c, IsOpen (U c) := fun c => by
    simp only [U]
    split_ifs
    · exact (chartAt E₃ c).open_source
    · exact (chartAt E₃ c).open_source.inter hK.isOpen_compl
  have hcov : (univ : Set M) ⊆ ⋃ c, U c := fun x _ => by
    by_cases hx : x ∈ K
    · exact mem_iUnion_of_mem y₀ (by simpa [U] using hKy hx)
    · refine mem_iUnion_of_mem x ?_
      simp only [U]
      split_ifs with h
      · exact h ▸ mem_chart_source E₃ x
      · exact ⟨mem_chart_source E₃ x, hx⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ U hU hcov
  have hzero : ∀ c, c ≠ y₀ → ∀ x ∈ K, ρ c x = 0 := fun c hc x hx => by
    by_contra hne
    have := hρ c (subset_tsupport _ hne)
    simp only [U, if_neg hc] at this
    exact this.2 hx
  refine ⟨ρ, fun c => (hρ c).trans ?_, fun x hx => ?_, hzero⟩
  · simp only [U]
    split_ifs
    · exact subset_rfl
    · exact inter_subset_left
  · rw [← ρ.sum_eq_one (mem_univ x), finsum_eq_single _ y₀ fun c hc => hzero c hc x hx]

/-- A form on one point vanishing off a closed part `K` of the chart at `y₀` is integrated in that
chart. -/
theorem integral_chart_of_isIntegralOverConfigurations {o : Manifold.Orientation (𝓡 3) M}
    {F : (Fin 1 → M) → (Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ} {r : ℝ}
    (h : IsIntegralOverConfigurations o F r) {y₀ : M} {K : Set M} (hK : IsClosed K)
    (hKy : K ⊆ (chartAt (EuclideanSpace ℝ (Fin 3)) y₀).source)
    (hF : ∀ x u, x 0 ∉ K → F x u = 0) :
    IntegrableOn (pointReading o y₀ F) (extChartAt (𝓡 3) y₀).target ∧
      ∫ z in (extChartAt (𝓡 3) y₀).target, pointReading o y₀ F z = r := by
  obtain ⟨ρ, hρ, hone, hzero⟩ := exists_partition_eq_one y₀ hK hKy
  obtain ⟨hint, hsum⟩ := h ρ hρ
  let e := MeasurableEquiv.funUnique (Fin 1) E₃
  have he : MeasurePreserving e volume volume := volume_preserving_funUnique (Fin 1) E₃
  have hdom : configurationChartDomain (fun _ : Fin 1 => y₀) =
      e ⁻¹' (extChartAt (𝓡 3) y₀).target := by
    ext y
    exact ⟨fun hy => hy.1 0, fun hy => ⟨fun v => by rw [Subsingleton.elim v 0]; exact hy,
      Function.injective_of_subsingleton _⟩⟩
  have hval : ∀ y : Fin 1 → E₃, weightedIntegrand o F (fun a b => ρ a b) (fun _ => y₀) y =
      pointReading o y₀ F (e y) := fun y => by
    have hy : ∀ v : Fin 1, y v = e y := fun v => by
      rw [Subsingleton.elim v 0]
      rfl
    simp only [weightedIntegrand, pointReading, hy, Fin.prod_univ_one, mul_assoc]
    by_cases hx : (extChartAt (𝓡 3) y₀).symm (e y) ∈ K
    · exact (congrArg (· * _) (hone _ hx)).trans (one_mul _)
    · exact (mul_eq_zero_of_right _ (mul_eq_zero_of_right _
        (hF (fun _ => (extChartAt (𝓡 3) y₀).symm (e y)) _ hx))).trans
        (mul_eq_zero_of_right _ (hF (fun _ => (extChartAt (𝓡 3) y₀).symm (e y)) _ hx)).symm
  refine ⟨?_, ?_⟩
  · have h0 := hint fun _ => y₀
    rw [hdom, funext hval] at h0
    exact (he.integrableOn_comp_preimage (f := pointReading o y₀ F) e.measurableEmbedding).1 h0
  · rw [← hsum, finsum_eq_single _ (fun _ : Fin 1 => y₀) fun c hc => ?_]
    · rw [hdom, funext hval]
      exact (he.setIntegral_preimage_emb e.measurableEmbedding _ _).symm
    · refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
      have hc0 : c 0 ≠ y₀ := fun h0 => hc (funext fun v => by rw [Subsingleton.elim v 0, h0])
      simp only [weightedIntegrand, Fin.prod_univ_one]
      by_cases hx : (extChartAt (𝓡 3) (c 0)).symm (y 0) ∈ K
      · exact mul_eq_zero_of_left (mul_eq_zero_of_left (hzero (c 0) hc0 _ hx) _) _
      · exact mul_eq_zero_of_right _ (hF (fun v => (extChartAt (𝓡 3) (c v)).symm (y v)) _ hx)

/-- **Two forms on one point with the same integrals against the bumps in an open set agree where
they are continuous.** -/
theorem eq_of_isIntegralOverConfigurations_smul {o : Manifold.Orientation (𝓡 3) M}
    {F F' : (Fin 1 → M) → (Fin 1 × Fin 3 → EuclideanSpace ℝ (Fin 3)) → ℝ} {y₀ : M} {W : Set M}
    (hW : IsOpen W) (hy₀ : y₀ ∈ W)
    (hWy : W ⊆ (chartAt (EuclideanSpace ℝ (Fin 3)) y₀).source)
    (hFc : ContinuousOn (fun z => F (fun _ => (extChartAt (𝓡 3) y₀).symm z)
      (configurationChartFrame (fun _ : Fin 1 => y₀) fun _ => (extChartAt (𝓡 3) y₀).symm z))
      ((extChartAt (𝓡 3) y₀).target ∩ (extChartAt (𝓡 3) y₀).symm ⁻¹' W))
    (hFc' : ContinuousOn (fun z => F' (fun _ => (extChartAt (𝓡 3) y₀).symm z)
      (configurationChartFrame (fun _ : Fin 1 => y₀) fun _ => (extChartAt (𝓡 3) y₀).symm z))
      ((extChartAt (𝓡 3) y₀).target ∩ (extChartAt (𝓡 3) y₀).symm ⁻¹' W))
    (h : ∀ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → tsupport f ⊆ W →
      ∃ r, IsIntegralOverConfigurations o (fun x u => f (x 0) * F x u) r ∧
        IsIntegralOverConfigurations o (fun x u => f (x 0) * F' x u) r) :
    F (fun _ => y₀) (fun a => EuclideanSpace.single a.2 1) =
      F' (fun _ => y₀) (fun a => EuclideanSpace.single a.2 1) := by
  classical
  set φ := extChartAt (𝓡 3) y₀ with hφ
  set O : Set E₃ := φ.target ∩ φ.symm ⁻¹' W with hO_def
  have hO : IsOpen O :=
    (continuousOn_extChartAt_symm y₀).isOpen_inter_preimage (isOpen_extChartAt_target y₀) hW
  have hz₀ : φ y₀ ∈ O := ⟨mem_extChartAt_target y₀, by
    show φ.symm (φ y₀) ∈ W
    rwa [hφ, extChartAt_to_inv]⟩
  set D : E₃ → ℝ := fun z => pointReading o y₀ F z - pointReading o y₀ F' z with hD
  have hsign : ContinuousOn
      (fun z => configurationSign o (fun _ : Fin 1 => y₀) fun _ => φ.symm z) O := by
    have hs : ∀ z ∈ O, ContinuousAt
        (fun z => configurationSign o (fun _ : Fin 1 => y₀) fun _ => φ.symm z) z := by
      intro z hz
      have hev := ((continuousOn_extChartAt_symm y₀).continuousAt
        ((isOpen_extChartAt_target y₀).mem_nhds hz.1)).eventually
          (Jacobi.ConfigurationPartition.coordinateSign_eventuallyEq o (φ.map_target hz.1))
      refine (continuousAt_const (y := Jacobi.ConfigurationPartition.coordinateSign o y₀
        (φ.symm z))).congr (hev.mono fun w hw => ?_)
      simp only [Jacobi.ConfigurationPartition.configurationSign_eq, Fin.prod_univ_one]
      exact hw.symm
    exact fun z hz => (hs z hz).continuousWithinAt
  have hDc : ContinuousOn D O :=
    ((hsign.mul hFc).sub (hsign.mul hFc')).congr fun z _ => rfl
  have hzero : ∀ᵐ z ∂(volume : Measure E₃), z ∈ O → D z = 0 := by
    refine hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hDc.locallyIntegrableOn hO.measurableSet) fun w hw hwc hws => ?_
    set f : M → ℝ := fun x => if x ∈ φ.source then w (φ x) else 0 with hf
    have hsub : Function.support f ⊆ φ.symm '' tsupport w := fun x hx => by
      simp only [hf, Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hx
      obtain ⟨hxs, hne⟩ := hx
      exact ⟨φ x, subset_tsupport w hne, φ.left_inv hxs⟩
    have hKc : IsCompact (φ.symm '' tsupport w) := hwc.isCompact.image_of_continuousOn
      ((continuousOn_extChartAt_symm y₀).mono fun z hz => (hws hz).1)
    have hKs : φ.symm '' tsupport w ⊆ W := image_subset_iff.2 fun z hz => (hws hz).2
    have hts : tsupport f ⊆ W := (closure_minimal hsub hKc.isClosed).trans hKs
    have hfs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f := by
      refine contMDiff_of_tsupport fun x hx => ?_
      have hxs : x ∈ (chartAt E₃ y₀).source := hWy (hts hx)
      refine ((hw.contMDiff.contMDiffAt (x := φ x)).comp x
        (contMDiffAt_extChartAt' (n := ∞) hxs)).congr_of_eventuallyEq ?_
      filter_upwards [(chartAt E₃ y₀).open_source.mem_nhds hxs] with x' hx'
      simp [hf, hφ, hx']
    obtain ⟨r, hr, hr'⟩ := h f hfs hts
    have hK : IsClosed (tsupport f) := isClosed_tsupport f
    have hKy : tsupport f ⊆ (chartAt E₃ y₀).source := hts.trans hWy
    obtain ⟨hi, hir⟩ := integral_chart_of_isIntegralOverConfigurations hr hK hKy fun x u hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    obtain ⟨hi', hir'⟩ := integral_chart_of_isIntegralOverConfigurations hr' hK hKy fun x u hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    have hread : ∀ z ∈ φ.target, w z • D z =
        pointReading o y₀ (fun x u => f (x 0) * F x u) z -
          pointReading o y₀ (fun x u => f (x 0) * F' x u) z := fun z hz => by
      simp only [hD, pointReading, hf, hφ, if_pos ((extChartAt (𝓡 3) y₀).map_target hz),
        (extChartAt (𝓡 3) y₀).right_inv hz, smul_eq_mul]
      ring
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := φ.target) fun z hz => by
      rw [image_eq_zero_of_notMem_tsupport fun hzw => hz (hws hzw).1, zero_smul]]
    rw [setIntegral_congr_fun (isOpen_extChartAt_target y₀).measurableSet hread,
      integral_sub hi hi', hir, hir', sub_self]
  have heq : EqOn D 0 O := Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' hO.measurableSet).2 hzero) hO hDc continuousOn_const
  have h0 := heq hz₀
  simp only [hD, pointReading, hφ, extChartAt_to_inv, Pi.zero_apply, ← mul_sub,
    mul_eq_zero, sub_eq_zero] at h0
  have hframe : configurationChartFrame (fun _ : Fin 1 => y₀) (fun _ => y₀) =
      fun a => EuclideanSpace.single a.2 (1 : ℝ) := funext fun a => by
    exact tangentCoordChange_self (mem_extChartAt_source y₀)
  rw [hframe] at h0
  refine h0.resolve_left ?_
  simp only [Jacobi.ConfigurationPartition.configurationSign_eq, Fin.prod_univ_one, Jacobi.ConfigurationPartition.coordinateSign,
    Manifold.frameSign]
  split_ifs <;> norm_num

end Gauge.AxelrodSinger

end
