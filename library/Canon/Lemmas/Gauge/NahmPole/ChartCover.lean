/-
Finite covers of a compact four-manifold with boundary by oriented charts, one of them isolated.
-/
import Canon.Gauge.MatrixBundle
import Canon.Lemmas.Gauge.NahmPole.AdaptedChart
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Finite covers with a bump in one chart only

A compact four-manifold with boundary is covered by finitely many cores of oriented charts, each
chart in a member of the cover of a given bundle and each core with compact closure in its chart,
so that some interior point has a bump function seen by one core only.

## Main results

* `KapustinWitten.exists_chartCover_bump`: such a cover and such a function.
* `KapustinWitten.integral_fderiv_smul_eq_neg`: integration by parts against a test function.
* `KapustinWitten.exists_integral_fderiv_mul_ne_zero`: a bump is not constant along `y`.
-/

open Set Filter MeasureTheory
open scoped Manifold ContDiff Bundle Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- Round every point there are an oriented chart inside a member of the cover and an open set
with compact closure in that chart. -/
theorem exists_isOrientedChart_core [T2Space W] [CompactSpace W]
    (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G) (o : Manifold.Orientation (𝓡∂ 4) W) (x : W) :
    ∃ φ i, IsOrientedChart o φ ∧ φ.source ⊆ P.baseSet i ∧
      ∃ O : Set W, IsOpen O ∧ x ∈ O ∧ IsCompact (closure O) ∧ closure O ⊆ φ.source := by
  obtain ⟨i, hi⟩ := P.exists_mem x
  obtain ⟨φ, hx, hsub, hφ⟩ := exists_isOrientedChart_subset o ((P.isOpen_baseSet i).mem_nhds hi)
  obtain ⟨K, hK, hxK, hKφ⟩ := exists_compact_subset φ.open_source hx
  refine ⟨φ, i, hφ, hsub, interior K, isOpen_interior, hxK, ?_, ?_⟩
  · exact hK.of_isClosed_subset isClosed_closure
      (closure_minimal interior_subset hK.isClosed)
  · exact (closure_minimal interior_subset hK.isClosed).trans hKφ

/-- A finite cover by cores of oriented charts with a bump function, supported where `y > 0` in the
coordinates of the first chart, whose support meets no other core. -/
theorem exists_chartCover_bump [T2Space W] [CompactSpace W] [Nonempty W]
    (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G) (o : Manifold.Orientation (𝓡∂ 4) W) :
    ∃ (n : ℕ) (chart : Fin (n + 1) → OpenPartialHomeomorph W (EuclideanHalfSpace 4))
      (triv : Fin (n + 1) → P.ι) (core : Fin (n + 1) → Set W),
      (∀ c, IsOrientedChart o (chart c)) ∧ (∀ c, (chart c).source ⊆ P.baseSet (triv c)) ∧
      (∀ c, IsOpen (core c)) ∧ (∀ c, IsCompact (closure (core c))) ∧
      (∀ c, closure (core c) ⊆ (chart c).source) ∧ (∀ x, ∃ c, x ∈ core c) ∧
      ∃ b : Coord → ℝ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧
        tsupport b ⊆ domain (chart 0) ∩ param (chart 0) ⁻¹' core 0 ∩ {z | 0 < z 3} ∧
        (∀ c, c ≠ 0 → ∀ z ∈ tsupport b, param (chart 0) z ∉ core c) ∧
        ∃ z₀, b z₀ = 1 := by
  choose φ i hφ hi O hO hxO hOc hOφ using fun x : W => exists_isOrientedChart_core P o x
  obtain ⟨x₁⟩ := ‹Nonempty W›
  have hz₁ : coords (φ x₁) x₁ ∈ domain (φ x₁) :=
    coords_mem_domain (hOφ x₁ (subset_closure (hxO x₁)))
  set z₁ := coords (φ x₁) x₁
  have hN : domain (φ x₁) ∩ param (φ x₁) ⁻¹' O x₁ ∈ 𝓝[domain (φ x₁)] z₁ :=
    inter_mem self_mem_nhdsWithin
      (((contMDiffOn_param (hφ x₁).1).continuousOn z₁ hz₁).preimage_mem_nhdsWithin
        ((hO x₁).mem_nhds (by rw [param_coords (hOφ x₁ (subset_closure (hxO x₁)))]; exact hxO x₁)))
  obtain ⟨D, hD, hDeq⟩ := exists_isOpen_domain_eq (φ x₁)
  obtain ⟨V, hV, hzV, hVN⟩ := mem_nhdsWithin.1 hN
  have hz₁D : z₁ ∈ D := (hDeq ▸ hz₁ : _).1
  obtain ⟨s, hs, hs₀⟩ : ∃ s : ℝ, z₁ + s • (Pi.single 3 1 : Coord) ∈ V ∩ D ∧ 0 < s := by
    have hc : Continuous fun s : ℝ => z₁ + s • (Pi.single 3 1 : Coord) := by fun_prop
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), z₁ + s • (Pi.single 3 1 : Coord) ∈ V ∩ D :=
      nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds
        ((hV.inter hD).mem_nhds (by simpa using ⟨hzV, hz₁D⟩)))
    exact (hev.and self_mem_nhdsWithin).exists
  set z₀ := z₁ + s • (Pi.single 3 1 : Coord) with hz₀
  have hz₀3 : 0 < z₀ 3 := by
    have h0 := nonneg_of_mem_domain hz₁
    simp only [hz₀, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    linarith
  have hz₀dom : z₀ ∈ domain (φ x₁) := by
    rw [hDeq]
    exact ⟨hs.2, hz₀3.le⟩
  let Ω := domain (φ x₁) ∩ param (φ x₁) ⁻¹' O x₁ ∩ {z | 0 < z 3}
  have hΩ : IsOpen Ω := by
    rw [show Ω = (domain (φ x₁) ∩ {z | 0 < z 3}) ∩ param (φ x₁) ⁻¹' O x₁ by
      simp only [Ω, inter_right_comm]]
    exact ((contMDiffOn_param (hφ x₁).1).continuousOn.mono inter_subset_left).isOpen_inter_preimage
      (isOpen_domain_inter_pos _) (hO x₁)
  have hz₀Ω : z₀ ∈ Ω := ⟨hVN ⟨hs.1, hz₀dom⟩, hz₀3⟩
  obtain ⟨b, hbΩ, hbc, hb, -, hb₀⟩ := exists_contDiff_tsupport_subset (n := ⊤) (hΩ.mem_nhds hz₀Ω)
  have hL : IsCompact (param (φ x₁) '' tsupport b) :=
    hbc.image_of_continuousOn
      ((contMDiffOn_param (hφ x₁).1).continuousOn.mono fun z hz => (hbΩ hz).1.1)
  set L := param (φ x₁) '' tsupport b with hLdef
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO
    fun x _ => mem_iUnion.2 ⟨x, hxO x⟩
  let e := t.equivFin.symm
  refine ⟨t.card, Fin.cons (φ x₁) fun k => φ (e k), Fin.cons (i x₁) fun k => i (e k),
    Fin.cons (O x₁) fun k => O (e k) \ L, fun c => ?_, fun c => ?_, fun c => ?_, fun c => ?_,
    fun c => ?_, fun x => ?_, b, hb, hbc, ?_, fun c hc z hz => ?_, z₀, hb₀⟩
  · cases c using Fin.cases with
    | zero => exact hφ x₁
    | succ k => exact hφ _
  · cases c using Fin.cases with
    | zero => exact hi x₁
    | succ k => exact hi _
  · cases c using Fin.cases with
    | zero => exact hO x₁
    | succ k => exact (hO _).sdiff hL.isClosed
  · cases c using Fin.cases with
    | zero => exact hOc x₁
    | succ k => exact (hOc _).of_isClosed_subset isClosed_closure (closure_mono sdiff_subset)
  · cases c using Fin.cases with
    | zero => exact hOφ x₁
    | succ k => exact (closure_mono sdiff_subset).trans (hOφ _)
  · by_cases hx : x ∈ L
    · obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨0, (hbΩ hz).1.2⟩
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
      exact ⟨(t.equivFin ⟨y, hy⟩).succ, by simpa [e] using And.intro hxy hx⟩
  · exact hbΩ
  · obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hc
    exact fun h => h.2 ⟨z, hz, rfl⟩

/-- Integration by parts against a test function supported in an open set, for a function
differentiable there. -/
theorem integral_fderiv_smul_eq_neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {O : Set Coord} (hO : IsOpen O) {χ : Coord → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (hs : tsupport χ ⊆ O) {g : Coord → V} (hg : ContDiffOn ℝ 1 g O)
    (v : Coord) :
    ∫ z in O, fderiv ℝ χ z v • g z = -∫ z in O, χ z • fderiv ℝ g z v := by
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
  have hglue : ∀ {f : Coord → V}, (∀ z ∈ O, ContinuousAt f z) → (∀ z ∉ tsupport χ, f z = 0) →
      Continuous f := fun {f} h h0 => continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ
    · exact h z (hs hz)
    · refine (continuousAt_const (y := (0 : V))).congr ?_
      filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hz] with y hy using (h0 y hy).symm
  have hgat : ∀ z ∈ O, ContDiffAt ℝ 1 g z := fun z hz => hg.contDiffAt (hO.mem_nhds hz)
  let h : Coord → V := fun z => χ z • g z
  have hh : ContDiff ℝ 1 h := contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ tsupport χ
    · exact hχ1.contDiffAt.smul (hgat z (hs hz))
    · refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
      simp [h, hy]
  have hhc : HasCompactSupport h := hc.smul_right
  have hzero : ∀ z ∉ tsupport χ, χ z = 0 ∧ fderiv ℝ χ z v = 0 := fun z hz =>
    ⟨image_eq_zero_of_notMem_tsupport hz, by
      rw [fderiv_of_notMem_tsupport ℝ hz]; rfl⟩
  have hi1 : Integrable fun z => fderiv ℝ χ z v • g z := by
    refine (hglue (fun z hz => ?_) fun z hz => by simp [(hzero z hz).2]
      ).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v).smul_right
    exact (hχ1.continuous_fderiv one_ne_zero |>.clm_apply continuous_const).continuousAt.smul
      (hgat z hz).continuousAt
  have hi2 : Integrable fun z => χ z • fderiv ℝ g z v := by
    refine (hglue (fun z hz => ?_) fun z hz => by simp [(hzero z hz).1]
      ).integrable_of_hasCompactSupport hc.smul_right
    exact hχ1.continuous.continuousAt.smul
      (((hg.continuousOn_fderiv_of_isOpen hO le_rfl).continuousAt (hO.mem_nhds hz)).clm_apply
        continuousAt_const)
  have hd : (fun z => fderiv ℝ h z v) = fun z => fderiv ℝ χ z v • g z + χ z • fderiv ℝ g z v := by
    funext z
    by_cases hz : z ∈ O
    · simp [h, fderiv_fun_smul (hχ1.differentiable one_ne_zero z)
        ((hgat z hz).differentiableAt one_ne_zero), add_comm]
    · have hz' : z ∉ tsupport χ := fun hh => hz (hs hh)
      have : fderiv ℝ h z = 0 := fderiv_of_notMem_tsupport ℝ fun hh' =>
        hz' (tsupport_smul_subset_left χ g hh')
      simp [this, (hzero z hz').1, (hzero z hz').2]
  have hid : Integrable fun z => fderiv ℝ h z v := hd ▸ hi1.add hi2
  have hIBP := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume) (v := v)
    (f := fun _ : Coord => (1 : ℝ)) (g := h) (by simp) (by simpa using hid)
    (by simpa using hh.continuous.integrable_of_hasCompactSupport hhc) (by fun_prop)
    (fun x _ => (hh.differentiable one_ne_zero) x)
  simp only [one_smul, fderiv_const_apply, zero_apply, zero_smul, integral_zero, neg_zero] at hIBP
  rw [hd, integral_add hi1 hi2] at hIBP
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [(hzero z fun hh => hz (hs hh)).2],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
      simp [(hzero z fun hh => hz (hs hh)).1]]
  exact eq_neg_of_add_eq_zero_left hIBP

/-- A function with compact support that is not zero pairs non-trivially with the normal
derivative of some test function supported in its support. -/
theorem exists_integral_fderiv_mul_ne_zero {O : Set Coord} {b : Coord → ℝ}
    (hb : ContDiff ℝ ∞ b) (hbc : HasCompactSupport b) (hbO : tsupport b ⊆ O) {z₀ : Coord}
    (hb₀ : b z₀ ≠ 0) :
    ∃ χ : Coord → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ O ∧
      ∫ z in O, χ z * fderiv ℝ b z (Pi.single 3 1) ≠ 0 := by
  set e : Coord := Pi.single 3 1
  let χ : Coord → ℝ := fun z => fderiv ℝ b z e
  have hχ : ContDiff ℝ ∞ χ := (hb.fderiv_right (by simp)).clm_apply contDiff_const
  have hs : tsupport χ ⊆ tsupport b := tsupport_fderiv_apply_subset ℝ e
  refine ⟨χ, hχ, hbc.fderiv_apply ℝ e, hs.trans hbO, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
    show χ z * χ z = 0
    rw [image_eq_zero_of_notMem_tsupport (f := χ) fun hh => hz (hbO (hs hh)), zero_mul]]
  obtain ⟨z₁, hz₁⟩ : ∃ z, χ z ≠ 0 := by
    by_contra! hall
    have hcst : ∀ t : ℝ, b (z₀ + t • e) = b z₀ := fun t => by
      have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => b (z₀ + r • e)) 0 s := fun s => by
        have h := (hb.differentiable (by simp) (z₀ + s • e)).hasFDerivAt.comp_hasDerivAt s
          (((hasDerivAt_id s).smul_const e).const_add z₀)
        rw [show (fderiv ℝ b (z₀ + s • e)) ((1 : ℝ) • e) = 0 by
          rw [one_smul]; exact hall _] at h
        exact h
      simpa using is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
        (fun s => (hd s).deriv) t 0
    obtain ⟨C, hC⟩ := hbc.isCompact.isBounded.exists_norm_le
    obtain ⟨t, ht⟩ : ∃ t : ℝ, C < |z₀ 3 + t| := ⟨|C| + 1 - z₀ 3, by
      rw [show z₀ 3 + (|C| + 1 - z₀ 3) = |C| + 1 by ring, abs_of_nonneg (by positivity)]
      linarith [le_abs_self C]⟩
    have hm : z₀ + t • e ∈ tsupport b := subset_tsupport b (by
      rw [Function.mem_support, hcst]; exact hb₀)
    have := (norm_le_pi_norm (z₀ + t • e) 3).trans (hC _ hm)
    simp [e] at this
    linarith
  refine (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z₁)
    (hχ.continuous.mul hχ.continuous) (hbc.fderiv_apply ℝ e).mul_right
    (fun z => mul_self_nonneg _) (mul_ne_zero hz₁ hz₁)).ne'

end KapustinWitten

end
