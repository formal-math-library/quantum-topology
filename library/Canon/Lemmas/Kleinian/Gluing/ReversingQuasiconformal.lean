/-
Reversing quasiconformal maps between parts of the sphere.
-/
import Canon.Lemmas.Kleinian.Deformation.Reversing
import Canon.Lemmas.Kleinian.Gluing.Data
import Canon.Lemmas.Kleinian.Teichmueller.Transport
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps
import Canon.Lemmas.MeasurableRiemannMapping.ChainRule
import Canon.Lemmas.MeasurableRiemannMapping.LocalFactor
import Canon.Lemmas.Hyperbolic.CommutingPair
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Reversing quasiconformal maps

A continuous injective map of an open set of the sphere is reversing quasiconformal exactly when,
followed by complex conjugation and preceded by the inverse of a normalised quasiconformal map
`F`, it is a conformal map of the sphere.  Since both conformal maps and these factorisations may
be moved by Möbius transformations and by conjugation, so may reversing quasiconformal maps.

## Main definitions

* `Kleinian.Gluing.IsConformalOn`: a conformal map of a part of the sphere.

## Main results

* `Kleinian.Gluing.IsReversingQuasiconformalOn.exists_factor`: the factorisation.
* `Kleinian.Gluing.isReversingQuasiconformalOn_of_factor`: its converse.
* `Kleinian.Gluing.IsReversingQuasiconformalOn.conj_isometries`: moving by isometries.
-/

open Complex Filter Function Hyperbolic MeasureTheory Metric Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate Manifold
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
open Kleinian.Uniformisation (conjSphere conjSphere_conjSphere)

noncomputable section

namespace Kleinian.Gluing

/-- A continuous injective map of a part of the sphere which is holomorphic where it and its
argument are finite. -/
structure IsConformalOn (h : OnePoint ℂ → OnePoint ℂ) (V : Set (OnePoint ℂ)) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn h V
  /-- It is injective. -/
  injOn : InjOn h V
  /-- It is holomorphic where it and its argument are finite. -/
  differentiableAt : ∀ z : ℂ, (z : OnePoint ℂ) ∈ V → h z ≠ ∞ →
    DifferentiableAt ℂ (fun w : ℂ => (h w).getD 0) z

theorem coe_getD {x : OnePoint ℂ} (hx : x ≠ ∞) : ((x.getD 0 : ℂ) : OnePoint ℂ) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => rfl

/-- The finite part of a continuous map is continuous where the value is finite. -/
theorem continuousAt_getD {α : Type*} [TopologicalSpace α] {h : α → OnePoint ℂ} {a : α}
    (hh : ContinuousAt h a) (ha : h a ≠ ∞) : ContinuousAt (fun b => (h b).getD 0) a := by
  refine ContinuousAt.comp (g := fun x : OnePoint ℂ => x.getD 0) ?_ hh
  obtain ⟨z, hz⟩ : ∃ z : ℂ, (z : OnePoint ℂ) = h a := ⟨_, coe_getD ha⟩
  rw [← hz, ContinuousAt, OnePoint.nhds_coe_eq, tendsto_map'_iff]
  exact tendsto_id

theorem getD_eq {x : OnePoint ℂ} {z : ℂ} (h : x = z) : x.getD 0 = z := by rw [h]; rfl

/-- The reflection of the sphere is conjugation. -/
theorem conjSphere_eq_map (x : OnePoint ℂ) : conjSphere x = x.map conj := by
  induction x using OnePoint.rec <;> rfl

variable {h : OnePoint ℂ → OnePoint ℂ} {V : Set (OnePoint ℂ)}

/-- An isolated point of possible non-differentiability is removable. -/
theorem differentiableAt_getD {u : OnePoint ℂ → OnePoint ℂ} {z : ℂ}
    (hc : ContinuousAt u z) (hz : u z ≠ ∞)
    (hd : ∀ᶠ w in 𝓝[≠] z, DifferentiableAt ℂ (fun v : ℂ => (u v).getD 0) w) :
    DifferentiableAt ℂ (fun v : ℂ => (u v).getD 0) z :=
  (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hd
    (continuousAt_getD (hc.comp OnePoint.continuous_coe.continuousAt) hz)).differentiableAt

/-- A Möbius transformation after a conformal map. -/
theorem IsConformalOn.moebius_comp (H : IsConformalOn h V) (hV : IsOpen V) (A : SL(2, ℂ)) :
    IsConformalOn (fun x => moebiusAtInfinity A (h x)) V := by
  have hA : Continuous (moebiusAtInfinity A) := (moebiusHomeomorph A).continuous
  have hcont : ContinuousOn (fun x => moebiusAtInfinity A (h x)) V :=
    hA.comp_continuousOn H.continuousOn
  have hreg : ∀ z : ℂ, (z : OnePoint ℂ) ∈ V → h z ≠ ∞ → moebiusAtInfinity A (h z) ≠ ∞ →
      DifferentiableAt ℂ (fun w : ℂ => (moebiusAtInfinity A (h w)).getD 0) z := fun z hz h1 h2 => by
    set u := (h z).getD 0
    have hden : A 1 0 * u + A 1 1 ≠ 0 := denom_ne_zero_of_ne_infty (by rwa [coe_getD h1])
    have hc := continuousAt_getD (a := z)
      ((H.continuousOn.continuousAt (hV.mem_nhds hz)).comp OnePoint.continuous_coe.continuousAt) h1
    refine ((hasDerivAt_moebiusMap hden).differentiableAt.comp z
      (H.differentiableAt z hz h1)).congr_of_eventuallyEq ?_
    filter_upwards [((H.continuousOn.continuousAt (hV.mem_nhds hz)).comp
        OnePoint.continuous_coe.continuousAt).eventually_ne h1,
      (((continuousAt_const.mul hc).add continuousAt_const).eventually_ne hden)] with w hw hw'
    exact getD_eq ((congrArg (moebiusAtInfinity A) (coe_getD hw).symm).trans
      (moebiusAtInfinity_coe_of_ne hw'))
  refine ⟨hcont, (moebiusHomeomorph A).injective.comp_injOn H.injOn, fun z hz hne => ?_⟩
  by_cases h1 : h z = ∞
  · refine differentiableAt_getD (u := fun x => moebiusAtInfinity A (h x))
      (hcont.continuousAt (hV.mem_nhds hz)) hne ?_
    filter_upwards [nhdsWithin_le_nhds ((hV.preimage OnePoint.continuous_coe).mem_nhds hz),
      nhdsWithin_le_nhds (((hcont.continuousAt (hV.mem_nhds hz)).comp
        OnePoint.continuous_coe.continuousAt).eventually_ne hne), self_mem_nhdsWithin]
      with w hw hw' hwz
    exact hreg w hw (fun e => hwz (OnePoint.coe_injective (H.injOn hw hz (e.trans h1.symm)))) hw'
  · exact hreg z hz h1 hne

/-- A conformal map after a Möbius transformation. -/
theorem IsConformalOn.comp_moebius (H : IsConformalOn h V) (hV : IsOpen V) (B : SL(2, ℂ)) :
    IsConformalOn (fun x => h (moebiusAtInfinity B x)) (moebiusAtInfinity B ⁻¹' V) := by
  have hB : Continuous (moebiusAtInfinity B) := (moebiusHomeomorph B).continuous
  have hpre : IsOpen (moebiusAtInfinity B ⁻¹' V) := hV.preimage hB
  have hcont : ContinuousOn (fun x => h (moebiusAtInfinity B x)) (moebiusAtInfinity B ⁻¹' V) :=
    H.continuousOn.comp hB.continuousOn fun _ hx => hx
  have hreg : ∀ z : ℂ, moebiusAtInfinity B z ∈ V → moebiusAtInfinity B z ≠ ∞ →
      h (moebiusAtInfinity B z) ≠ ∞ →
      DifferentiableAt ℂ (fun w : ℂ => (h (moebiusAtInfinity B w)).getD 0) z := fun z hz h1 h2 => by
    have hden : B 1 0 * z + B 1 1 ≠ 0 := denom_ne_zero_of_ne_infty h1
    have e := moebiusAtInfinity_coe_of_ne hden
    rw [e] at hz h2
    refine ((H.differentiableAt _ hz h2).comp z
      (hasDerivAt_moebiusMap hden).differentiableAt).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_const.mul continuous_id).add
      continuous_const).continuousAt.eventually_ne hden] with w hw
    exact congrArg (fun x : OnePoint ℂ => (h x).getD 0)
      (moebiusAtInfinity_coe_of_ne (show B 1 0 * w + B 1 1 ≠ 0 from hw))
  refine ⟨hcont, fun x hx y hy e => (moebiusHomeomorph B).injective (H.injOn hx hy e),
    fun z hz hne => ?_⟩
  by_cases h1 : moebiusAtInfinity B z = ∞
  · refine differentiableAt_getD (u := fun x => h (moebiusAtInfinity B x))
      (hcont.continuousAt (hpre.mem_nhds hz)) hne ?_
    filter_upwards [nhdsWithin_le_nhds ((hpre.preimage OnePoint.continuous_coe).mem_nhds hz),
      nhdsWithin_le_nhds (((hcont.continuousAt (hpre.mem_nhds hz)).comp
        OnePoint.continuous_coe.continuousAt).eventually_ne hne), self_mem_nhdsWithin]
      with w hw hw' hwz
    exact hreg w hw (fun e => hwz (OnePoint.coe_injective
      ((moebiusHomeomorph B).injective (e.trans h1.symm)))) hw'
  · exact hreg z hz h1 hne

/-- A conformal map conjugated by complex conjugation. -/
theorem IsConformalOn.conj_conj (H : IsConformalOn h V) :
    IsConformalOn (fun x => conjSphere (h (conjSphere x))) (conjSphere ⁻¹' V) := by
  refine ⟨conjSphere.continuous.comp_continuousOn (H.continuousOn.comp
    conjSphere.continuous.continuousOn fun _ hx => hx),
    fun x hx y hy e => conjSphere.injective (H.injOn hx hy (conjSphere.injective e)),
    fun z hz hne => ?_⟩
  simp only [mem_preimage, conjSphere_eq_map, OnePoint.map_some] at hz hne
  have h1 : h ((conj z : ℂ) : OnePoint ℂ) ≠ ∞ := fun e => hne (by rw [e]; rfl)
  have hd := DifferentiableAt.conj_conj (H.differentiableAt _ hz h1)
  rw [Complex.conj_conj] at hd
  refine hd.congr_of_eventuallyEq (Eventually.of_forall fun w => ?_)
  simp only [Function.comp_apply, conjSphere_eq_map, OnePoint.map_some]
  induction h ((conj w : ℂ) : OnePoint ℂ) using OnePoint.rec with
  | infty => exact (map_zero (starRingEnd ℂ)).symm
  | coe u => rfl

variable {f : OnePoint ℂ → OnePoint ℂ} {U : Set (OnePoint ℂ)}

/-- The set of finite points of `U` with finite values is open. -/
theorem isOpen_finitePart (hU : IsOpen U) (hc : ContinuousOn f U) :
    IsOpen {z : ℂ | (z : OnePoint ℂ) ∈ U ∧ f z ≠ ∞} :=
  (hc.comp OnePoint.continuous_coe.continuousOn fun _ hz => hz).isOpen_inter_preimage
    (hU.preimage OnePoint.continuous_coe) isOpen_compl_singleton

/-- **Factorisation.**  A reversing quasiconformal map is a conformal map after a normalised
quasiconformal map, followed by conjugation. -/
theorem IsReversingQuasiconformalOn.exists_factor (hf : IsReversingQuasiconformalOn f U)
    (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) :
    ∃ (k : ℝ) (F : ℂ ≃ₜ ℂ), 0 ≤ k ∧ k < 1 ∧ IsNormalisedQC k F ∧
      IsConformalOn (fun y => conjSphere (f (F.onePointCongr.symm y)))
        (F.onePointCongr '' U) := by
  obtain ⟨k, ⟨h₀, h₁⟩, p, q, hmem, hl, hr, hb⟩ := hf
  set W := {z : ℂ | (z : OnePoint ℂ) ∈ U ∧ f z ≠ ∞}
  have hW : IsOpen W := isOpen_finitePart hU hc
  have hg : ContinuousOn (fun z : ℂ => conj ((f z).getD 0)) W := fun z hz =>
    (Complex.continuous_conj.continuousAt.comp (continuousAt_getD
      ((hc.continuousAt (hU.mem_nhds hz.1)).comp OnePoint.continuous_coe.continuousAt)
      hz.2)).continuousWithinAt
  obtain ⟨F, hF, hd⟩ := exists_differentiableOn_factor h₀ h₁ hW hg hmem hl hr hb
  have hsub : ∀ {y}, y ∈ F.onePointCongr '' U → F.onePointCongr.symm y ∈ U := by
    rintro _ ⟨x, hx, rfl⟩
    rwa [Homeomorph.symm_apply_apply]
  refine ⟨k, F, h₀, h₁, hF, conjSphere.continuous.comp_continuousOn
    (hc.comp F.onePointCongr.symm.continuous.continuousOn fun _ hy => hsub hy),
    fun x hx y hy e => F.onePointCongr.symm.injective
      (hi (hsub hx) (hsub hy) (conjSphere.injective e)), fun w hw hne => ?_⟩
  have hsymm : ∀ v : ℂ, F.onePointCongr.symm (v : OnePoint ℂ) = ((F.symm v : ℂ) : OnePoint ℂ) :=
    fun v => rfl
  rw [hsymm] at hne
  have hwW : F.symm w ∈ W := ⟨hsymm w ▸ hsub hw, fun e => hne (by rw [e]; rfl)⟩
  have hmemFW : w ∈ F '' W := ⟨_, hwW, F.apply_symm_apply w⟩
  refine (hd.differentiableAt ((F.isOpenMap _ hW).mem_nhds hmemFW)).congr_of_eventuallyEq
    (Eventually.of_forall fun v => ?_)
  simp only [hsymm, conjSphere_eq_map]
  induction f ((F.symm v : ℂ) : OnePoint ℂ) using OnePoint.rec with
  | infty => exact (map_zero (starRingEnd ℂ)).symm
  | coe u => rfl

/-- Only the values on the set matter. -/
theorem IsReversingQuasiconformalOn.congr {g : OnePoint ℂ → OnePoint ℂ}
    (hf : IsReversingQuasiconformalOn f U) (hfg : EqOn f g U) :
    IsReversingQuasiconformalOn g U := by
  obtain ⟨k, hk, p, q, hmem, hl, hr, hb⟩ := hf
  have hW : {z : ℂ | (z : OnePoint ℂ) ∈ U ∧ f z ≠ ∞} = {z : ℂ | (z : OnePoint ℂ) ∈ U ∧ g z ≠ ∞} :=
    Set.ext fun z => and_congr_right fun hz => by rw [hfg hz]
  rw [hW] at hmem hl hr hb
  refine ⟨k, hk, p, q, hmem, fun φ hφ hc hs => ?_, fun φ hφ hc hs => ?_, hb⟩
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (hl φ hφ hc hs)
    by_cases hz : z ∈ tsupport φ
    · simp only [hfg (hs hz).1]
    · simp [(wirtinger_of_notMem_tsupport hz).1]
  · refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (hr φ hφ hc hs)
    by_cases hz : z ∈ tsupport φ
    · simp only [hfg (hs hz).1]
    · simp [(wirtinger_of_notMem_tsupport hz).2]

/-- **The converse.** -/
theorem isReversingQuasiconformalOn_of_factor {k : ℝ} {F : ℂ ≃ₜ ℂ} (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hF : IsNormalisedQC k F) (hU : IsOpen U)
    (H : IsConformalOn (fun y => conjSphere (f (F.onePointCongr.symm y)))
      (F.onePointCongr '' U)) :
    IsReversingQuasiconformalOn f U := by
  obtain ⟨μ, pF, hμm, hμb, hpF⟩ := hF.exists_coefficient
  obtain ⟨a, ha⟩ := hF.exists_isSmoothApproximation h₀ h₁ hpF
  set u : ℂ → ℂ := fun w => (conjSphere (f (F.onePointCongr.symm w))).getD 0
  set W := {z : ℂ | (z : OnePoint ℂ) ∈ U ∧ f z ≠ ∞}
  have hc : ContinuousOn f U := by
    have := conjSphere.continuous.comp_continuousOn
      (H.continuousOn.comp F.onePointCongr.continuous.continuousOn (mapsTo_image _ U))
    exact this.congr fun x _ => by
      simp only [Function.comp_apply]
      rw [Homeomorph.symm_apply_apply, conjSphere_conjSphere]
  have hW : IsOpen W := isOpen_finitePart hU hc
  have hu : ∀ z ∈ W, DifferentiableAt ℂ u (F z) := fun z hz => by
    refine H.differentiableAt _ ⟨_, hz.1, rfl⟩ fun e => hz.2 ?_
    have hs : F.onePointCongr.symm ((F z : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) :=
      congrArg (fun v : ℂ => (v : OnePoint ℂ)) (F.symm_apply_apply z)
    rw [hs] at e
    have := congrArg conjSphere e
    rwa [conjSphere_conjSphere] at this
  have hug : ∀ z, u (F z) = conj ((f z).getD 0) := fun z => by
    have hs : F.onePointCongr.symm ((F z : ℂ) : OnePoint ℂ) = (z : OnePoint ℂ) :=
      congrArg (fun v : ℂ => (v : OnePoint ℂ)) (F.symm_apply_apply z)
    simp only [u, hs, conjSphere_eq_map]
    induction f (z : OnePoint ℂ) using OnePoint.rec with
    | infty => exact (map_zero (starRingEnd ℂ)).symm
    | coe w => rfl
  have huW : DifferentiableOn ℂ u (F '' W) := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hu z hz).differentiableWithinAt
  have hu1 : ContDiffOn ℝ 1 u (F '' W) :=
    (huW.contDiffOn (F.isOpenMap _ hW)).restrict_scalars ℝ
  have hdc : ContinuousOn (fun z => deriv u (F z)) W :=
    (huW.analyticOnNhd (F.isOpenMap _ hW)).deriv.continuousOn.comp F.continuous.continuousOn
      (mapsTo_image F W)
  -- on a compact part of the set a smooth outer function does the same
  have key : ∀ K ⊆ W, IsCompact K → ∃ Ψ : ℂ → ℂ, ∃ M : ℝ, ContDiff ℝ 1 Ψ ∧
      (∀ w, ‖wirtinger Ψ w‖ ≤ M ∧ ‖wirtingerBar Ψ w‖ ≤ M) ∧
      ∀ z ∈ K, Ψ (F z) = u (F z) ∧ wirtinger Ψ (F z) = deriv u (F z) ∧
        wirtingerBar Ψ (F z) = 0 := by
    intro K hK hKc
    obtain ⟨C, hC, hKC, hCW⟩ := exists_compact_between (hKc.image F.continuous)
      (F.isOpenMap _ hW) (image_mono hK)
    obtain ⟨b, hb1, hb0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ℂ)
      (hKc.image F.continuous).isClosed hKC
    set Ψ : ℂ → ℂ := fun w => b w • u w
    have hts : tsupport b ⊆ C :=
      closure_minimal (fun w hw => by_contra fun h => hw (hb0 w h)) hC.isClosed
    have hΨ : ContDiff ℝ 1 Ψ := contDiff_iff_contDiffAt.2 fun w => by
      by_cases hw : w ∈ F '' W
      · exact ((contMDiff_iff_contDiff.1 b.contMDiff).contDiffAt.of_le (by simp)).smul
          (hu1.contDiffAt ((F.isOpenMap _ hW).mem_nhds hw))
      · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
        filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h => hw (hCW (hts h))] with x hx
        simp [Ψ, hx]
    have hΨc : HasCompactSupport Ψ :=
      HasCompactSupport.intro hC fun w hw => by simp [Ψ, hb0 w hw]
    obtain ⟨c1, c2⟩ := continuous_wirtinger_of_contDiff hΨ
    obtain ⟨M, hM⟩ := c1.bounded_above_of_compact_support (hΨc.mono' fun w hw =>
      by_contra fun h => hw (wirtinger_of_notMem_tsupport h).1)
    obtain ⟨N, hN⟩ := c2.bounded_above_of_compact_support (hΨc.mono' fun w hw =>
      by_contra fun h => hw (wirtinger_of_notMem_tsupport h).2)
    refine ⟨Ψ, max M N, hΨ, fun w => ⟨(hM w).trans (le_max_left _ _),
      (hN w).trans (le_max_right _ _)⟩, fun z hz => ?_⟩
    have he : Ψ =ᶠ[𝓝 (F z)] u := by
      filter_upwards [eventually_nhdsSet_iff_forall.1 hb1 _ (mem_image_of_mem F hz)] with w hw
      simp [Ψ, hw]
    obtain ⟨e1, e2⟩ := wirtinger_congr he
    obtain ⟨d1, d2⟩ := wirtinger_of_differentiableAt (hu z (hK hz))
    exact ⟨he.eq_of_nhds, e1.trans d1, e2.trans d2⟩
  refine ⟨k, ⟨h₀, h₁⟩, fun z => deriv u (F z) * pF z, fun z => deriv u (F z) * (μ z * pF z),
    fun K hK hKc => ?_, fun φ hφ hφc hs => ?_, fun φ hφ hφc hs => ?_,
    ae_restrict_of_ae (hμb.mono fun z hz => ?_)⟩
  · obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hdc.mono hK)
    have : ∀ r : ℂ → ℂ, MemLp r 2 (volume.restrict K) →
        MemLp (fun z => deriv u (F z) * r z) 2 (volume.restrict K) := fun r hr =>
      hr.of_le_mul (c := C)
        (((hdc.mono hK).aestronglyMeasurable hKc.measurableSet).mul hr.1)
        ((ae_restrict_mem hKc.measurableSet).mono fun z hz => by
          rw [norm_mul]; gcongr; exact hC z hz)
    exact ⟨this _ (hpF.memLp_left K hKc), this _ (hpF.memLp_right K hKc)⟩
  · obtain ⟨Ψ, M, hΨ, hM, hΨu⟩ := key _ hs hφc
    calc ∫ z : ℂ, conj ((f z).getD 0) * wirtinger φ z = ∫ z, Ψ (F z) * wirtinger φ z :=
          integral_congr_ae (ae_of_all _ fun z => by
            by_cases hz : z ∈ tsupport φ
            · simp only [(hΨu z hz).1, hug]
            · simp [(wirtinger_of_notMem_tsupport hz).1])
      _ = _ := ((ha.hasWeakWirtinger_comp hΨ hM).integral_left φ hφ hφc).trans <| congrArg Neg.neg
          (integral_congr_ae (ae_of_all _ fun z => by
            by_cases hz : z ∈ tsupport φ
            · simp [(hΨu z hz).2.1, (hΨu z hz).2.2]
            · simp [image_eq_zero_of_notMem_tsupport hz]))
  · obtain ⟨Ψ, M, hΨ, hM, hΨu⟩ := key _ hs hφc
    calc ∫ z : ℂ, conj ((f z).getD 0) * wirtingerBar φ z = ∫ z, Ψ (F z) * wirtingerBar φ z :=
          integral_congr_ae (ae_of_all _ fun z => by
            by_cases hz : z ∈ tsupport φ
            · simp only [(hΨu z hz).1, hug]
            · simp [(wirtinger_of_notMem_tsupport hz).2])
      _ = _ := ((ha.hasWeakWirtinger_comp hΨ hM).integral_right φ hφ hφc).trans <| congrArg Neg.neg
          (integral_congr_ae (ae_of_all _ fun z => by
            by_cases hz : z ∈ tsupport φ
            · simp [(hΨu z hz).2.1, (hΨu z hz).2.2]
            · simp [image_eq_zero_of_notMem_tsupport hz]))
  · rw [norm_mul, norm_mul, norm_mul, mul_left_comm k]
    gcongr

/-- Conjugation of Möbius transformations by complex conjugation. -/
theorem conjSphere_moebiusAtInfinity_map (A : SL(2, ℂ)) (x : OnePoint ℂ) :
    conjSphere (moebiusAtInfinity A x) =
      moebiusAtInfinity (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A) (conjSphere x) := by
  rw [← sphereMap_moebius (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A),
    ← reflection_mul_moebius_mul_reflection]
  simp only [sphereMap_mul, sphereMap_moebius, sphereMap_reflection, ← conjSphere_eq_map,
    conjSphere_conjSphere]

/-- The reflection is its own inverse at infinity. -/
theorem sphereMap_inv_reflection (x : OnePoint ℂ) : sphereMap reflection⁻¹ x = conjSphere x := by
  conv_lhs => rw [← conjSphere_conjSphere x, conjSphere_eq_map (conjSphere x),
    ← sphereMap_reflection, sphereMap_inv_apply]

/-- Möbius transformations on both sides. -/
theorem IsReversingQuasiconformalOn.moebius_moebius (hf : IsReversingQuasiconformalOn f U)
    (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) (A B : SL(2, ℂ)) :
    IsReversingQuasiconformalOn (fun x => moebiusAtInfinity A (f (moebiusAtInfinity B⁻¹ x)))
      (moebiusAtInfinity B '' U) := by
  obtain ⟨k, F, h₀, h₁, hF, H⟩ := hf.exists_factor hU hc hi
  obtain ⟨F', M, hF', hM⟩ := exists_isNormalisedQC_moebius h₀ h₁ hF B
  have hV : IsOpen (F.onePointCongr '' U) := F.onePointCongr.isOpenMap _ hU
  have himg : F'.onePointCongr '' (moebiusAtInfinity B '' U) =
      moebiusAtInfinity M⁻¹ ⁻¹' (F.onePointCongr '' U) := by
    ext y
    simp only [image_image, hM, mem_image, mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, by rw [moebiusAtInfinity_inv_apply]⟩
    · rintro ⟨x, hx, e⟩
      refine ⟨x, hx, ?_⟩
      rw [e, ← moebiusAtInfinity_mul, mul_inv_cancel, moebiusAtInfinity_one]
  refine isReversingQuasiconformalOn_of_factor h₀ h₁ hF'
    ((moebiusHomeomorph B).isOpenMap _ hU) ?_
  rw [himg]
  convert (H.comp_moebius hV M⁻¹).moebius_comp (hV.preimage (moebiusHomeomorph M⁻¹).continuous)
    (Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A) using 1
  funext y
  have e : moebiusAtInfinity B⁻¹ (F'.onePointCongr.symm y) =
      F.onePointCongr.symm (moebiusAtInfinity M⁻¹ y) := by
    apply F.onePointCongr.injective
    rw [Homeomorph.apply_symm_apply]
    have := hM (moebiusAtInfinity B⁻¹ (F'.onePointCongr.symm y))
    rw [← moebiusAtInfinity_mul B, mul_inv_cancel, moebiusAtInfinity_one,
      Homeomorph.apply_symm_apply] at this
    conv_rhs => rw [this, moebiusAtInfinity_inv_apply]
  rw [← conjSphere_moebiusAtInfinity_map, ← e]

/-- Conjugation on both sides. -/
theorem IsReversingQuasiconformalOn.conj_conj (hf : IsReversingQuasiconformalOn f U)
    (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U) :
    IsReversingQuasiconformalOn (fun x => conjSphere (f (conjSphere x))) (conjSphere '' U) := by
  obtain ⟨k, F, h₀, h₁, hF, H⟩ := hf.exists_factor hU hc hi
  set F' := conjLIE.toHomeomorph.trans (F.trans conjLIE.toHomeomorph)
  have hF'c : ∀ x, F'.onePointCongr x = conjSphere (F.onePointCongr (conjSphere x)) := fun x => by
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => rfl
  refine isReversingQuasiconformalOn_of_factor h₀ h₁ (isNormalisedQC_conj_conj hF)
    (conjSphere.isOpenMap _ hU) ?_
  have himg : F'.onePointCongr '' (conjSphere '' U) = conjSphere ⁻¹' (F.onePointCongr '' U) := by
    ext y
    simp only [image_image, hF'c, conjSphere_conjSphere, mem_image, mem_preimage]
    exact exists_congr fun x => and_congr_right fun _ =>
      ⟨fun e => by rw [← e, conjSphere_conjSphere], fun e => by rw [e, conjSphere_conjSphere]⟩
  rw [himg]
  convert H.conj_conj using 1
  funext y
  have e : F'.onePointCongr.symm y =
      conjSphere (F.onePointCongr.symm (conjSphere y)) := by
    apply F'.onePointCongr.injective
    rw [Homeomorph.apply_symm_apply, hF'c, conjSphere_conjSphere, Homeomorph.apply_symm_apply,
      conjSphere_conjSphere]
  show conjSphere (conjSphere (f (conjSphere (F'.onePointCongr.symm y)))) = _
  simp only [e, conjSphere_conjSphere]

/-- **Isometries on both sides.**  A reversing quasiconformal map stays one when its argument and
its value are moved by isometries which preserve or reverse the orientation together. -/
theorem IsReversingQuasiconformalOn.conj_isometries (hf : IsReversingQuasiconformalOn f U)
    (hU : IsOpen U) (hc : ContinuousOn f U) (hi : InjOn f U)
    {g g' : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (hg : g ∈ orientationPreserving ↔ g' ∈ orientationPreserving) :
    IsReversingQuasiconformalOn (fun x => sphereMap g' (f (sphereMap g⁻¹ x)))
      (sphereMap g '' U) := by
  have hrev : ∀ A : SL(2, ℂ), moebius A * reflection ∉ orientationPreserving := fun A h =>
    reflection_notMem_orientationPreserving
      ((Subgroup.mul_mem_cancel_left orientationPreserving ⟨A, rfl⟩).1 h)
  obtain ⟨B, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g <;>
    obtain ⟨A, rfl | rfl⟩ := exists_moebius_eq_or_eq_mul_reflection g'
  · simpa only [← map_inv, sphereMap_moebius] using hf.moebius_moebius hU hc hi A B
  · exact absurd (hg.1 ⟨B, rfl⟩) (hrev A)
  · exact absurd (hg.2 ⟨A, rfl⟩) (hrev B)
  · have h2 := (hf.conj_conj hU hc hi).moebius_moebius (conjSphere.isOpenMap _ hU)
      (conjSphere.continuous.comp_continuousOn (hc.comp conjSphere.continuous.continuousOn
        (by rintro _ ⟨x, hx, rfl⟩; simpa [conjSphere_conjSphere] using hx)))
      (fun x hx y hy e => by
        obtain ⟨a, ha, rfl⟩ := hx
        obtain ⟨b, hb, rfl⟩ := hy
        simp only [conjSphere_conjSphere] at e
        rw [hi ha hb (conjSphere.injective e)]) A B
    convert h2 using 1
    · funext x
      simp only [mul_inv_rev, sphereMap_mul, sphereMap_moebius, sphereMap_reflection,
        ← map_inv, sphereMap_inv_reflection]
      rfl
    · rw [image_image]
      exact image_congr' fun x => by
        simp [sphereMap_mul, sphereMap_moebius, sphereMap_reflection, conjSphere_eq_map]

end Kleinian.Gluing
