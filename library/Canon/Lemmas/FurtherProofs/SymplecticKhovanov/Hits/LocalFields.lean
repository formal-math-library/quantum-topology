/-
Sections along a strip that solve the linearised equation on a part of it.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.HolomorphicVariation
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Residues

/-!
# Local solutions of the linearised equation

Let the structures be multiplication by `i` near the points of a part of a holomorphic strip.  There
a section with given coordinates in a chart solves the linearised equation if the coordinates are
holomorphic functions of the strip.  Holomorphic functions of the manifold are holomorphic along the
strip, and so are their derivatives along such sections.

## Main definitions

* `SeidelSmith.IsComplexOn J R`: the structures are multiplication by `i` on the set `R`.

## Main results

* `SeidelSmith.exists_frameInChart_eq`: sections with given coordinates.
* `SeidelSmith.IsComplexOn.operator_eq_zero`: the solutions of the linearised equation.
* `SeidelSmith.IsComplexOn.differentiableAt_planeForm`,
  `SeidelSmith.IsComplexOn.differentiableAt_variation`: functions along the strip.
-/

open Filter Set Metric HeegaardFloer FloerAnalysis SymplecticKhovanov
open FloerAnalysis.Orientation (chartDeriv_smul_I)
open FloerAnalysis.Scaling (mulI)
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The structures `J` are multiplication by `i` on the open set `R` of pairs of a parameter and a
point. -/
structure IsComplexOn (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (R : Set (ℝ × X)) : Prop where
  isOpen : IsOpen R
  apply_eq : ∀ s x, (s, x) ∈ R → ∀ v : Fin d → ℂ, J s x v = complexStructurePath (d := d) X s x v

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {x y : X} {φ : WhitneyClass Tα Tβ x y}
  {r : StripRep d X}

/-- **Sections with given coordinates** near a compact part of the strip. -/
theorem exists_frameInChart_eq (hr : r.IsOver φ) {x₀ : X} {K O : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hO : IsOpen O) (hKO : K ⊆ O) (hOs : O ⊆ openStrip)
    (hsrc : ∀ q ∈ O, r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source) {v : ℝ × ℝ → Fin d → ℂ}
    (hv : ContDiffOn ℝ ∞ v O) :
    ∃ (ζ : ℝ × ℝ → Fin d → ℂ) (χ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ ζ ∧ HasCompactSupport ζ ∧
      tsupport ζ ⊆ O ∧ (∀ q ∈ O, r.frameInChart x₀ q (ζ q) = χ q • v q) ∧ (∀ q ∉ O, ζ q = 0) ∧
        ∀ q ∈ K, χ =ᶠ[𝓝 q] fun _ => 1 := by
  obtain ⟨L, hL, hKL, hLO⟩ := exists_compact_between hK hO hKO
  obtain ⟨χ, hχ1, hχ0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    𝓘(ℝ, ℝ × ℝ) hK.isClosed hKL
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  let ζ : ℝ × ℝ → Fin d → ℂ := fun q => χ q • Ring.inverse (r.frameInChart x₀ q) (v q)
  have hsupp : tsupport ζ ⊆ L := closure_minimal (fun q hq => by
    by_contra h
    exact hq (by simp [ζ, hχ0 q h])) hL.isClosed
  have hunit : ∀ q ∈ O, IsUnit (r.frameInChart x₀ q) := fun q hq =>
    Orientation.frameInChart_inverse (hr.2.1 q (TR.openStrip_subset_strip (hOs hq))) (hsrc q hq)
  refine ⟨ζ, χ, contDiff_iff_contDiffAt.2 fun q => ?_, hL.of_isClosed_subset (isClosed_tsupport ζ)
    hsupp, hsupp.trans hLO, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · by_cases hq : q ∈ O
    · have hs : HeegaardFloer.strip ∈ 𝓝 q :=
        mem_of_superset (isOpen_openStrip.mem_nhds (hOs hq)) TR.openStrip_subset_strip
      have h1 := (Orientation.contDiffWithinAt_frameInChart hr
        (TR.openStrip_subset_strip (hOs hq)) (hsrc q hq)).1.contDiffAt hs
      obtain ⟨e, he⟩ := hunit q hq
      have h2 : ContDiffAt ℝ ∞ Ring.inverse (r.frameInChart x₀ q) := he ▸ contDiffAt_ringInverse ℝ e
      exact hχ.contDiffAt.smul ((h2.comp q h1).clm_apply (hv.contDiffAt (hO.mem_nhds hq)))
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      exact notMem_tsupport_iff_eventuallyEq.1 fun h => hq (hLO (hsupp h))
  · change r.frameInChart x₀ q (χ q • _) = _
    rw [map_smul]
    exact congrArg (χ q • ·) (DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hunit q hq)) (v q))
  · exact image_eq_zero_of_notMem_tsupport fun h => hq (hLO (hsupp h))
  · exact hχ1.filter_mono (nhds_le_nhdsSet hq)

namespace IsComplexOn

variable {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {R : Set (ℝ × X)} (hR : IsComplexOn J R)
  (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) {u : C(closedBall (0 : ℂ) 1, X)}
  (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)

include hR hJ hu

/-- Holomorphic functions are holomorphic along holomorphic discs. -/
theorem differentiableAt_planeForm {O : Set X} {f : X → ℂ}
    (hf : IsHolomorphicFunction (complexStructurePath (d := d) X) O f) {z : ℂ}
    (hz : z.re ∈ Ioo (0 : ℝ) 1) (hzR : (z.re, stripForm u (Complex.equivRealProdCLM z)) ∈ R)
    (hzO : stripForm u (Complex.equivRealProdCLM z) ∈ O) :
    DifferentiableAt ℂ (planeForm f (stripForm u)) z := by
  set q := Complex.equivRealProdCLM z with hq
  have h1 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) f (stripForm u q) :=
    (hf.contMDiffOn.contMDiffAt (hf.isOpen.mem_nhds hzO)).mdifferentiableAt (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin d → ℂ) (stripForm u) q :=
    ((StripDisc.contMDiffOn_stripForm hu.1).contMDiffAt
      ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)).mdifferentiableAt (by simp)
  have hI := StripDisc.fderiv_comp_equation (A := Complex.I • ContinuousLinearMap.id ℝ ℂ) h2 h1
    (fun v => (congrArg _ (hR.apply_eq _ _ hzR v)).trans
      (hf.holomorphic z.re (Ioo_subset_Icc_self hz) _ hzO v))
    (StripDisc.mfderiv_stripForm_equation hJ.1 hu hz)
  have h3 : HasFDerivAt (planeForm f (stripForm u)) ((fderiv ℝ (f ∘ stripForm u) q).comp
      (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) z :=
    (h1.comp q h2).differentiableAt.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h3.differentiableAt, ?_⟩
  rw [h3.fderiv]
  have h4 : fderiv ℝ (f ∘ stripForm u) q (1, 0) =
      -(Complex.I * fderiv ℝ (f ∘ stripForm u) q (0, 1)) := eq_neg_of_add_eq_zero_left hI
  simp [h4, ← mul_assoc]

variable (hr : r.IsOver φ)
  (hmap : ∀ q ∈ HeegaardFloer.strip, r.map q = diskExtension u (stripPoint q))
  (hlin : r.IsLinearization J) {ζ : ℝ × ℝ → Fin d → ℂ} (hζ : ζ ∈ stripSections d)

include hr hmap hlin hζ

/-- The derivatives of holomorphic functions along a section are holomorphic where the section
solves the linearised equation. -/
theorem differentiableAt_variation {O : Set X} {f : X → ℂ}
    (hf : IsHolomorphicFunction (complexStructurePath (d := d) X) O f) {z : ℂ}
    (hz : z.re ∈ Ioo (0 : ℝ) 1) (hzR : (z.re, r.map (Complex.equivRealProdCLM z)) ∈ R)
    (hzO : r.map (Complex.equivRealProdCLM z) ∈ O)
    (h0 : r.operator J ζ (Complex.equivRealProdCLM z) = 0) :
    DifferentiableAt ℂ (planeForm id (variation f r ζ)) z := by
  obtain ⟨h1, h2⟩ := variation_equation (A := fun _ => mulI ℂ) hJ hu hr hmap hlin
    (hf.isOpen.inter (hR.isOpen.preimage (Continuous.prodMk_right z.re)))
    (hf.contMDiffOn.mono inter_subset_left) (p := Complex.equivRealProdCLM z) ⟨hz, trivial⟩
    ⟨hzO, hzR⟩ (differentiableAt_const _) (fun x hx v => (congrArg _ (hR.apply_eq _ _ hx.2 v)).trans
      (hf.holomorphic z.re (Ioo_subset_Icc_self hz) _ hx.1 v)) hζ
  have h3 : variation f r (r.operator J ζ) (Complex.equivRealProdCLM z) = 0 := by
    rw [variation, h0, map_zero]
    exact map_zero _
  rw [h3, fderiv_const_apply, zero_apply, zero_apply, add_zero] at h2
  set D := fderiv ℝ (variation f r ζ) (Complex.equivRealProdCLM z)
  have h4 : HasFDerivAt (planeForm id (variation f r ζ))
      (D.comp (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)) z :=
    h1.hasFDerivAt.comp z Complex.equivRealProdCLM.hasFDerivAt
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h4.differentiableAt, ?_⟩
  have h5 : D (1, 0) = -(Complex.I * D (0, 1)) := eq_neg_of_add_eq_zero_left h2
  rw [h4.fderiv]
  simp [h5, ← mul_assoc]

/-- **Solutions of the linearised equation** are the sections with holomorphic coordinates. -/
theorem operator_eq_zero [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {x₀ : X} {q : ℝ × ℝ} (hq : q ∈ openStrip)
    (hqR : (q.1, r.map q) ∈ R) (hqs : r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).source)
    {v : ℂ → Fin d → ℂ} (hv : DifferentiableAt ℂ v (Complex.equivRealProdCLM.symm q))
    (hζv : (fun q => r.frameInChart x₀ q (ζ q)) =ᶠ[𝓝 q] fun q =>
      v (Complex.equivRealProdCLM.symm q)) : r.operator J ζ q = 0 := by
  obtain ⟨-, h2⟩ := variation_equation (A := fun _ => mulI (Fin d → ℂ)) hJ hu hr hmap hlin
    ((isOpen_extChartAt_source x₀).inter (hR.isOpen.preimage (Continuous.prodMk_right q.1)))
    (contMDiffOn_extChartAt.mono (extChartAt_source 𝓘(ℝ, Fin d → ℂ) x₀ ▸ inter_subset_left)) hq
    ⟨hqs, hqR⟩ (differentiableAt_const _) (fun x hx v =>
      (congrArg _ (hR.apply_eq _ _ hx.2 v)).trans (chartDeriv_smul_I hx.1 v)) hζ
  have h3 : variation (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀) r ζ =ᶠ[𝓝 q] fun q =>
    v (Complex.equivRealProdCLM.symm q) := hζv
  have h4 : HasFDerivAt (fun q => v (Complex.equivRealProdCLM.symm q)) _ q :=
    (hv.hasFDerivAt.restrictScalars ℝ).comp q Complex.equivRealProdCLM.symm.hasFDerivAt
  have h5 : Complex.equivRealProdCLM.symm (1, 0) = 1 := by
    simp [Complex.equivRealProdCLM_symm_apply]
  have h6 : Complex.equivRealProdCLM.symm (0, 1) = Complex.I • (1 : ℂ) := by
    simp [Complex.equivRealProdCLM_symm_apply]
  rw [h3.fderiv_eq, h4.fderiv, fderiv_const_apply, zero_apply, zero_apply, add_zero] at h2
  have h7 : r.frameInChart x₀ q (r.operator J ζ q) = 0 := h2.symm.trans (by
    simp [h5, h6, smul_smul])
  have h8 := Orientation.frameInChart_inverse (hr.2.1 q (TR.openStrip_subset_strip hq)) hqs
  exact (ContinuousLinearMap.isUnit_iff_bijective.1 h8).1 (h7.trans (map_zero _).symm)

end IsComplexOn

end SeidelSmith
