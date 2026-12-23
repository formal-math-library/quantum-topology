/-
The changes of the equation of a holomorphic curve, in charts.
-/
import Canon.Lemmas.FloerApplications.Taubes.ChartChange
import Canon.Lemmas.FloerApplications.Taubes.Frames.FrameOperator
import Canon.Lemmas.FloerApplications.Taubes.Regularity.BoundedSections
import Canon.Lemmas.FloerApplications.Taubes.Regularity.ChartEndomorphisms
import Canon.Lemmas.FloerApplications.Taubes.Surface.Leibniz

/-!
# Changes of the equation of a curve

The change of the equation of a holomorphic curve along a section, and along a field of
endomorphisms of the contact planes, computed in a chart.

## Main results

* `FarFloer.Taubes.normalQuotient_lineChange_eq`: the change along a section in a chart.
* `FarFloer.Taubes.normalQuotient_lineChange_structure`: the change with the structure.
* `FarFloer.Taubes.IsTransverseFrame.sectionVariation_motion`: the change along a motion.
-/

universe u

open Complex EmbeddedContact Filter HeegaardFloer Manifold3 Set
open GaugeAnalysis (curveDeriv_mul_I linearisedEquation_mul_I)
open scoped ContDiff Manifold Topology

noncomputable section

namespace FarFloer.Taubes

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {x₀ : M} {v : Parametrisation M} {z : v.Domain}
  {e η : v.Domain → ℝ × Space} {X : v.Domain → ℂ} {k : ℕ} {τ : Fin k → v.Domain → ℝ × Space}

section Sums

theorem isDifferentiableAlong_zero : IsDifferentiableAlong v (fun _ => 0) z := by
  have h1 : sectionInChart v (fun _ => 0) z = fun _ => 0 :=
    funext fun y => Prod.ext rfl (map_zero _)
  rw [IsDifferentiableAlong, h1]
  exact mdifferentiableAt_const

theorem linearisedEquation_const_smul (hη : IsDifferentiableAlong v η z) (c : ℝ) (a : ℂ) :
    linearisedEquation α J v (fun y => c • η y) z a = c • linearisedEquation α J v η z a := by
  have h1 := linearisedEquation_smul (α := α) (J := J) (mdifferentiableAt_const (c := c)) hη a
  rw [mfderiv_const] at h1
  refine h1.trans ?_
  change _ + ((0 : ℝ) • η z + (0 : ℝ) • _) = _
  rw [zero_smul, zero_smul, add_zero, add_zero]

/-- The linearised equation along a sum of sections. -/
theorem linearisedEquation_sum {ι : Type*} (s : Finset ι) {η : ι → v.Domain → ℝ × Space}
    (hη : ∀ i, IsDifferentiableAlong v (η i) z) (c : ι → ℝ) (a : ℂ) :
    IsDifferentiableAlong v (fun y => ∑ i ∈ s, c i • η i y) z ∧
      linearisedEquation α J v (fun y => ∑ i ∈ s, c i • η i y) z a =
        ∑ i ∈ s, c i • linearisedEquation α J v (η i) z a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h1 := linearisedEquation_const_smul (α := α) (J := J)
      (isDifferentiableAlong_zero (v := v) (z := z)) 0 a
    simp only [smul_zero, zero_smul] at h1
    exact ⟨isDifferentiableAlong_zero, h1⟩
  | insert i s hi h =>
    simp only [Finset.sum_insert hi]
    have h1 : IsDifferentiableAlong v (fun y => c i • η i y) z :=
      (hη i).smul mdifferentiableAt_const
    exact ⟨h1.add h.1, by rw [linearisedEquation_add h1 h.1, h.2,
      linearisedEquation_const_smul (hη i)]⟩

end Sums

section Structures

/-- Endomorphisms in a chart. -/
theorem chartEndomorphism_tangentCoordChange (L : M → Space →L[ℝ] Space) {x : M}
    (hx : x ∈ (extChartAt (𝓡 3) x₀).source) (u : Space) :
    chartEndomorphism L x₀ (extChartAt (𝓡 3) x₀ x) (tangentCoordChange (𝓡 3) x x₀ x u) =
      tangentCoordChange (𝓡 3) x x₀ x (L x u) := by
  have h1 : tangentCoordChange (𝓡 3) x₀ x x (tangentCoordChange (𝓡 3) x x₀ x u) = u :=
    tangentCoordChange_apply_apply hx u
  simp only [chartEndomorphism, (extChartAt (𝓡 3) x₀).left_inv hx, ContinuousLinearMap.comp_apply,
    h1]

/-- The change of the structure by a field of endomorphisms, on a tangent vector and on its image
under the structure. -/
theorem complexStructure_commutator (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {x : M} {B : Space →L[ℝ] Space} (hB : ∀ w, IsReebVector α x w → B w = 0)
    (hB' : ∀ w, α x (fun _ => B w) = 0) (w : ℝ × Space) :
    let L : Space →L[ℝ] Space := J x
    let u := (complexStructure α J x w).2
    complexStructure α J x (0, B (L u) - L (B u)) = (0, B (L w.2) - L (B w.2)) := by
  intro L u
  have h := isComplexPlane hα hJ x
  set A := contactCovector α x
  set R := reebVector α x
  have hA (w : Space) : A (B w) = 0 := (contactCovector_apply x _).trans (hB' w)
  have hR : L R = 0 := (isStableStructure_of_isContactForm hα hJ).complex_field x
  have hBR : B R = 0 := hB R (isReebVector_reebVector hα x)
  have hu : u = w.1 • R + L w.2 := rfl
  have h1 : L u = L (L w.2) := by rw [hu, map_add, map_smul, hR, smul_zero, zero_add]
  have h2 : B u = B (L w.2) := by rw [hu, map_add, map_smul, hBR, smul_zero, zero_add]
  have h3 : B (L (L w.2)) = -B w.2 := apply_complex_complex hα hJ hB w.2
  have h4 : L (L (B u)) = -B u := h.structure_structure _ (hA u)
  have h5 : A (B (L u) - L (B u)) = 0 := by
    rw [map_sub, hA, show A (L (B u)) = 0 from h.apply_structure _, sub_zero]
  refine Prod.ext (neg_eq_zero.2 h5) ?_
  change (0 : ℝ) • R + L (B (L u) - L (B u)) = _
  rw [zero_smul, zero_add, map_sub, h4, h1, h3, h2, map_neg]
  dsimp only
  abel

end Structures

section Quotient

variable (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
  (hv : v.IsHolomorphicAt α J z) (h0 : curveDeriv v z 1 ≠ 0)
include hα hJ hv h0

/-- The quotients by the tangent plane of the curve are linear. -/
theorem normalQuotient_eq_quotientMap (w : ℝ × Space) : normalQuotient α J v e z w =
    quotientMap α J (v.map z).2 (normalPart α J v z (e z)) w := by
  rw [normalQuotient, ← quotientMap_apply,
    quotientMap_normalPart hα hJ hv h0 (normalPart_normalPart hα hJ hv h0 _)]

theorem normalQuotient_curveDeriv (a : ℂ) : normalQuotient α J v e z (curveDeriv v z a) = 0 := by
  rw [normalQuotient_eq_quotientMap hα hJ hv h0,
    quotientMap_curveDeriv hα hJ hv h0 (normalPart_normalPart hα hJ hv h0 _)]

theorem normalQuotient_complexStructure (w : ℝ × Space) :
    normalQuotient α J v e z (complexStructure α J (v.map z).2 w) =
      I * normalQuotient α J v e z w := by
  rw [normalQuotient_eq_quotientMap hα hJ hv h0, normalQuotient_eq_quotientMap hα hJ hv h0,
    quotientMap_complexStructure hα hJ]

theorem normalQuotient_self (hn : normalPart α J v z (e z) ≠ 0) :
    normalQuotient α J v e z (e z) = 1 := by
  rw [normalQuotient_eq_quotientMap hα hJ hv h0,
    ← quotientMap_normalPart hα hJ hv h0 (normalPart_normalPart hα hJ hv h0 (e z)),
    quotientMap_self hα hJ _ hn]

/-- **The equation in a chart.** -/
theorem normalQuotient_lineChange_eq
    (hvz : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map z)
    (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) (hη : IsDifferentiableAlong v η z)
    {D : ℂ →L[ℝ] ℝ × Space}
    (hD : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × Space) (chartSection x₀ v η) z D) :
    let y := extChartAt (𝓡 3) x₀ (v.map z).2
    let S := structureInChart α J x₀
    normalQuotient α J v e z (lineChange x₀ (v.map z).2 (v.map z).2
      (S y (D (X z)) - D (I * X z) +
        fderiv ℝ S y (chartSection x₀ v η z).2 (chartVelocity x₀ v z (X z)))) =
      I * sectionVariation α J v e X η z := by
  intro y S
  have hd {x₀ : M} (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source) :
      DifferentiableAt ℝ (structureInChart α J x₀) (extChartAt (𝓡 3) x₀ (v.map z).2) :=
    ((contDiffOn_structureInChart hα hJ _).contDiffAt ((isOpen_extChartAt_target x₀).mem_nhds
      ((extChartAt (𝓡 3) x₀).map_source hx))).differentiableAt (by simp)
  have h1 := linearisedEquation_chartChange v η z hx hvz.snd
    (((differentiableAt_snd (𝕜 := ℝ)).mdifferentiableAt (x := sectionInChart v η z z)).comp z hη)
    (hd (mem_extChartAt_source _)) (hd hx) (fun a => by
      rw [curveDeriv_mul_I hα hJ hv, complexStructure_apply_apply
        (isStableStructure_of_isContactForm hα hJ), add_neg_cancel]) (I * X z)
  have h2 : (show ℂ →L[ℝ] ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) (fun y => (η y).1) z).prod
      (show ℂ →L[ℝ] Space from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Space)
        (fun y => tangentCoordChange (𝓡 3) (v.map y).2 x₀ (v.map y).2 (η y).2) z) = D := by
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := chartSection x₀ v η z)).hasMFDerivAt.comp z hD
    have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := chartSection x₀ v η z)).hasMFDerivAt.comp z hD
    exact ContinuousLinearMap.ext fun a =>
      Prod.ext (congrArg (fun L : ℂ →L[ℝ] ℝ => L a) h2.mfderiv)
        (congrArg (fun L : ℂ →L[ℝ] Space => L a) h3.mfderiv)
  have h3 : D (I * X z) + S y (D (I * (I * X z))) + fderiv ℝ S y (chartSection x₀ v η z).2
      (chartVelocity x₀ v z (I * (I * X z))) = lineChange (v.map z).2 x₀ (v.map z).2
        (linearisedEquation α J v η z (I * X z)) := by
    rw [← h2]
    exact h1
  have h4 : I * (I * X z) = -X z := by rw [← mul_assoc, I_mul_I, neg_one_mul]
  rw [h4, map_neg, map_neg, map_neg, map_neg, linearisedEquation_mul_I hα hJ hv
    (hd (mem_extChartAt_source _)), map_neg] at h3
  have h5 : S y (D (X z)) - D (I * X z) +
      fderiv ℝ S y (chartSection x₀ v η z).2 (chartVelocity x₀ v z (X z)) =
        lineChange (v.map z).2 x₀ (v.map z).2
          (complexStructure α J (v.map z).2 (linearisedEquation α J v η z (X z))) := by
    rw [← neg_inj, ← h3]
    abel
  rw [h5, lineChange_lineChange (mem_extChartAt_source _) hx,
    normalQuotient_complexStructure hα hJ hv h0]
  rfl

/-- **The change of the structure in a chart.** -/
theorem normalQuotient_lineChange_structure (hx : (v.map z).2 ∈ (extChartAt (𝓡 3) x₀).source)
    {B : M → Space →L[ℝ] Space} (hB : ∀ x w, IsReebVector α x w → B x w = 0)
    (hB' : ∀ x w, α x (fun _ => B x w) = 0) :
    let y := extChartAt (𝓡 3) x₀ (v.map z).2
    let u := (chartVelocity x₀ v z (X z)).2
    normalQuotient α J v e z (lineChange x₀ (v.map z).2 (v.map z).2
      (0, chartEndomorphism B x₀ y (chartEndomorphism J x₀ y u) -
        chartEndomorphism J x₀ y (chartEndomorphism B x₀ y u))) =
      I * structureVariation α J v e X B z := by
  intro y u
  let L : Space →L[ℝ] Space := J (v.map z).2
  have h1 : ((0, chartEndomorphism B x₀ y (chartEndomorphism J x₀ y u) -
      chartEndomorphism J x₀ y (chartEndomorphism B x₀ y u)) : ℝ × Space) =
      lineChange (v.map z).2 x₀ (v.map z).2 (0, B (v.map z).2 (L (curveDeriv v z (X z)).2) -
        L (B (v.map z).2 (curveDeriv v z (X z)).2)) := by
    have h2 (L : M → Space →L[ℝ] Space) := chartEndomorphism_tangentCoordChange L hx
    refine Prod.ext rfl ?_
    refine Eq.trans ?_ (map_sub (tangentCoordChange (𝓡 3) (v.map z).2 x₀ (v.map z).2) _ _).symm
    exact congrArg₂ (· - ·) ((congrArg _ (h2 J (curveDeriv v z (X z)).2)).trans (h2 B _))
      ((congrArg _ (h2 B (curveDeriv v z (X z)).2)).trans (h2 J _))
  rw [h1, lineChange_lineChange (mem_extChartAt_source _) hx]
  refine (congrArg (normalQuotient α J v e z) (complexStructure_commutator hα hJ (hB _) (hB' _)
    (curveDeriv v z (X z))).symm).trans ?_
  rw [normalQuotient_complexStructure hα hJ hv h0, ← curveDeriv_mul_I hα hJ hv]
  rfl

end Quotient

section Frame

variable {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ} {h : v.Domain → ℂ}

theorem IsTransverseFrame.isDifferentiableAlong_motion (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hv : IsTransverseFrame α J v σ l e X T A)
    (hτ : ∀ i, IsSmoothAlong v (τ i) v.interior) (hz : z ∈ v.interior)
    (hh : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z) (κ : EuclideanSpace ℝ (Fin k)) :
    IsDifferentiableAlong v (frameSection α J v e h ()) z ∧
      IsDifferentiableAlong v (motion α J v e τ h κ) z := by
  have := hv.isCurve.2.1
  have hU := isOpen_punctured.mem_nhds hz
  have h1 := ((hv.isSmoothAlong.isDifferentiableAlong hU).smul
    (reCLM.hasFDerivAt.hasMFDerivAt.comp z hh.hasMFDerivAt).mdifferentiableAt).add
      (((hv.isSmoothAlong.complexStructure hα hJ isOpen_punctured).isDifferentiableAlong hU).smul
        (imCLM.hasFDerivAt.hasMFDerivAt.comp z hh.hasMFDerivAt).mdifferentiableAt)
  exact ⟨h1, h1.add (linearisedEquation_sum (α := α) (J := J) Finset.univ
    (fun i => (hτ i).isDifferentiableAlong hU) κ 0).1⟩

/-- **The equation along a motion.** -/
theorem IsTransverseFrame.sectionVariation_motion (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hv : IsTransverseFrame α J v σ l e X T A)
    (hτ : ∀ i, IsSmoothAlong v (τ i) v.interior) (hz : z ∈ immersedPart v)
    (hh : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) h z) (κ : EuclideanSpace ℝ (Fin k)) :
    sectionVariation α J v e X (motion α J v e τ h κ) z = surfaceOperator v X T h z +
      ∑ i, κ i • sectionVariation α J v e X (τ i) z := by
  have := hv.isCurve.2.1
  have hhz := hv.isCurve.2.2.2.2.2.1 z hz.1
  have h0 : curveDeriv v z 1 ≠ 0 := fun h =>
    one_ne_zero (α := ℂ) (hz.2 (h.trans (map_zero _).symm))
  have hU := isOpen_punctured.mem_nhds hz.1
  have he := hv.isSmoothAlong.isDifferentiableAlong hU
  have he' := (hv.isSmoothAlong.complexStructure hα hJ isOpen_punctured).isDifferentiableAlong hU
  have hL := normalQuotient_eq_quotientMap (e := e) hα hJ hhz h0
  set L := quotientMap α J (v.map z).2 (normalPart α J v z (e z))
  have hLe : L (e z) = 1 :=
    (hL _).symm.trans (normalQuotient_self hα hJ hhz h0 (hv.normalPart_ne_zero z hz))
  -- the potential
  have hc (c : ℂ) :
      sectionVariation α J v e X (frameSection α J v e (fun _ => c) ()) z = T z c := by
    rw [hv.sectionVariation_eq (fun _ => c) contMDiffOn_const z hz,
      surfaceOperator_eq (L := 0) hz.1 (hasMFDerivAt_const c z)]
    simp
  have h1 := hc 1
  have h2 := hc I
  rw [sectionVariation, hL, show frameSection α J v e (fun _ => 1) () = e
    from funext fun y => by
      refine (complexLine_apply _ _ _).trans ?_
      rw [one_re, one_im, one_smul, zero_smul, add_zero]] at h1
  rw [sectionVariation, hL, show frameSection α J v e (fun _ => I) () =
    fun y => complexStructure α J (v.map y).2 (e y) from funext fun y => by
      refine (complexLine_apply _ _ _).trans ?_
      rw [I_re, I_im, one_smul, zero_smul, zero_add]] at h2
  have h3 := linearisedEquation_complexLine hα hJ hh he he' (X z)
  have h4 := linearisedEquation_sum (α := α) (J := J) Finset.univ
    (fun i => (hτ i).isDifferentiableAlong hU) κ (X z)
  have h6 := linearisedEquation_add (α := α) (J := J)
    (hv.isDifferentiableAlong_motion hα hJ hτ hz.1 hh κ).1 h4.1 (X z)
  rw [sectionVariation, hL]
  refine (congrArg L h6).trans ?_
  rw [map_add, h4.2, map_sum]
  congr 1
  · refine (congrArg L h3).trans ((map_add L _ _).trans ?_)
    rw [surfaceOperator_eq hz.1 hh.hasMFDerivAt, map_add L ((h z).re • _), map_smul, map_smul, h1,
      h2, quotientMap_complexLine hα hJ, hLe, mul_one, ← map_smul, ← map_smul, ← map_add]
    refine congrArg₂ (· + ·) rfl (congrArg (T z) ?_)
    rw [real_smul, real_smul, mul_one, re_add_im]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, sectionVariation, hL]

end Frame

end FarFloer.Taubes
