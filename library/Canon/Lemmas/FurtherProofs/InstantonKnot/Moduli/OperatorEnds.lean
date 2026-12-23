/-
The forms of surfaces and points on the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.IntegrandSums
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.IrreducibleSlices
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OperatorForms

/-!
# Surfaces and points on the ends

The sum of the forms of a surface on the ends of a four-manifold is exact, if the surface bounds in
the manifold.  So is the difference of the forms of a point on two ends of a component.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.exists_surfacePrimitive`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsRegularUpTo.exists_pointPrimitive`
-/

open scoped Manifold ContDiff Quaternion
open Set Filter Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

namespace SliceDatum

variable {N : SliceDatum J}

section Surface

variable {f : N.Slice → ℂ} (hf : ContMDiff J 𝓘(ℝ, ℂ) ∞ f) (hf' : ∀ y, ‖f y‖ = 1)
include hf hf'

/-- The form of a surface is closed. -/
theorem isExtDeriv_surfaceForm :
    N.bundle.forms.IsExtDeriv N.bundle.irreducibles (N.surfaceForm f) 0 :=
  QuaternionBundle.isExtDeriv_surfaceForm (isClosedBivector_angularForm hf hf')

/-- The form of a surface is basic. -/
theorem isBasic_surfaceForm : N.bundle.IsBasic N.bundle.irreducibles (N.surfaceForm f) :=
  QuaternionBundle.isBasic_surfaceForm (isClosedBivector_angularForm hf hf')

end Surface

/-- The form of a point is closed. -/
theorem isExtDeriv_pointForm [ConnectedSpace N.Slice] :
    N.bundle.forms.IsExtDeriv N.bundle.irreducibles N.pointForm 0 := by
  have h1 : N.bundle.forms.IsExtDeriv N.bundle.irreducibles N.bundle.pointClassForm 0 :=
    QuaternionBundle.isExtDeriv_pointClassForm
  have h2 := h1.const_smul (N.frame.volume.real univ)⁻¹
  rwa [smul_zero] at h2

/-- The form of a point is basic. -/
theorem isBasic_pointForm [ConnectedSpace N.Slice] :
    N.bundle.IsBasic N.bundle.irreducibles N.pointForm :=
  QuaternionBundle.isBasic_pointClassForm.const_smul _

end SliceDatum

namespace QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε} {P : Perturbation F} {m : ℤ}

/-- **Surfaces** on the ends. -/
theorem IsRegularUpTo.exists_surfacePrimitive (hW : W.IsRegularUpTo P m) {θ : M → ℂ}
    {f : ∀ k, (N k).Slice → ℂ} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ) (hθ' : ∀ x, ‖θ x‖ = 1)
    (hfs : ∀ k, ContMDiff J 𝓘(ℝ, ℂ) ∞ (f k)) (hf' : ∀ k y, ‖f k y‖ = 1) {a : ℝ}
    (hf : ∀ k (p : ℝ × (N k).Slice), a < ε k * p.1 → θ ((W.endAt k).map p) = f k p.2) :
    ∀ᶠ t : ℝ in atTop, ∃ β : SectionForm M FormSpace 1, F.IsIntegrand (W.solutions P) β
      (∑ k, ε k • ((N k).surfaceForm (f k)).comap (sliceForm (W.endAt k).map (ε k * t))) := by
  obtain ⟨R, hR⟩ := hW.exists_isNeighbourhood
  filter_upwards [eventually_gt_atTop (max (max R a) 0 + 1)] with t ht
  have h1 : max (max R a) 0 < t - 1 := by linarith
  have h2 := max_lt_iff.1 h1
  have h3 := max_lt_iff.1 h2.1
  obtain ⟨β, h4, h5, h6⟩ := W.exists_isExtDeriv_surfaceForm hθ hθ' (a := t - 1) (b := t + 1)
    (s := t) h2.2.le ⟨by linarith, by linarith⟩ fun k p hp => hf k p (h3.2.trans hp)
  refine ⟨β, .of_isExtDeriv (.sum_smul (fun k => ?_) _ _) h4 h5 (hR _ isCompact_Icc
    fun s hs => h3.1.trans_le hs.1) (W.isEndSystem.isCompact_le _) h6⟩
  exact isIntegrand_comap_slice (h2.2.trans (by linarith)) (fun A hA => hR {t} isCompact_singleton
    (singleton_subset_iff.2 (h3.1.trans (by linarith))) A hA)
    (SliceDatum.isExtDeriv_surfaceForm (hfs k) (hf' k))
    (SliceDatum.isBasic_surfaceForm (hfs k) (hf' k)) ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

/-- **A point** on two ends of a component. -/
theorem IsRegularUpTo.exists_pointPrimitive [DecidableEq κ] (hW : W.IsRegularUpTo P m)
    {k l : κ} {x y : M} (hx : x ∈ (W.endAt k).map.target) (hy : y ∈ (W.endAt l).map.target)
    (hxy : y ∈ connectedComponent x) :
    ∀ᶠ t : ℝ in atTop, ∃ β : SectionForm M FormSpace 3, F.IsIntegrand (W.solutions P) β
      (∑ e, (Pi.single k 1 - Pi.single l 1 : κ → ℝ) e •
        (N e).pointForm.comap (sliceForm (W.endAt e).map (ε e * t))) := by
  obtain ⟨R, hR⟩ := hW.exists_isNeighbourhood
  have (k : κ) := (hW.isMorse k).connectedSpace
  filter_upwards [eventually_gt_atTop (max R 0)] with t ht
  have h1 := max_lt_iff.1 ht
  have h2 := hR {t} isCompact_singleton (singleton_subset_iff.2 h1.1)
  obtain ⟨β, K, hK, h3, h4, h5⟩ := W.exists_isExtDeriv_pointClassForm h1.2 hx hy hxy
  refine ⟨β, .of_isExtDeriv (.sum_smul (fun e => ?_) _ _) (𝒟 := W.irreducibleOn {t}) ?_ h4 h2 hK h3⟩
  · have h7 := (isIntegrand_comap_slice h1.2 h2 (k := e) isExtDeriv_pointClassForm
      isBasic_pointClassForm ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩).const_smul
        ((N e).frame.volume.real univ)⁻¹
    change F.IsIntegrand _ _ ((_ : ℝ) • 0) at h7
    rwa [smul_zero] at h7
  · rwa [SectionForm.sum_single_sub]

end QuaternionBundle.Ends

end FurtherProofs.InstantonKnot
