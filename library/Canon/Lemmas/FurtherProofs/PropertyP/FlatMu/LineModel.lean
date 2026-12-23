/-
The isometry of the square integrable forms on a product with the line with the paths of forms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.LineSlices
import Canon.Lemmas.FurtherProofs.PropertyP.FlatMu.PathModel
import Canon.Lemmas.FurtherProofs.PropertyP.Index.EndTurn
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.ProductCylinder

/-!
# The isometry of the forms with the paths of forms

A form on the product of the line with a closed three-manifold is the path of its slices. The values
on the slices are turned by a field of rotations `S`, which brings the frames of the two manifolds
together.

## Main definitions

* `FurtherProofs.PropertyP.IsSliceIsometry S j Φ`: the isometry `Φ` maps a form to its slices.
* `FurtherProofs.PropertyP.linePath`: the path of a smooth form.

## Main results

* `FurtherProofs.PropertyP.exists_isSliceIsometry`: there is such an isometry.
-/

open scoped Manifold ContDiff Topology Quaternion RealInnerProductSpace ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Turn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The rotations of the forms and of their images under the deformation operator. -/
theorem IsProductPart.isTurnField_line (h : IsProductPart G f e univ τ R j)
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q) :
    IsTurnField J (fun y => formTurn (R y)) (twistForm q) imaginaryForms ∧
      IsTurnField J (fun y => formTurn (valueTurn (R y))) (twistForm q) imaginaryForms := by
  have h1 : ∀ A : N → Matrix (Fin 4) (Fin 4) ℝ, (∀ i k, ContMDiff J 𝓘(ℝ) ∞ fun y => A y i k) →
      (∀ y a, ‖formTurn (A y) a‖ = ‖a‖) → (∀ (g : G) y, A (g • y) = A y) →
        IsTurnField J (fun y => formTurn (A y)) (twistForm q) imaginaryForms := fun A hA hn hG =>
    ⟨contMDiff_formTurn hA, hn, fun y a ha i => by
      rw [formTurn_apply]
      simp [Fin.sum_univ_four, mem_imaginaryForms.1 ha], fun g y a => by
      rw [hG]
      exact formTurn_mapForm _ _ _⟩
  have h2 : ∀ (g : G) y, R (g • y) = R y := fun g => h.turn_smul he ht ht' g (mem_univ 0)
  exact ⟨h1 R h.contMDiff_turn
    (fun y => norm_formTurn (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1) h2,
    h1 _ (contMDiff_valueTurn h.contMDiff_turn)
      (fun y => norm_formTurn_valueTurn (h.turn_mem y)) fun g y => by rw [h2]⟩

end Turn

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [Fintype G] [MulAction G M] [MulAction G N] {q : G → ℍ[ℝ]}
  {e : Fin 4 → (x : M) → TangentSpace I x} {f : Fin 3 → (y : N) → TangentSpace J y} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {S S' : N → FormSpace →L[ℝ] FormSpace}

/-- The isometry `Φ` maps forms on the product to the paths of their slices, with the values turned
by `S`. -/
def IsSliceIsometry (S : N → FormSpace →L[ℝ] FormSpace) (j : ℝ × N → M)
    (Φ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃ₗᵢ[ℝ]
    Lp (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) 2 (volume : Measure ℝ)) : Prop :=
  ∀ a w u, a.1 =ᵐ[frameVolume e] w → IsSlicePath S j w u → MemLp u 2 volume → Φ a =ᵐ[volume] u

variable (h : IsProductPart G f e univ τ R j) (hf : IsLocalFrameOn J E' ∞ f univ)
  (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (ht' : IsTwist f q)
  (hS : IsTurnField J S (twistForm q) imaginaryForms)

/-- The slice of a smooth form at the time `t`. -/
def lineSlice (t : ℝ) : ↥(smoothTwisted (twistForm q) imaginaryForms he) →ₗ[ℝ]
    ↥(smoothTwisted (twistForm q) imaginaryForms hf) where
  toFun w := ⟨fun y => S y (w.1 (j (t, y))), h.mem_smoothTwisted_slice hf ht' hS
    (isSmoothJet_smoothJet w).contMDiff (isSmoothJet_smoothJet w).isCarried t⟩
  map_add' _ _ := Subtype.ext (funext fun y => map_add (S y) _ _)
  map_smul' c _ := Subtype.ext (funext fun y => map_smul (S y) c _)

/-- The path of the slices of a smooth form. -/
def linePath : ↥(smoothTwisted (twistForm q) imaginaryForms he) →ₗ[ℝ]
    ℝ → TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f) :=
  LinearMap.pi fun t => SliceTerm.smoothForm hf q ∘ₗ lineSlice h hf he ht' hS t

omit [T2Space M] [SigmaCompactSpace M] in
theorem isSlicePath_linePath (w : ↥(smoothTwisted (twistForm q) imaginaryForms he)) :
    IsSlicePath S j w.1 (linePath h hf he ht' hS w) := fun t =>
  SliceTerm.coeFn_smoothForm (lineSlice h hf he ht' hS t w)

omit [T2Space M] [SigmaCompactSpace M] in
theorem memLp_linePath (w : ↥(smoothTwisted (twistForm q) imaginaryForms he)) :
    MemLp (linePath h hf he ht' hS w) 2 volume := by
  have := SeibergWitten.isFiniteMeasure_frameVolume hf
  have := SeibergWitten.secondCountableTopology_of_compact hf
  have hw := isSmoothJet_smoothJet w
  have h1 : Continuous fun p : ℝ × N => S p.2 (w.1 (j p)) := by
    refine (hS.contMDiff.continuous.comp continuous_snd).clm_apply (hw.contMDiff.continuous.comp ?_)
    exact continuous_iff_continuousAt.2 fun p => (h.contMDiffAt (mem_univ p.1)).continuousAt
  have h2 := continuous_of_slices (u := linePath h hf he ht' hS w) ⟨_, h1⟩
    (isSlicePath_linePath h hf he ht' hS w)
  refine (memLp_two_iff_integrable_sq_norm h2.aestronglyMeasurable).2 ?_
  have h3 := (h.setIntegral_eq hf he MeasurableSet.univ subset_rfl
      h.contMDiff_time.continuous.measurable (F := fun x => ‖w.1 x‖ ^ 2) ?_).1.integral_prod_left
  · rw [Measure.restrict_univ] at h3
    refine h3.congr (.of_forall fun t => ?_)
    refine Eq.trans ?_ (norm_sq_eq_integral (isSlicePath_linePath h hf he ht' hS w t)).symm
    simp only [hS.norm_map]
  · refine (((Lp.memLp (twistedValue _ _ he (smoothJet _ _ he w)).1).integrable_norm_pow
      two_ne_zero).congr ?_).integrableOn
    filter_upwards [hw.coeFn_twistedValue] with x hx
    rw [hx]

variable (hS' : IsTurnField J S' (twistForm q) imaginaryForms) (hSS' : ∀ y a, S y (S' y a) = a)
include hS' hSS'

include ht in
/-- Products of functions of the time and of smooth forms on the slices. -/
theorem exists_linePath_eq_smul {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (x : ↥(smoothTwisted (twistForm q) imaginaryForms hf)) :
    ∃ w, ∀ t, linePath h hf he ht' hS w t = φ t • SliceTerm.smoothForm hf q x := by
  have hx := isSmoothJet_smoothJet x
  have h1 : ∀ t y, j.symm (j (t, y)) = (t, y) := fun t y => j.left_inv (h.mem_source (mem_univ t))
  have h2 : ∀ x, j (j.symm x) = x := fun x => j.right_inv (by simp [h.target_eq])
  have hj : ContMDiff I (𝓘(ℝ, ℝ).prod J) ∞ j.symm := by
    have h3 := h.contMDiffOn_symm
    rwa [show j.target = univ by simp [h.target_eq], contMDiffOn_univ] at h3
  let w : M → FormSpace := fun z => φ (j.symm z).1 • S' (j.symm z).2 (x.1 (j.symm z).2)
  have hw : ContMDiff I 𝓘(ℝ, FormSpace) ∞ w := fun z =>
    ((hφ.contMDiff.comp (contMDiff_fst.comp hj)) z).smul
      (((hS'.contMDiff.comp (contMDiff_snd.comp hj)) z).clm_apply
        ((hx.contMDiff.comp (contMDiff_snd.comp hj)) z))
  have hwc : HasCompactSupport w := by
    refine HasCompactSupport.intro (K := j '' (tsupport φ ×ˢ univ))
      ((hφc.isCompact.prod isCompact_univ).image_of_continuousOn
        (j.continuousOn.mono fun p _ => h.mem_source (mem_univ p.1))) fun z hz => ?_
    have h3 : φ (j.symm z).1 = 0 := image_eq_zero_of_notMem_tsupport fun h3 =>
      hz ⟨j.symm z, ⟨h3, mem_univ _⟩, h2 z⟩
    exact (congrArg (· • _) h3).trans (zero_smul _ _)
  have hwr : IsCarried (twistForm q) imaginaryForms w := by
    refine ⟨fun z => imaginaryForms.smul_mem _ (hS'.isTwistedField.mem _ _ (hx.isCarried.mem _)),
      fun g z => ?_⟩
    have h3 : j.symm (g • z) = ((j.symm z).1, g • (j.symm z).2) := by
      rw [← h1, h.smul g _ _ (mem_univ _), Prod.mk.eta, h2]
    simp only [w, h3, hx.isCarried.smul, hS'.isTwistedField.smul, map_smul]
  obtain ⟨L, hL⟩ := exists_jet_of_hasCompactSupport he hw hwc
  refine ⟨⟨w, ⟨L, (mem_twistedJets_iff ht ht.isIsometricAction_twistForm L).2 ⟨w, ?_, hwr⟩⟩,
    hw, hwr, hL⟩,
    fun t => Subtype.ext (Lp.ext ((isSlicePath_linePath h hf he ht' hS _ t).trans ?_))⟩
  · filter_upwards [hL, SeibergWitten.coeFn_jetValue he L] with z h4 h5
    rw [h5, h4]
  · filter_upwards [SliceTerm.coeFn_smoothForm x,
      Lp.coeFn_smul (φ t) (SliceTerm.smoothForm hf q x).1] with y h4 h5
    refine Eq.trans ?_ h5.symm
    rw [Pi.smul_apply, h4]
    simp only [w, h1, map_smul, hSS']

include ht in
/-- **The forms as paths.** -/
theorem isPathModel_linePath :
    IsPathModel ((twistedValue (twistForm q) imaginaryForms he).toLinearMap ∘ₗ
      smoothJet (twistForm q) imaginaryForms he) (linePath h hf he ht' hS) where
  denseRange := (denseRange_twistedValue ht ht.isIsometricAction_twistForm).comp
    (denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection h.isExhaustion)
      (twistedValue _ _ he).continuous
  memLp := memLp_linePath h hf he ht' hS
  inner_eq w z := h.inner_eq_integral hf he hS.norm_map (isSmoothJet_smoothJet w).coeFn_twistedValue
    (isSmoothJet_smoothJet z).coeFn_twistedValue (isSlicePath_linePath h hf he ht' hS w)
      (isSlicePath_linePath h hf he ht' hS z)
  dense := by
    refine (SliceTerm.denseRange_smoothForm (he := hf) ht').mono ?_
    rintro _ ⟨x, rfl⟩ φ hφ hφc
    exact exists_linePath_eq_smul h hf he ht ht' hS hS' hSS' hφ hφc x

include h hf he ht ht' hS in
/-- **The isometry** of the forms with the paths of forms, whose values are turned by `S`. -/
theorem exists_isSliceIsometry :
    ∃ Φ : TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e) ≃ₗᵢ[ℝ]
      Lp (TwistedLp (twistForm q) imaginaryForms 2 (frameVolume f)) 2 (volume : Measure ℝ),
      IsSliceIsometry S j Φ :=
  ⟨(isPathModel_linePath h hf he ht ht' hS hS' hSS').isometry, fun _ _ _ ha hu hm =>
    (isPathModel_linePath h hf he ht ht' hS hS' hSS').coeFn_isometry hm fun x =>
      h.inner_eq_integral hf he hS.norm_map (isSmoothJet_smoothJet x).coeFn_twistedValue ha
        (isSlicePath_linePath h hf he ht' hS x) hu⟩

end FurtherProofs.PropertyP
