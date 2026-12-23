/-
The norm of a perturbation on a cylindrical end of an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.SliceForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationVolume
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.PerturbationSpace
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SymmetricTerms

/-!
# Norms on ends

A one-form on a cylindrical end which is a multiple of one-forms of the slices has the square norm
of these, integrated over the time.  This holds for the elements of a space of perturbations which
are slice terms with a common weight.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.End.lintegral_enorm_sq`: one-forms on an end.
* `FurtherProofs.Orbifold.PerturbationSpace.lintegral_enorm_sq`: perturbations.
-/

open scoped ENNReal Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.InstantonKnot (headForm tailForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {e : F.End J} {φ : ℝ → ℝ}

/-- **The norm of a one-form on an end** which is a multiple of one-forms of the slices. -/
theorem QuaternionBundle.End.lintegral_enorm_sq {f : M → FormSpace}
    (hf : AEStronglyMeasurable f T.volume) (h0 : ∀ x ∉ e.toEnd.map.target, f x = 0)
    {v : ℝ → e.toEnd.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : ∀ t, 0 < e.toEnd.sign * t → ∀ y, f (e.toEnd.map (t, y)) = φ t • liftForm (v t y)) :
    ∫⁻ x, ‖f x‖ₑ ^ 2 ∂T.volume = ∫⁻ t in {t | 0 < e.toEnd.sign * t},
      ‖φ t‖ₑ ^ 2 * ∫⁻ y, ‖v t y‖ₑ ^ 2 ∂e.toEnd.frame.volume := by
  have h1 : AEMeasurable (fun x => ‖f x‖ₑ ^ 2) T.volume := hf.enorm.pow_const 2
  have h2 : e.toEnd.map.source = {t | 0 < e.toEnd.sign * t} ×ˢ univ :=
    ext fun p => (e.toEnd.mem_source_map p).trans ⟨fun h => ⟨h, mem_univ _⟩, And.left⟩
  have h3 := e.toEnd.isIdentification
  have h4 : AEMeasurable (fun p => ‖f (e.toEnd.map p)‖ₑ ^ 2)
      (e.toEnd.frame.cylinder.volume.restrict e.toEnd.map.source) :=
    AEMeasurable.comp_aemeasurable (g := fun x => ‖f x‖ₑ ^ 2)
      (by rw [h3.map_restrict]; exact h1.restrict) h3.aemeasurable
  have h5 : MeasurableSet {t | 0 < e.toEnd.sign * t} :=
    (isOpen_lt continuous_const (continuous_const.mul continuous_id)).measurableSet
  rw [← setLIntegral_eq_of_support_subset (s := e.toEnd.map.target) ?_, ← h3.lintegral_comp h1]
  · rw [h2, MetricFrame.volume_cylinder, ← Measure.prod_restrict, Measure.restrict_univ] at h4 ⊢
    rw [lintegral_prod _ h4]
    refine setLIntegral_congr_fun h5 fun t ht => ?_
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun y => ?_
    rw [h t ht, enorm_smul, mul_pow, ← ofReal_norm (liftForm _), InstantonKnot.norm_liftForm,
      ofReal_norm]
  · exact fun x hx => by_contra fun h1 => hx (by simp [h0 x h1])

/-- **The norm of an element of a space of perturbations** which live on an end and are slice terms
there, with a common weight. -/
theorem PerturbationSpace.lintegral_enorm_sq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (D : PerturbationSpace F X) {P : ℕ → SliceTerm e.bundle}
    (hP : ∀ i, e.IsWeightedTerm (P i) φ {t | 0 < e.toEnd.sign * t} (D.term i).toFun)
    {A : M → FormSpace} (hA : F.IsConnection A)
    (h0 : ∀ i, ∀ x ∉ e.toEnd.map.target, (D.term i).toFun A x = 0) (w : X) :
    ∫⁻ x, ‖(D.perturbation w).toFun A x‖ₑ ^ 2 ∂T.volume = ∫⁻ t in {t | 0 < e.toEnd.sign * t},
      ‖φ t‖ₑ ^ 2 * ∫⁻ y, ‖∑' i, D.coordinate i w • (P i).toFun (e.slice A t) y‖ₑ ^ 2
        ∂e.toEnd.frame.volume := by
  refine QuaternionBundle.End.lintegral_enorm_sq
    ((D.perturbation w).isSmooth hA).stronglyMeasurable.aestronglyMeasurable
    (fun x hx => ?_) fun t ht y => ?_
  · simp [perturbation_toFun, h0 _ x hx]
  have h1 := D.hasSum_toFun hA w (e.toEnd.map (t, y))
  simp only [hP _ A hA t ht y] at h1
  rcases eq_or_ne (φ t) 0 with h2 | h2
  · simp only [h2, zero_smul, smul_zero] at h1 ⊢
    exact h1.unique hasSum_zero
  have h3 : Summable fun i => D.coordinate i w • (P i).toFun (e.slice A t) y := by
    refine ((h1.summable.const_smul (φ t)⁻¹).mapL
      (tailForm 3 ℍ[ℝ]).toContinuousLinearMap).congr fun i => PiLp.ext fun j => ?_
    show (φ t)⁻¹ • D.coordinate i w • φ t • (P i).toFun (e.slice A t) y j = _
    rw [smul_comm (D.coordinate i w), inv_smul_smul₀ h2]
    rfl
  refine h1.unique (((h3.hasSum.mapL (headForm 3 ℍ[ℝ]).toContinuousLinearMap).const_smul
    (φ t)).congr_fun fun i => ?_)
  show D.coordinate i w • φ t • headForm 3 ℍ[ℝ] ((P i).toFun (e.slice A t) y) =
    φ t • headForm 3 ℍ[ℝ] (D.coordinate i w • (P i).toFun (e.slice A t) y)
  rw [map_smul, smul_comm]

end FurtherProofs.Orbifold
