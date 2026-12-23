/-
Transforms of smooth connections in a slice are smooth.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.GaugeClass
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.SliceSolution
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.Smooth

/-!
# Smooth transforms

A weak transform of a smooth connection in the slice through a smooth connection is smooth: its form
solves an elliptic equation whose right side is the transform of the curvature, and it is as regular
as the gauge transformation, which has one derivative more than the form.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.isJet_imaginaryPart`: forms of class `L²_1` which are
  almost everywhere equal to a connection.
* `FurtherProofs.Orbifold.QuaternionBundle.IsWeakTransform.exists_isJet`: smoothness.
-/

open scoped Quaternion
open Module
open FurtherProofs.PropertyP (FormSpace formBracket formBracket_mem_imaginaryForms selfDualForm)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

open InstantonKnot (ImaginaryForm imaginaryPart imaginaryPart_toForm isDiracSymbol_valueSymbol
  toForm toForm_imaginaryPart valueSymbol)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {A₀ A b Φ : M → FormSpace} {u : M → ℍ[ℝ]}

omit [SigmaCompactSpace M] in
/-- A form of class `L²_1` which is almost everywhere equal to a connection. -/
theorem isJet_imaginaryPart {J : F.imaginaryForms.jets} (hb : F.IsConnection b)
    (hJ : (fun x => toForm (F.imaginaryForms.jetValue J x)) =ᵐ[T.volume] b) :
    F.imaginaryForms.IsJet J.1 fun x => imaginaryPart (b x) := by
  have h : F.imaginaryForms.jetValue J =ᵐ[T.volume] fun x => imaginaryPart (b x) := by
    filter_upwards [hJ] with x hx
    rw [← hx, imaginaryPart_toForm]
  exact ⟨hb.isSmooth_imaginaryPart, h, ((MetricBundle.isLocalJet_jet J).congr h .rfl).ae_eq
    hb.isSmooth_imaginaryPart.isLocalJet⟩

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [SigmaCompactSpace M] in
/-- The class of the transform of a smooth self-dual form. -/
private theorem memLoc_transform (hE : finrank ℝ E = 4) (hΦ : F.values.IsSmooth Φ) {m : ℕ}
    (hu : F.MemLoc (m + 1) u) :
    F.values.MemLoc m fun x => WithLp.toLp 2 fun i => star (u x) * Φ x i * u x := by
  have h1 := (F.isParallelPairing_mul.tensor T.values).memLoc_of_isSmooth hΦ hu
  refine (congrArg (F.values.MemLoc m) (funext fun x => PiLp.ext fun i => ?_)).mpr
    ((F.isParallelPairing_mul.flip.tensor T.values).memLoc hE h1 (F.isParallel_star.memLoc hu))
  exact mul_assoc _ _ _

omit [SigmaCompactSpace M] in
/-- **Transforms of smooth connections in a slice are smooth.** -/
theorem IsWeakTransform.exists_isJet (hbu : F.IsWeakTransform A₀ A b u) (hE : finrank ℝ E = 4)
    (hA₀ : F.IsConnection A₀) (hA : F.IsConnection A) {J : F.imaginaryForms.jets}
    (hJ : (fun x => toForm (F.imaginaryForms.jetValue J x)) =ᵐ[T.volume] b)
    (hD : ∀ᵐ x ∂T.volume, ∑ i, valueSymbol ℍ[ℝ] i (toForm (F.imaginaryForms.jetGradient J x i)) =
      toForm (imaginaryPart (F.curvatureDifference (selfDualForm (F.selfDualCurvature A₀)) A u x -
        (1 / 2 : ℝ) • formBracket (b x) (b x) - formBracket (A x) (b x)))) :
    ∃ w, F.imaginaryForms.IsJet J.1 w ∧ b =ᵐ[T.volume] (fun x => toForm (w x)) ∧
      F.IsGaugeEquivalent A₀ (A + fun x => toForm (w x)) := by
  have hΦ := F.isSmooth_selfDualCurvature hA₀.1
  have hloc := (IsParallel.isLocalJet (L := (toForm (n := 4)).toContinuousLinearMap)
    isParallel_toForm (MetricBundle.isLocalJet_jet J)).congr hJ .rfl
  obtain ⟨v, hv, hbv⟩ := hloc.exists_isSmooth hE F.isParallelSymbol_valueSymbol
    isDiracSymbol_valueSymbol (Z := fun x => formBracket (A x))
    (κ := F.curvatureDifference (selfDualForm (F.selfDualCurvature A₀)) A u)
    (fun x u hu => F.onCover.isParallelPairing_formBracket.isSmoothAt
      (InstantonKnot.MetricBundle.IsSmooth.isSmoothAt hA.1 x) hu)
    (F.isParallelPairing_formBracket.const_smul (1 / 2)) (by
      filter_upwards [hD] with x hx
      have h6 {B : M → FormSpace} (hB : F.IsConnection B) (i : Fin 4) :
          (selfDualForm (F.selfDualCurvature B) x i).re = 0 := by
        refine Fin.cases rfl (fun i => ?_) i
        simp [selfDualForm, selfDualCurvature, PropertyP.selfDual,
          re_curvature hB.2 (hB.1.isDiffAt x)]
      rw [toForm_imaginaryPart fun i => ?_] at hx
      · refine (congrArg (· + _ + _) hx).trans ?_
        show _ - _ - _ + _ + (1 / 2 : ℝ) • formBracket (b x) (b x) = _
        abel
      · have h7 := formBracket_mem_imaginaryForms
        simp only [PropertyP.mem_imaginaryForms] at h7
        simp [h6 hA, h6 hA₀, h7, curvatureDifference]
        ring)
    fun m hm => (memLoc_transform hE hΦ ((hbu.isWeakGauge.memLoc hE hA₀.1
      ((hA.1.memLoc _).add hm)))).sub ((F.isSmooth_selfDualCurvature hA.1).memLoc _)
  set w : M → ImaginaryForm 4 := fun x => imaginaryPart (v x)
  have hw : F.imaginaryForms.IsSmooth w := isParallel_imaginaryPart.isSmooth hv
  have hbw : b =ᵐ[T.volume] fun x => toForm (w x) := by
    filter_upwards [hbv] with x hx
    rw [← toForm_imaginaryPart (hbu.re_eq_zero x), hx]
  have hcw := isConnection_toForm hw
  refine ⟨w, ?_, hbw, ?_⟩
  · simpa only [imaginaryPart_toForm] using isJet_imaginaryPart hcw (hJ.trans hbw)
  · obtain ⟨g, hg, -, h⟩ := (hbu.congr hbw hcw.2).isWeakGauge.exists_mem_gaugeGroup hA₀.1
      (hA.add hcw).1
    exact ⟨g, hg, h⟩

end FurtherProofs.Orbifold.QuaternionBundle
