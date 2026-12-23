/-
Obstructions have no part in the direction of the gauge group.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Obstructions
import Canon.Lemmas.FurtherProofs.Orbifold.SecondOrder.CylinderSections
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.ClassGap
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.EndGap
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Ends

/-!
# Obstructions are self-dual forms

The values of the linearised equation of anti-self-duality with gauge fixing are pairs of a section
and a self-dual form.  At a solution over a connected cylinder the section of an obstruction is
covariantly constant and square integrable, so it is zero.

## Main results

* `FurtherProofs.Orbifold.Perturbation.IsObstruction.apply_zero_eq_zero`: the section vanishes.
* `FurtherProofs.Orbifold.SliceTerm.IsSolutionOn.apply_zero_eq_zero`: the cylinder.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (imaginaryPart toForm toForm_imaginaryPart)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]

/-- **Obstructions have no part in the direction of the gauge group** at bounded solutions, if all
components have infinite volume. -/
theorem Perturbation.IsObstruction.apply_zero_eq_zero {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] [T2Space M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {P : Perturbation F} {A ψ : M → FormSpace} (hψ : P.IsObstruction A ψ)
    (hA : F.IsSolution P.toFun A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) {τ : M → ℝ} (hτ : T.IsExhaustion τ) {R : ℝ}
    (hR : F.imaginaryValues.IsCurvatureBound R)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → T.volume U = ⊤) (x : M) : ψ x 0 = 0 := by
  have h0 (x : M) : toForm (imaginaryPart (ψ x)) = ψ x := toForm_imaginaryPart (hψ.re_eq_zero x)
  have hq : MemLp (fun x => imaginaryPart (ψ x)) 2 T.volume := imaginaryPart.comp_memLp' hψ.memLp
  have h1 : ∀ᵐ x ∂T.volume, toForm (hq.toLp _ x) = ψ x :=
    hq.coeFn_toLp.mono fun x hx => (congrArg toForm hx).trans (h0 x)
  have h2 := hA.ae_apply_zero_eq_zero hb hC hτ hR (p := hq.toLp _)
    (hψ.inner_sliceDeriv_eq_zero hA.isConnection hb hC h1) hM
  have h3 : F.IsSmooth fun x => ψ x 0 := F.isParallel_values_proj.isSmooth hψ.isSmooth
  have h4 : (fun x => ‖ψ x 0‖) =ᵐ[T.volume] fun _ => 0 := by
    filter_upwards [h1, h2] with x h4 h5
    rw [← h4, h5, norm_zero]
  exact norm_eq_zero.1 (congrFun ((h3.continuous_norm.ae_eq_iff_eq _ continuous_const).1 h4) x)

variable {N : Type} [TopologicalSpace N] [OrbifoldSpace I N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {A ψ : ℝ × N → FormSpace}

/-- **Obstructions have no part in the direction of the gauge group** over a connected cylinder. -/
theorem SliceTerm.IsSolutionOn.apply_zero_eq_zero [ConnectedSpace N] (hA : S.IsSolutionOn univ A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hψ : S.line.IsObstruction A ψ) (p : ℝ × N) : ψ p 0 = 0 := by
  obtain ⟨D, hD⟩ := T.exists_isSobolevPiece_cylinder
  obtain ⟨τ, hτ⟩ := T.exists_isEndSystem_cylinder
  obtain ⟨R, hR⟩ : ∃ R, F.cylinder.imaginaryValues.IsCurvatureBound R :=
    MetricBundle.exists_isCurvatureBound_of_translate fun c =>
      (F.toMetricBundle.isIdentification_translate c).values.restrict _ _
  have hs : F.cylinder.IsSolution S.line.toFun A := ⟨hA.isConnection, fun i p => by
    rw [line_toFun]
    exact hA.selfDualCurvature_add p.1 (mem_univ _) p.2 i⟩
  exact hψ.apply_zero_eq_zero hs hb (F.cylinder.imaginaryForms.isEmbedded hD) hτ.isExhaustion hR
    (fun U hU hne => by
      rw [hU.eq_univ hne, MetricFrame.volume_cylinder, ← univ_prod_univ, Measure.prod_prod,
        Real.volume_univ, ENNReal.top_mul (isOpen_univ.measure_pos T.volume univ_nonempty).ne']) p

end FurtherProofs.Orbifold
