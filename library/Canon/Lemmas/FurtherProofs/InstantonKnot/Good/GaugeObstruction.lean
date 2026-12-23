/-
Obstructions have no part in the direction of the gauge group.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.GaugePart
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Obstructions
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.CylinderSections
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.ClassGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.EndGap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Ends

/-!
# Obstructions are self-dual forms

The values of the linearised equation of anti-self-duality with gauge fixing are pairs of a section
and a self-dual form.  At a solution over a connected cylinder the section of an obstruction is
covariantly constant and square integrable, so it is zero.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.IsSolutionOn.apply_zero_eq_zero`: the section vanishes.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.SliceTerm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T} {S : SliceTerm F}
  {A ψ : ℝ × N → FormSpace}

/-- **Obstructions have no part in the direction of the gauge group.** -/
theorem IsSolutionOn.apply_zero_eq_zero [ConnectedSpace N] (hA : S.IsSolutionOn univ A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) (hψ : S.line.IsObstruction A ψ) (p : ℝ × N) : ψ p 0 = 0 := by
  obtain ⟨D, hD⟩ := T.exists_isSobolevPiece_cylinder
  have hC := F.cylinder.imaginaryForms.isEmbedded hD
  obtain ⟨τ, hτ⟩ := T.exists_isEndSystem_cylinder
  obtain ⟨R, hR⟩ : ∃ R, F.cylinder.imaginaryValues.IsCurvatureBound R :=
    MetricBundle.exists_isCurvatureBound_of_translate fun c =>
      (F.toMetricBundle.isIdentification_translate c).values.restrict _ _
  have hs : F.cylinder.IsSolution S.line.toFun A := ⟨hA.isConnection, fun i p => by
    rw [line_toFun]
    exact hA.selfDualCurvature_add p.1 (mem_univ _) p.2 i⟩
  have h0 (x : ℝ × N) : toForm (imaginaryPart (ψ x)) = ψ x :=
    toForm_imaginaryPart (hψ.re_eq_zero x)
  have hq : MemLp (fun x => imaginaryPart (ψ x)) 2 T.cylinder.volume :=
    imaginaryPart.comp_memLp' hψ.memLp
  have h1 : ∀ᵐ x ∂T.cylinder.volume, toForm (hq.toLp _ x) = ψ x :=
    hq.coeFn_toLp.mono fun x hx => (congrArg toForm hx).trans (h0 x)
  have h2 := hs.ae_apply_zero_eq_zero hb hC hτ.isExhaustion hR (p := hq.toLp _)
    (inner_sliceDeriv_eq_zero hA.isConnection hb hC hψ h1) fun U hU hne =>
      have : Nonempty (T.cylinderEnd (bif true then 1 else -1) (by norm_num)).Slice :=
        ‹ConnectedSpace N›.toNonempty
      hτ.volume_eq_top hU (hτ.exists_lt_of_isClopen true 0 hU hne)
  have h3 : F.cylinder.IsSmooth fun x => ψ x 0 :=
    F.cylinder.isParallel_values_proj.isSmooth hψ.isSmooth
  have h4 : (fun x => ‖ψ x 0‖) =ᵐ[T.cylinder.volume] fun _ => 0 := by
    filter_upwards [h1, h2] with x h4 h5
    rw [← h4, h5, norm_zero]
  exact norm_eq_zero.1 (congrFun ((h3.continuous_norm.ae_eq_iff_eq _ continuous_const).1 h4) p)

end FurtherProofs.InstantonKnot.SliceTerm
