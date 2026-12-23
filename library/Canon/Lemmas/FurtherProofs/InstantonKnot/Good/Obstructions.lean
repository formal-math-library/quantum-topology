/-
The cokernel of the linearised equation of anti-self-duality over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SmoothCokernel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.SymmetricTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Basic
import Canon.Lemmas.FurtherProofs.InstantonKnot.PointIndex.FarOut
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Derivative
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Equation
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.Products

/-!
# Obstructions and the cokernel

The square-integrable forms orthogonal to the range of the linearised equation over a cylinder are
smooth, so they are the obstructions.

## Main results

* `FurtherProofs.InstantonKnot.SliceTerm.exists_isObstruction`: they are obstructions.
* `FurtherProofs.InstantonKnot.SliceTerm.inner_sliceDeriv_eq_zero`: obstructions are orthogonal to
  the range.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle (isConnection_toForm isParallel_toForm_values
  isParallelSymbol_imaginarySymbol isSmooth_imaginaryBracket)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [SecondCountableTopology N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}

namespace SliceTerm

variable (S : SliceTerm F)

/-- The products of the derivative with a form. -/
private theorem integral_inner_deriv_line {A a b : ℝ × N → FormSpace}
    (hA : F.cylinder.IsConnection A) (ha : F.cylinder.IsConnection a)
    (hb : F.cylinder.IsConnection b) (hbc : HasCompactSupport b) :
    ∫ p, ⟪S.line.deriv A a p, b p⟫ ∂T.cylinder.volume = ∫ t, ∫ y,
      ⟪S.deriv (timeSlice A t) (timeSlice a t) y, timeSlice b t y⟫ ∂T.volume := by
  have h1 := Perturbation.integrable_inner_deriv (P := S.line) hA ha hb hbc
  rw [MetricFrame.volume_cylinder] at h1 ⊢
  rw [integral_prod _ h1]
  simp only [line_deriv]
  exact integral_congr_ae (.of_forall fun t => integral_congr_ae (.of_forall fun y =>
    QuaternionBundle.End.inner_liftForm _ _))

/-- The derivatives of slice terms are symmetric. -/
theorem isSymmetricOn_line : S.line.IsSymmetricOn univ := fun A a b hA ha hb hac _ hbc _ => by
  have h (a : ℝ × N → FormSpace) (ha : F.cylinder.IsConnection a) (t : ℝ) :=
    ha.isConnectionPath_timeSlice.isConnection t
  simp only [real_inner_comm (S.line.deriv A b _)]
  rw [S.integral_inner_deriv_line hA ha hb hbc, S.integral_inner_deriv_line hA hb ha hac]
  exact integral_congr_ae (.of_forall fun t => (S.integral_inner_deriv (h A hA t) (h a ha t)
    (h b hb t)).trans (integral_congr_ae (.of_forall fun y => real_inner_comm _ _)))

variable {S} {A : ℝ × N → FormSpace} (hA : F.cylinder.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K)
  {C : ℝ≥0} (hC : F.cylinder.imaginaryForms.IsEmbedded C)
  {p : Lp (ImaginaryForm 4) 2 T.cylinder.volume}

include hA hb hC in
/-- Forms orthogonal to the range are of every Sobolev class. -/
private theorem memLoc_of_inner_sliceDeriv [Nonempty N]
    (hp : ∀ J, ⟪p, S.line.sliceDeriv hA hb hC 0 J⟫ = 0) (m : ℕ) :
    F.cylinder.imaginaryValues.MemLoc m p := fun k θ hθ hθc => by
  obtain ⟨r, hr⟩ := (hθc.isCompact.image (continuous_fst.comp continuous_subtype_val)).isBounded
    |>.subset_closedBall 0
  let χ : ContDiffBump (0 : ℝ) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  have hS : F.cylinder.DependsOn (fun x => {y | y.1 = x.1}) S.line.toFun := fun A B x _ _ h => by
    rw [line_toFun, line_toFun, show timeSlice A x.1 = timeSlice B x.1 from
      funext fun y => by simp only [timeSlice, h (x.1, y) rfl]]
  have hSc {χ : ℝ → ℝ} (hχ : IsBoundedCutoff T.cylinder.frame (univ.indicator fun x => χ x.1)) :=
    hS.valueDeriv_lpSmul hA hC hχ fun x y hy => by
      rw [indicator_univ, show y.1 = x.1 from hy]
  obtain ⟨hm, he⟩ := S.line.exists_sliceDeriv_eq hA hC hb
  obtain ⟨f, w, -, -, hw, hwp, -⟩ :=
    isParallelSymbol_imaginarySymbol.exists_isSmooth_indicator isDiracSymbol_imaginarySymbol
      T.isProduct_cylinder (fun x _ v => by simp [T.frameDeriv_fst, imaginarySymbol_zero]) hm
      hSc (fun K => by rw [← he]; exact hp K)
      (fun u hu => isSmooth_imaginaryBracket hA hu) isOpen_univ (subset_univ _)
      (fun m f hf => Perturbation.memLoc_valueDeriv hA hC hf)
      (fun {ψ} hψ hψ' hψc _ f g => by
        obtain ⟨-, h2, h3⟩ := T.isProduct_cylinder.contMDiff_indicator hψ' hψc (subset_univ _)
        exact S.isSymmetricOn_line.inner_valueDeriv hA hC hψ h2 (subset_univ _) f g)
      χ.contDiff χ.hasCompactSupport (subset_univ _)
  refine ((hw.memLoc m) k θ hθ hθc).congr_ae ?_
  filter_upwards [(T.cylinder.ae_gaugeFrame_iff k).2 (hwp.mono fun x hx _ => hx)] with x hx
  by_cases h0 : x ∈ tsupport θ
  · have h1 : x.1.1 ∈ Metric.closedBall 0 χ.rIn := Metric.closedBall_subset_closedBall
      ((le_abs_self r).trans (by simp [χ])) (hr (mem_image_of_mem _ h0))
    rw [indicator_of_mem (mem_univ _), χ.one_of_mem_closedBall h1, one_smul] at hx
    rw [MetricBundle.read, MetricBundle.read, hx]
  · rw [image_eq_zero_of_notMem_tsupport h0, zero_smul, zero_smul]

/-- **The cokernel consists of obstructions.** -/
theorem exists_isObstruction [Nonempty N]
    (hp : ∀ J, ⟪p, S.line.sliceDeriv hA hb hC 0 J⟫ = 0) :
    ∃ ψ, S.line.IsObstruction A ψ ∧ ∀ᵐ x ∂T.cylinder.volume, toForm (p x) = ψ x := by
  obtain ⟨w, hw, hpw⟩ := MetricBundle.exists_isSmooth_of_forall_memLoc fun m =>
    memLoc_of_inner_sliceDeriv hA hb hC hp m
  have h1 : ∀ᵐ x ∂T.cylinder.volume, toForm (p x) = toForm (w x) := hpw.mono fun x hx =>
    congrArg _ hx
  refine ⟨_, ⟨isParallel_toForm_values.isSmooth hw, fun _ => re_toForm _,
    (toForm.toContinuousLinearMap.comp_memLp' (Lp.memLp p)).ae_eq h1, fun {a} ha hac => ?_⟩, h1⟩
  obtain ⟨J, hJ⟩ := ha.isSmooth_imaginaryPart.exists_isJet (hac.comp_left (map_zero imaginaryPart))
  have h2 (x : ℝ × N) : toForm (imaginaryPart (a x)) = a x := toForm_imaginaryPart (ha.2 x)
  rw [← hp J, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [S.line.toForm_sliceDeriv hA hb hC hJ, h1] with x h3 h4
  rw [← toForm.inner_map_map, h3, h4]
  simp only [h2]
  rfl

/-- **Obstructions are orthogonal to the range.** -/
theorem inner_sliceDeriv_eq_zero {ψ : ℝ × N → FormSpace} (hψ : S.line.IsObstruction A ψ)
    (hp : ∀ᵐ x ∂T.cylinder.volume, toForm (p x) = ψ x) (J : F.cylinder.imaginaryForms.jets) :
    ⟪p, S.line.sliceDeriv hA hb hC 0 J⟫ = 0 := by
  refine MetricBundle.jets_induction (P := fun J => ⟪p, S.line.sliceDeriv hA hb hC 0 J⟫ = 0)
    (isClosed_eq (by fun_prop) continuous_const) (fun J u hu hJ => ?_) J
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans (hψ.integral_eq_zero (isConnection_toForm hJ.isSmooth)
    (hu.comp_left (map_zero toForm)))
  filter_upwards [S.line.toForm_sliceDeriv hA hb hC hJ, hp] with x h1 h2
  rw [← toForm.inner_map_map, h1, h2]

end SliceTerm

end FurtherProofs.InstantonKnot
