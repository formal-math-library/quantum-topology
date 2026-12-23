/-
The cokernel of the linearised equation of anti-self-duality over a cylinder.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SmoothCokernel
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.SymmetricTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Good.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.PointIndex.FarOut
import Canon.Lemmas.FurtherProofs.Orbifold.Regularity.Derivative
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Equation
import Canon.Lemmas.FurtherProofs.Orbifold.UniqueContinuation.Products

/-!
# Obstructions and the cokernel

The square-integrable forms orthogonal to the range of the linearised equation over a cylinder are
smooth, so they are the obstructions.

## Main results

* `FurtherProofs.Orbifold.Perturbation.exists_isObstruction`: smooth forms orthogonal to the
  range over an orbifold are obstructions.
* `FurtherProofs.Orbifold.SliceTerm.exists_isObstruction`: the case of a cylinder.
* `FurtherProofs.Orbifold.Perturbation.IsObstruction.inner_sliceDeriv_eq_zero`: obstructions are
  orthogonal to the range.
* `FurtherProofs.Orbifold.SliceTerm.IsRegularWith.surjective_sliceDeriv`: without obstructions the
  linearised equation is onto.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (ImaginaryForm imaginaryPart imaginarySymbol_zero
  isDiracSymbol_imaginarySymbol re_toForm timeSlice toForm toForm_imaginaryPart)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

open QuaternionBundle (isConnection_toForm isParallel_toForm_values
  isParallelSymbol_imaginarySymbol)

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M]

/-- **Smoothness is local.**  A section is smooth if on each compact set it is almost everywhere
equal to a smooth one. -/
theorem MetricBundle.exists_isSmooth_of_forall_isCompact {n : ℕ} {T : MetricFrame I M n}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : MetricBundle T V} {f : M → V}
    (h : ∀ K, IsCompact K → ∃ w, F.IsSmooth w ∧ ∀ᵐ x ∂T.volume, x ∈ K → w x = f x) :
    ∃ w, F.IsSmooth w ∧ f =ᵐ[T.volume] w :=
  exists_isSmooth_of_forall_memLoc fun m k θ hθ hθc => by
    obtain ⟨w, hw, hwf⟩ :=
      h _ (hθc.isCompact.image (continuous_proj.comp continuous_subtype_val))
    refine ((hw.memLoc m) k θ hθ hθc).congr_ae ?_
    filter_upwards [(T.cover.ae_gaugeFrame_iff k).2
      ((T.ae_volume_iff.1 hwf).mono fun x hx _ => hx)] with x hx
    by_cases h0 : x ∈ tsupport θ
    · rw [InstantonKnot.MetricBundle.read, InstantonKnot.MetricBundle.read, Function.comp_apply,
        hx (mem_image_of_mem _ h0), Function.comp_apply]
    · rw [image_eq_zero_of_notMem_tsupport h0, zero_smul, zero_smul]

/-- **Smooth forms orthogonal to the range** are obstructions. -/
theorem Perturbation.exists_isObstruction [T2Space M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {P : Perturbation F} {A : M → FormSpace} (hA : F.IsConnection A)
    (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0} (hC : F.imaginaryForms.IsEmbedded C)
    {p : Lp (ImaginaryForm 4) 2 T.volume}
    (hp : ∀ J, ⟪p, P.sliceDeriv hA hb hC 0 J⟫ = 0) (h : ∀ K, IsCompact K → ∃ w,
      F.imaginaryValues.IsSmooth w ∧ ∀ᵐ x ∂T.volume, x ∈ K → w x = p x) :
    ∃ ψ, P.IsObstruction A ψ ∧ ∀ᵐ x ∂T.volume, toForm (p x) = ψ x := by
  obtain ⟨w, hw, hpw⟩ := MetricBundle.exists_isSmooth_of_forall_isCompact h
  have h1 : ∀ᵐ x ∂T.volume, toForm (p x) = toForm (w x) := hpw.mono fun x hx => congrArg _ hx
  refine ⟨_, ⟨isParallel_toForm_values.isSmooth hw, fun _ => re_toForm _,
    (toForm.toContinuousLinearMap.comp_memLp' (Lp.memLp p)).ae_eq h1, fun {a} ha hac => ?_⟩, h1⟩
  obtain ⟨J, hJ⟩ := ha.isSmooth_imaginaryPart.exists_isJet (hac.comp_left (map_zero imaginaryPart))
  have h2 (x : M) : toForm (imaginaryPart (a x)) = a x := toForm_imaginaryPart (ha.2 x)
  rw [← hp J, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [P.toForm_sliceDeriv hA hb hC hJ, h1] with x h3 h4
  rw [← toForm.inner_map_map, h3, h4]
  simp only [h2]
  rfl

/-- **Obstructions are orthogonal to the range.** -/
theorem Perturbation.IsObstruction.inner_sliceDeriv_eq_zero [T2Space M] {T : MetricFrame I M 4}
    {F : QuaternionBundle T} {P : Perturbation F} {A ψ : M → FormSpace} (hψ : P.IsObstruction A ψ)
    (hA : F.IsConnection A) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
    (hC : F.imaginaryForms.IsEmbedded C) {p : Lp (ImaginaryForm 4) 2 T.volume}
    (hp : ∀ᵐ x ∂T.volume, toForm (p x) = ψ x) (J : F.imaginaryForms.jets) :
    ⟪p, P.sliceDeriv hA hb hC 0 J⟫ = 0 := by
  refine MetricBundle.jets_induction (P := fun J => ⟪p, P.sliceDeriv hA hb hC 0 J⟫ = 0)
    (isClosed_eq (by fun_prop) continuous_const) (fun J u hu hJ => ?_) J
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans (hψ.integral_eq_zero (isConnection_toForm hJ.isSmooth)
    (hu.comp_left (map_zero toForm)))
  filter_upwards [P.toForm_sliceDeriv hA hb hC hJ, hp] with x h1 h2
  rw [← toForm.inner_map_map, h1, h2]

end General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N]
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

/-- **The cokernel consists of obstructions.** -/
theorem exists_isObstruction [Nonempty N]
    (hp : ∀ J, ⟪p, S.line.sliceDeriv hA hb hC 0 J⟫ = 0) :
    ∃ ψ, S.line.IsObstruction A ψ ∧ ∀ᵐ x ∂T.cylinder.volume, toForm (p x) = ψ x := by
  refine Perturbation.exists_isObstruction hA hb hC hp fun K hK => ?_
  obtain ⟨r, hr⟩ := (hK.image continuous_fst).isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : ℝ) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  have hS : F.cylinder.DependsOn (fun x => {y | y.1 = x.1}) S.line.toFun := fun A B x _ _ h => by
    rw [line_toFun, line_toFun, show timeSlice A x.1 = timeSlice B x.1 from
      funext fun y => by simp only [timeSlice, h (x.1, y) rfl]]
  have hSc {χ : ℝ → ℝ} (hχ : T.cylinder.IsBoundedCutoff (univ.indicator fun x => χ x.1)) :=
    hS.valueDeriv_lpSmul hA hC hχ fun x y hy => by
      rw [indicator_univ, show y.1 = x.1 from hy]
  obtain ⟨hm, he⟩ := S.line.exists_sliceDeriv_eq hA hC hb
  obtain ⟨f, w, -, -, hw, hwp, -⟩ :=
    isParallelSymbol_imaginarySymbol.exists_isSmooth_indicator isDiracSymbol_imaginarySymbol
      T.isProduct_cylinder (fun x _ v => by simp [T.frameDeriv_fst, imaginarySymbol_zero]) hm
      hSc (fun K => by rw [← he]; exact hp K)
      (fun u hu => InstantonKnot.QuaternionBundle.isSmooth_imaginaryBracket
        (F := F.cylinder.onCover) (QuaternionBundle.isConnection_comp_proj_iff.2 hA) hu)
      isOpen_univ (subset_univ _)
      (fun m f hf => Perturbation.memLoc_valueDeriv hA hC hf)
      (fun {ψ} hψ hψ' hψc _ f g => by
        obtain ⟨-, h2, h3⟩ := T.isProduct_cylinder.contMDiff_indicator hψ' hψc (subset_univ _)
        exact S.isSymmetricOn_line.inner_valueDeriv hA hC hψ h2 (subset_univ _) f g)
      χ.contDiff χ.hasCompactSupport (subset_univ _)
  refine ⟨w, hw, hwp.mono fun x hx hxK => ?_⟩
  have h1 : x.1 ∈ Metric.closedBall 0 χ.rIn := Metric.closedBall_subset_closedBall
    ((le_abs_self r).trans (by simp [χ])) (hr (mem_image_of_mem _ hxK))
  rw [hx, indicator_of_mem (mem_univ _), χ.one_of_mem_closedBall h1, one_smul]

/-- **The linearised equation is onto** if it is Fredholm and there are no obstructions. -/
theorem IsRegularWith.surjective_sliceDeriv [Nonempty N] (h : S.IsRegularWith ∅ A)
    (h1 : (S.line.sliceDeriv hA hb hC 0).IsFredholm) :
    Function.Surjective (S.line.sliceDeriv hA hb hC 0) := by
  have := h1.isClosed_range.isComplete.completeSpace_coe
  refine LinearMap.range_eq_top.1 (Submodule.orthogonal_eq_bot_iff.1
    ((Submodule.eq_bot_iff _).2 fun p hp => ?_))
  obtain ⟨ψ, hψ, hpψ⟩ := exists_isObstruction hA hb hC (p := p) fun J => by
    rw [real_inner_comm]
    exact hp _ ⟨J, rfl⟩
  obtain rfl := h ψ hψ (by simp)
  refine Lp.ext ?_
  filter_upwards [hpψ, Lp.coeFn_zero (ImaginaryForm 4) 2 T.cylinder.volume] with x h3 h4
  rw [h4]
  exact toForm.injective (h3.trans (map_zero toForm).symm)

end SliceTerm

end FurtherProofs.Orbifold
