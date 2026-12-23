/-
Pushing the planes of a Lipschitz one-form along a curve in its kernel.
-/
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.FurtherProofs.TautFoliation.LipschitzFoliation
import Canon.Lemmas.FurtherProofs.TautFoliation.Transitive.Cross
import Canon.Lemmas.FurtherProofs.TautFoliation.Transitive.Tube
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pushing along curves in the kernel

A curve in the kernel of a Lipschitz one-form `α` carries a one-form `β` that pushes the planes of
`α` at the beginning of the curve, and does not push them backwards outside a neighbourhood of its
end.

## Main results

* `FurtherProofs.TautFoliation.IsLegendrianStep.eq_or_exists_isLipschitzAt`: the form `β`.
-/

open Set Filter Metric Module MeasureTheory
open scoped Manifold ContDiff Topology
open GaugeAnalysis.ContactExistence (Space3 frame)
open Manifold (formInChartB)
open Manifold.LocalCohomology (chartForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.TautFoliation

/-- A function that is continuously differentiable on the unit interval extends to the line. -/
theorem exists_forall_hasDerivAt_eqOn {ζ ζ' : ℝ → ℝ}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ζ (ζ' t) (Icc 0 1) t)
    (hc : ContinuousOn ζ' (Icc 0 1)) :
    ∃ ξ ξ' : ℝ → ℝ, Continuous ξ' ∧ (∀ t, HasDerivAt ξ (ξ' t) t) ∧ EqOn ξ ζ (Icc 0 1) ∧
      EqOn ξ' ζ' (Icc 0 1) := by
  set ξ' : ℝ → ℝ := IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict ζ')
  have h1 : Continuous ξ' := continuous_IccExtend_iff.2 hc.domRestrict
  have h2 : EqOn ξ' ζ' (Icc 0 1) := fun t ht => IccExtend_of_mem _ _ ht
  refine ⟨fun t => ζ 0 + ∫ s in (0 : ℝ)..t, ξ' s, ξ', h1, fun t =>
    (h1.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _, fun t ht => ?_, h2⟩
  beta_reduce
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 (f := ζ)
    (fun s hs => ((h s ⟨hs.1, hs.2.trans ht.2⟩).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2))) (fun s hs => ?_) (h1.intervalIntegrable _ _), add_sub_cancel]
  have hs' : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, hs.2.trans_le ht.2⟩
  rw [h2 ⟨hs'.1.le, hs'.2.le⟩]
  exact (h s ⟨hs'.1.le, hs'.2.le⟩).hasDerivAt (Icc_mem_nhds hs'.1 hs'.2)

/-- A continuous function without zeros on an interval has one sign. -/
theorem exists_mul_self_eq_one_forall_pos {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1))
    (h : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0) :
    ∃ σ : ℝ, σ * σ = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, 0 < σ * g t := by
  have h1 := isPreconnected_Icc.image g hg
  have h2 : g '' Icc 0 1 ⊆ Iio 0 ∪ Ioi 0 := image_subset_iff.2 fun t ht => (h t ht).lt_or_gt
  rcases h1.subset_or_subset isOpen_Iio isOpen_Ioi
    (disjoint_left.2 fun t h1 h2 => lt_asymm (mem_Iio.1 h1) (mem_Ioi.1 h2)) h2 with h3 | h3
  · exact ⟨-1, by norm_num, fun t ht => by
      have := mem_Iio.1 (h3 (mem_image_of_mem g ht))
      linarith⟩
  · exact ⟨1, by norm_num, fun t ht => by
      have := mem_Ioi.1 (h3 (mem_image_of_mem g ht))
      linarith⟩

/-- Two independent vectors belong to a basis with a given orientation. -/
theorem exists_basis_orientation {e n : Space3} (h : LinearIndependent ℝ ![e, n])
    (w : Orientation ℝ Space3 (Fin (finrank ℝ Space3))) :
    ∃ b : Basis (Fin 3) ℝ Space3, b 0 = e ∧ b 2 = n ∧
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = w := by
  obtain ⟨m, hm⟩ := exists_linearIndependent_cons_of_lt_finrank h
    (by rw [finrank_euclideanSpace_fin]; norm_num)
  have hcard : Fintype.card (Fin 3) = finrank ℝ Space3 := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let b : Basis (Fin 3) ℝ Space3 :=
    (basisOfLinearIndependentOfCardEqFinrank hm hcard).reindex (Equiv.swap 0 1)
  have hb0 : b 0 = e := by simp [b]
  have hb2 : b 2 = n := by
    rw [Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank, Equiv.symm_swap,
      Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    rfl
  rcases (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation_eq_or_eq_neg w
    with hw | hw
  · exact ⟨b, hb0, hb2, hw.symm⟩
  · refine ⟨b.unitsSMul (Function.update 1 1 (-1)), ?_, ?_, ?_⟩
    · rw [Basis.unitsSMul_apply, Function.update_of_ne (by decide), Pi.one_apply, one_smul, hb0]
    · rw [Basis.unitsSMul_apply, Function.update_of_ne (by decide), Pi.one_apply, one_smul, hb2]
    · rw [Basis.orientation_reindex, Basis.orientation_neg_single, Orientation.reindex_neg,
        ← Basis.orientation_reindex, hw]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The set of the points where a chart carries the orientation to `w`. -/
theorem isOpen_setOf_preservesAt (o : Manifold.Orientation (𝓡 3) M) (c : M)
    (w : Orientation ℝ Space3 (Fin (finrank ℝ Space3))) :
    IsOpen {z | z ∈ (extChartAt (𝓡 3) c).target ∧ o.PreservesAt
      (Manifold.Orientation.ofModel (𝓡 3) w) (extChartAt (𝓡 3) c)
        ((extChartAt (𝓡 3) c).symm z)} := by
  refine isOpen_iff_mem_nhds.2 fun z ⟨hz, h⟩ => ?_
  have h1 := (extChartAt (𝓡 3) c).map_target hz
  rw [extChartAt_source] at h1
  filter_upwards [(isOpen_extChartAt_target c).mem_nhds hz,
    (continuousAt_extChartAt_symm'' hz).eventually (h.eventually
      (contMDiffAt_extChartAt' h1))] with z' h2 h3 using ⟨h2, h3⟩

/-- On a connected part of a chart the orientation is constant. -/
theorem exists_forall_preservesAt (o : Manifold.Orientation (𝓡 3) M) {c : M} {C : Set Space3}
    (hC : IsPreconnected C) (hCt : C ⊆ (extChartAt (𝓡 3) c).target) :
    ∃ w : Orientation ℝ Space3 (Fin (finrank ℝ Space3)), ∀ z ∈ C, o.PreservesAt
      (Manifold.Orientation.ofModel (𝓡 3) w) (extChartAt (𝓡 3) c)
        ((extChartAt (𝓡 3) c).symm z) := by
  let w := (Module.finBasis ℝ Space3).orientation
  have h : C ⊆ {z | z ∈ (extChartAt (𝓡 3) c).target ∧ o.PreservesAt
      (Manifold.Orientation.ofModel (𝓡 3) w) (extChartAt (𝓡 3) c)
        ((extChartAt (𝓡 3) c).symm z)} ∪ {z | z ∈ (extChartAt (𝓡 3) c).target ∧ o.PreservesAt
      (Manifold.Orientation.ofModel (𝓡 3) (-w)) (extChartAt (𝓡 3) c)
        ((extChartAt (𝓡 3) c).symm z)} := fun z hz => by
    refine (Manifold.Orientation.preservesAt_or_neg o (Manifold.Orientation.ofModel (𝓡 3) w)
      (isInvertible_mfderiv_extChartAt (I := 𝓡 3)
        ((extChartAt (𝓡 3) c).map_target (hCt hz))).bijective).imp (fun h => ⟨hCt hz, h⟩)
          fun h => ⟨hCt hz, ?_⟩
    rwa [← Manifold.Orientation.neg_ofModel]
  rcases hC.subset_or_subset (isOpen_setOf_preservesAt o c w) (isOpen_setOf_preservesAt o c (-w))
    (disjoint_left.2 fun z h1 h2 => h1.2.not_neg (by
      rw [Manifold.Orientation.neg_ofModel]
      exact h2.2)) h with h | h
  · exact ⟨_, fun z hz => (h hz).2⟩
  · exact ⟨_, fun z hz => (h hz).2⟩

/-- The zero form is Lipschitz. -/
theorem isLipschitzAt_zero (x : M) :
    IsLipschitzAt (0 : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) x := by
  refine ⟨0, univ, univ_mem, ?_⟩
  rw [Manifold.formInChart_zero]
  exact (LipschitzWith.const 0).lipschitzOnWith

open Classical in
/-- A Lipschitz family with compact support in the image of a chart is the reading of a Lipschitz
form, which is zero elsewhere. -/
theorem exists_isLipschitzAt_formInChartB [T2Space M] {c : M}
    {θ : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} (hθ : ∀ z, ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K θ U)
    {C : Set Space3} (hC : IsCompact C) (hCt : C ⊆ (extChartAt (𝓡 3) c).target)
    (h0 : ∀ z ∉ C, θ z = 0) :
    ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, (∀ x, IsLipschitzAt β x) ∧
      (∀ z ∈ (extChartAt (𝓡 3) c).target, formInChartB (𝓡 3) c β z = θ z) ∧
      ∀ x ∉ (extChartAt (𝓡 3) c).symm '' C, ∀ᶠ y in 𝓝 x, β y = 0 := by
  set e := extChartAt (𝓡 3) c
  have hK : IsClosed (e.symm '' C) :=
    (hC.image_of_continuousOn ((continuousOn_extChartAt_symm c).mono hCt)).isClosed
  let β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ :=
    fun x => if x ∈ e.source then chartForm (𝓡 3) c θ x else 0
  have h1 : ∀ x ∉ e.symm '' C, ∀ᶠ y in 𝓝 x, β y = 0 := fun x hx => by
    filter_upwards [hK.isOpen_compl.mem_nhds hx] with y hy
    by_cases hs : y ∈ e.source
    · refine (if_pos hs).trans (ContinuousAlternatingMap.ext fun v => ?_)
      show θ (e y) _ = 0
      rw [h0 _ fun h => hy ⟨_, h, e.left_inv hs⟩]
      rfl
    · exact if_neg hs
  refine ⟨β, fun x => ?_, fun z hz => ?_, h1⟩
  · by_cases hs : x ∈ e.source
    · exact (isLipschitzAt_chartForm hs (hθ _)).congr (eventually_of_mem
        ((isOpen_extChartAt_source c).mem_nhds hs) fun y hy => if_pos hy)
    · refine (isLipschitzAt_zero x).congr (h1 x ?_)
      rintro ⟨z, hz, rfl⟩
      exact hs (e.map_target (hCt hz))
  · rw [← Manifold.LocalCohomology.formInChartB_chartForm c θ hz]
    exact congrArg (fun p => ContinuousAlternatingMap.compContinuousLinearMap p _)
      (if_pos (e.map_target hz))

/-- Where `β` vanishes the cross term does. -/
theorem hasNonnegCrossAt_of_eventually_eq_zero {x : M}
    {β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} (h : ∀ᶠ y in 𝓝 x, β y = 0) :
    HasNonnegCrossAt o α β x := by
  intro b _
  have h1 := formInChartB_eventuallyEq (η' := 0) h
  filter_upwards [h1.eventuallyEq_nhds.filter_mono inf_le_left] with z hz
  obtain ⟨Q, hQ⟩ := exists_forall_wedgeOneAt_extDeriv_eq (frame b)
  rw [crossInChart, hz.extDeriv_eq, hz.self_of_nhds, Manifold.formInChart_zero]
  refine (add_le_add (hQ _ _ _).ge (hQ _ _ _).ge).trans' (ge_of_eq ?_)
  simp

/-- The one-forms on Euclidean space, as linear functions. -/
def toLinear : (Space3 [⋀^Fin 1]→L[ℝ] ℝ) ≃L[ℝ] (Space3 →L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := Space3) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv

theorem toLinear_apply (p : Space3 [⋀^Fin 1]→L[ℝ] ℝ) (v : Space3) : toLinear p v = p ![v] := by
  refine congrArg p (funext fun i => ?_)
  rw [Subsingleton.elim i 0]
  rfl

/-- The cross term of a one-form `a` and a multiple `f l` of a linear form. -/
theorem cross_smul_toLinear_symm {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {f : Space3 → ℝ}
    {z : Space3} (hf : DifferentiableAt ℝ f z) {l : Space3 →L[ℝ] ℝ} {e m n : Space3} (he : l e = 0)
    (hm : l m = 1) (hn : l n = 0) :
    Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (a z)
        (extDeriv (fun w => f w • toLinear.symm l) z) ![e, m, n] +
      Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) (f z • toLinear.symm l) (extDeriv a z)
        ![e, m, n] =
      toLinear (a z) n * fderiv ℝ f z e - toLinear (a z) e * fderiv ℝ f z n -
        f z * (fderiv ℝ (fun w => toLinear (a w)) z e n -
          fderiv ℝ (fun w => toLinear (a w)) z n e) := by
  have h0 : ∀ v, toLinear.symm l ![v] = l v := fun v => by
    rw [← toLinear_apply, toLinear.apply_symm_apply]
  have h1 : ∀ u v, extDeriv (fun w => f w • toLinear.symm l) z ![u, v] =
      fderiv ℝ f z u * l v - fderiv ℝ f z v * l u := fun u v => by
    rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ,
      (hf.hasFDerivAt.smul_const (toLinear.symm l)).fderiv, ← h0, ← h0]
    rfl
  have h2 : ∀ u v, extDeriv a z ![u, v] = fderiv ℝ (fun w => toLinear (a w)) z u v -
      fderiv ℝ (fun w => toLinear (a w)) z v u := fun u v => by
    rw [← extDerivWithin_univ, Manifold.extDerivWithin_apply_pair, fderivWithin_univ,
      show (fun w => toLinear (a w)) = toLinear ∘ a from rfl, toLinear.comp_fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, toLinear_apply]
  have h3 : ∀ (p : Space3 [⋀^Fin 1]→L[ℝ] ℝ) (q : Space3 [⋀^Fin 2]→L[ℝ] ℝ),
      Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) p q ![e, m, n] =
        p ![e] * q ![m, n] - p ![m] * q ![e, n] + p ![n] * q ![e, m] := fun p q =>
    ContinuousAlternatingMap.alternatizeUncurryFin_wedge_apply_two (E := Space3)
      (ContinuousLinearMap.mul ℝ ℝ) p q e m n
  rw [h3, h3, h1, h1, h1, h2, h2, h2]
  simp only [ContinuousAlternatingMap.smul_apply, h0, he, hm, hn, smul_eq_mul, toLinear_apply]
  ring

/-- A function with compact support in a chart that grows along the kernel of `α`, in the sense of
the inequality `h`, gives a form that pushes the planes of `α`. -/
theorem exists_isLipschitzAt_of_le [T2Space M] (hα : ∀ x, IsLipschitzAt α x) {c : M}
    {w : Orientation ℝ Space3 (Fin (finrank ℝ Space3))} {b : Basis (Fin 3) ℝ Space3}
    (hb : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = w)
    {f : Space3 → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (hfO : tsupport f ⊆ {z | z ∈ (extChartAt (𝓡 3) c).target ∧ o.PreservesAt
      (Manifold.Orientation.ofModel (𝓡 3) w) (extChartAt (𝓡 3) c) ((extChartAt (𝓡 3) c).symm z)})
    (hf0 : ∀ z, 0 ≤ f z) {W : Set Space3} (hW : IsOpen W)
    (h : ∀ z ∈ W, f z ≤
      toLinear (formInChartB (𝓡 3) c α z) (b 2) * fderiv ℝ f z (b 0) -
        toLinear (formInChartB (𝓡 3) c α z) (b 0) * fderiv ℝ f z (b 2) -
        f z * (fderiv ℝ (fun w => toLinear (formInChartB (𝓡 3) c α w)) z (b 0) (b 2) -
          fderiv ℝ (fun w => toLinear (formInChartB (𝓡 3) c α w)) z (b 2) (b 0))) :
    ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, (∀ x, IsLipschitzAt β x) ∧
      (∀ x ∈ (extChartAt (𝓡 3) c).source, extChartAt (𝓡 3) c x ∈ W →
        0 < f (extChartAt (𝓡 3) c x) → HasPositiveCrossAt o α β x) ∧
      ∀ x, (x ∈ (extChartAt (𝓡 3) c).source → extChartAt (𝓡 3) c x ∈ W) →
        HasNonnegCrossAt o α β x := by
  set l : Space3 →L[ℝ] ℝ := (b.coord 1).toContinuousLinearMap with hl
  set θ : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ := fun z => f z • toLinear.symm l with hθ
  have hθs : ContDiff ℝ 1 θ := hf.smul contDiff_const
  obtain ⟨β, hβ, hβθ, hβ0⟩ := exists_isLipschitzAt_formInChartB (c := c)
    (fun z => hθs.contDiffAt.exists_lipschitzOnWith) hfc (fun z hz => (hfO hz).1)
    (fun z hz => by simp only [hθ, image_eq_zero_of_notMem_tsupport hz, zero_smul])
  have hc : ∀ z ∈ W, z ∈ (extChartAt (𝓡 3) c).target → f z ≤ crossInChart c α β z
      (frame (M := M) (x := c) (b.reindex (finCongr finrank_euclideanSpace_fin.symm))) := by
    intro z hz hzt
    have h1 : formInChartB (𝓡 3) c β =ᶠ[𝓝 z] θ :=
      eventually_of_mem ((isOpen_extChartAt_target c).mem_nhds hzt) hβθ
    have h2 : frame (M := M) (x := c) (b.reindex (finCongr finrank_euclideanSpace_fin.symm)) =
        ![b 0, b 1, b 2] := by
      funext i
      refine (b.reindex_apply _ _).trans ?_
      rw [Equiv.symm_apply_apply]
      fin_cases i <;> rfl
    rw [crossInChart, h1.extDeriv_eq, h1.self_of_nhds, h2]
    refine (h z hz).trans_eq
      (cross_smul_toLinear_symm (hf.differentiable (by simp) z) ?_ ?_ ?_).symm <;> simp [hl]
  have he : ∀ x ∈ (extChartAt (𝓡 3) c).source, extChartAt (𝓡 3) c x ∈ W →
      ∀ᶠ z in 𝓝 (extChartAt (𝓡 3) c x), f z ≤ crossInChart c α β z
        (frame (M := M) (x := c) (b.reindex (finCongr finrank_euclideanSpace_fin.symm))) :=
    fun x hx hxW => by
      filter_upwards [(isOpen_extChartAt_target c).mem_nhds ((extChartAt (𝓡 3) c).map_source hx),
        hW.mem_nhds hxW] with z h1 h2 using hc z h2 h1
  have ho : ∀ x ∈ (extChartAt (𝓡 3) c).source, extChartAt (𝓡 3) c x ∈ tsupport f →
      o.PreservesAt (Manifold.Orientation.ofModel (𝓡 3) w) (extChartAt (𝓡 3) c) x :=
    fun x hx hxf => by
      have := (hfO hxf).2
      rwa [(extChartAt (𝓡 3) c).left_inv hx] at this
  refine ⟨β, hβ, fun x hx hxW hxf => ?_, fun x hxW => ?_⟩
  · refine hasPositiveCrossAt_of_chart hx (ho x hx (subset_tsupport f hxf.ne')) (hα x) (hβ x) hb
      (half_pos hxf) (Eventually.filter_mono inf_le_left ?_)
    filter_upwards [he x hx hxW, hf.continuous.continuousAt.eventually
      (lt_mem_nhds (half_lt_self hxf))] with z h1 h2 using h2.le.trans h1
  · by_cases hx : x ∈ (extChartAt (𝓡 3) c).symm '' tsupport f
    · obtain ⟨z, hz, rfl⟩ := hx
      have hx := (extChartAt (𝓡 3) c).map_target (hfO hz).1
      refine hasNonnegCrossAt_of_chart hx (hfO hz).2 (hα _) (hβ _) hb
        (Eventually.filter_mono inf_le_left ?_)
      filter_upwards [he _ hx (hxW hx)] with z h1 using (hf0 z).trans h1
    · exact hasNonnegCrossAt_of_eventually_eq_zero (hβ0 x hx)

/-- The readings of a Lipschitz form are locally Lipschitz. -/
theorem locallyLipschitzOn_toLinear (hα : ∀ x, IsLipschitzAt α x) (c : M) :
    LocallyLipschitzOn (extChartAt (𝓡 3) c).target
      fun z => toLinear (formInChartB (𝓡 3) c α z) := by
  intro z hz
  obtain ⟨K, U, hU, hK⟩ := (hα ((extChartAt (𝓡 3) c).symm z)).exists_lipschitzOnWith
    ((extChartAt (𝓡 3) c).map_target hz)
  rw [(extChartAt (𝓡 3) c).right_inv hz] at hU
  exact ⟨_, U, mem_nhdsWithin_of_mem_nhds hU, toLinear.lipschitz.comp_lipschitzOnWith hK⟩

/-- A curve in the kernel of `α` in a chart carries a form that pushes the planes of `α` at its
beginning, and does not push them backwards away from its end. -/
theorem exists_isLipschitzAt_of_curve [T2Space M] (o : Manifold.Orientation (𝓡 3) M)
    (hα : ∀ x, IsLipschitzAt α x) {c : M} {z₀ e n : Space3} (hen : LinearIndependent ℝ ![e, n])
    {ζ ζ' : ℝ → ℝ} (hζ : ∀ t, HasDerivAt ζ (ζ' t) t) (hζ' : Continuous ζ')
    (hκ : ∀ t ∈ Icc (0 : ℝ) 1, z₀ + t • e + ζ t • n ∈ (extChartAt (𝓡 3) c).target ∧
      0 < toLinear (formInChartB (𝓡 3) c α (z₀ + t • e + ζ t • n)) n ∧
      toLinear (formInChartB (𝓡 3) c α (z₀ + t • e + ζ t • n)) (e + ζ' t • n) = 0)
    (hne : z₀ + ζ 0 • n ≠ z₀ + e + ζ 1 • n) {U : Set M}
    (hU : U ∈ 𝓝 ((extChartAt (𝓡 3) c).symm (z₀ + e + ζ 1 • n))) :
    ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, (∀ x, IsLipschitzAt β x) ∧
      HasPositiveCrossAt o α β ((extChartAt (𝓡 3) c).symm (z₀ + ζ 0 • n)) ∧
      ∀ x ∉ U, HasNonnegCrossAt o α β x := by
  have hζc : Continuous ζ := continuous_iff_continuousAt.2 fun t => (hζ t).continuousAt
  have h0 : z₀ + ζ 0 • n ∈ (extChartAt (𝓡 3) c).target := by
    simpa using (hκ 0 ⟨le_rfl, zero_le_one⟩).1
  have h1 : z₀ + e + ζ 1 • n ∈ (extChartAt (𝓡 3) c).target := by
    simpa using (hκ 1 ⟨zero_le_one, le_rfl⟩).1
  obtain ⟨w, hw⟩ := exists_forall_preservesAt o (isPreconnected_Icc.image
    (fun t : ℝ => z₀ + t • e + ζ t • n) (by fun_prop)) (image_subset_iff.2 fun t ht => (hκ t ht).1)
  obtain ⟨b, rfl, rfl, hb⟩ := exists_basis_orientation hen w
  -- the exit
  obtain ⟨η, hη, hηU⟩ : ∃ η > 0, ∀ z ∈ ball (z₀ + b 0 + ζ 1 • b 2) η,
      (extChartAt (𝓡 3) c).symm z ∈ U ∧ z ≠ z₀ + ζ 0 • b 2 := by
    refine Metric.eventually_nhds_iff_ball.1 (((continuousAt_extChartAt_symm'' h1).eventually
      hU).and (isOpen_ne.mem_nhds hne.symm))
  obtain ⟨f, hf, hfc, hfO, hf0, hfp, hfl⟩ := exists_tube (isOpen_setOf_preservesAt o c w)
    ((locallyLipschitzOn_toLinear hα c).mono fun z hz => hz.1) b hζ hζ'
    (fun t ht => ⟨⟨(hκ t ht).1, hw _ (mem_image_of_mem _ ht)⟩, (hκ t ht).2⟩) (half_pos hη)
  obtain ⟨β, hβ, hβp, hβn⟩ := exists_isLipschitzAt_of_le hα hb hf hfc hfO hf0
    (isClosed_closedBall (x := z₀ + b 0 + ζ 1 • b 2) (ε := η / 2)).isOpen_compl
    (fun z hz => hfl z fun h => hz (ball_subset_closedBall h))
  have hB : closedBall (z₀ + b 0 + ζ 1 • b 2) (η / 2) ⊆ ball (z₀ + b 0 + ζ 1 • b 2) η :=
    closedBall_subset_ball (half_lt_self hη)
  refine ⟨β, hβ, hβp _ ((extChartAt (𝓡 3) c).map_target h0) ?_ ?_, fun x hx => hβn x fun hxs hxB =>
    hx ?_⟩
  · rw [(extChartAt (𝓡 3) c).right_inv h0]
    exact fun h => (hηU _ (hB h)).2 rfl
  · rwa [(extChartAt (𝓡 3) c).right_inv h0]
  · have := (hηU _ (hB hxB)).1
    rwa [(extChartAt (𝓡 3) c).left_inv hxs] at this

/-- **Pushing along the kernel.**  If a curve in the kernel of `α` joins `x` to another point `y`,
then some form pushes the planes of `α` at `x`, and does not push them backwards away from `y`. -/
theorem IsLegendrianStep.eq_or_exists_isLipschitzAt [T2Space M] {x y : M}
    (h : IsLegendrianStep α x y) (o : Manifold.Orientation (𝓡 3) M) (hα : ∀ x, IsLipschitzAt α x)
    {U : Set M} (hU : U ∈ 𝓝 y) :
    x = y ∨ ∃ β : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, (∀ x, IsLipschitzAt β x) ∧
      HasPositiveCrossAt o α β x ∧ ∀ z ∉ U, HasNonnegCrossAt o α β z := by
  refine or_iff_not_imp_left.2 fun hxy => ?_
  obtain ⟨c, n, e, ζ, ζ', hx, hy, hζ0, hye, hκ⟩ := h
  set φ := extChartAt (𝓡 3) c with hφ
  have hζ : ContinuousOn ζ (Icc 0 1) := fun t ht => (hκ t ht).1.continuousWithinAt
  have hκc : ContinuousOn (fun t => φ x + t • e + ζ t • n) (Icc 0 1) := by fun_prop
  have hv (z v : Space3) : formInChartB (𝓡 3) c α z (fun _ => v) =
      toLinear (formInChartB (𝓡 3) c α z) v := by
    rw [toLinear_apply]
    exact congrArg _ (funext fun i => by rw [Subsingleton.elim i 0]; rfl)
  simp only [hv] at hκ
  have ha (v : Space3) : ContinuousOn (fun t =>
      toLinear (formInChartB (𝓡 3) c α (φ x + t • e + ζ t • n)) v) (Icc 0 1) :=
    ((locallyLipschitzOn_toLinear hα c).continuousOn.comp hκc fun t ht => (hκ t ht).2.1).clm_apply
      continuousOn_const
  have hζ' : ContinuousOn ζ' (Icc 0 1) := by
    refine ((ha e).neg.div (ha n) fun t ht => (hκ t ht).2.2.1).congr fun t ht => ?_
    have h1 := (hκ t ht).2.2.2
    rw [map_add, map_smul, smul_eq_mul] at h1
    exact eq_div_of_mul_eq (hκ t ht).2.2.1 (eq_neg_of_add_eq_zero_right h1)
  obtain ⟨σ, hσ, hσn⟩ := exists_mul_self_eq_one_forall_pos (ha n) fun t ht => (hκ t ht).2.2.1
  obtain ⟨ξ, ξ', hξ', hξ, hξζ, hξζ'⟩ := exists_forall_hasDerivAt_eqOn (fun t ht => (hκ t ht).1) hζ'
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hs (t : ℝ) : (σ * t) • σ • n = t • n := by
    rw [smul_smul, mul_right_comm, hσ, one_mul]
  have hy' : φ x + e + (σ * ξ 1) • σ • n = φ y := by rw [hs, hξζ h1, hye]
  have hx' : φ x + (σ * ξ 0) • σ • n = φ x := by rw [hs, hξζ h0, hζ0, zero_smul, add_zero]
  have hlin : LinearIndependent ℝ ![e, σ • n] := by
    have hn : σ • n ≠ 0 := fun h => by
      have := hσn 0 h0
      rw [← smul_eq_mul, ← map_smul, h, map_zero] at this
      exact this.false
    refine LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' hn).2 fun s he => ?_)
    have h2 : ∀ t ∈ Icc (0 : ℝ) 1, ξ' t = -(s * σ) := fun t ht => by
      have h3 := (hκ t ht).2.2.2
      rw [show e + ζ' t • n = (s * σ + ζ' t) • n by rw [← he, smul_smul, ← add_smul], map_smul,
        smul_eq_mul] at h3
      rw [hξζ' ht]
      exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.1 h3).resolve_right (hκ t ht).2.2.1)
    have h3 := constant_of_has_deriv_right_zero (f := fun t => ξ t + s * σ * t) (a := 0) (b := 1)
      (fun t _ => ((hξ t).continuousAt.add (by fun_prop)).continuousWithinAt) (fun t ht => by
        have := (hξ t).add ((hasDerivAt_id t).const_mul (s * σ))
        rw [h2 t ⟨ht.1, ht.2.le⟩, mul_one, neg_add_cancel] at this
        exact this.hasDerivWithinAt) 1 h1
    rw [hξζ h0, hξζ h1, hζ0, mul_one, mul_zero, add_zero] at h3
    refine hxy (φ.injOn hx hy ?_)
    rw [hye, ← he, smul_smul, eq_neg_of_add_eq_zero_left h3, add_assoc, ← add_smul, add_neg_cancel,
      zero_smul, add_zero]
  have := exists_isLipschitzAt_of_curve o hα (c := c) (z₀ := φ x) hlin
    (fun t => (hξ t).const_mul σ) (continuous_const.mul hξ') (fun t ht => ?_) ?_
    (U := U) ?_
  · rwa [hx', φ.left_inv hx] at this
  · rw [hs, hs, hξζ ht, hξζ' ht, map_smul, smul_eq_mul]
    exact ⟨(hκ t ht).2.1, hσn t ht, (hκ t ht).2.2.2⟩
  · rw [hx', hy']
    exact fun h => hxy (φ.injOn hx hy h)
  · rwa [hy', φ.left_inv hy]

end FurtherProofs.TautFoliation
