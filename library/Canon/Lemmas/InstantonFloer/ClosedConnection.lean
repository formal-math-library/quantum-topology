/-
Connections in a frame over a three-manifold: the values of smooth forms on the frame.
-/
import Canon.Lemmas.InstantonFloer.ClosedConnection.Basic
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Analysis.LinearEquationLine
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.Manifold.ClosedCurveVelocity
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.Manifold.MFDerivZero
import Canon.Lemmas.Manifold.WeakFrameBilinear
import Canon.Lemmas.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Connections in a frame: lemmas

* `Manifold.exists_isSmoothForm_apply_frame`: a one-form with smooth components in a smooth frame
  is smooth.
-/

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set MeasureTheory

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  NormedSpace.toModule DivisionSemiring.toSemiring NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
  SeminormedAddCommGroup.toIsTopologicalAddGroup
attribute [local instance 5000] NormedShortcuts.prod NormedShortcuts.pi NormedShortcuts.piLp
  NormedShortcuts.linear

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A one-form that is given by smooth components in a smooth frame is smooth: there is a smooth
one-form with these values on the fields of the frame. -/
theorem exists_isSmoothForm_apply_frame {ι : Type*} [Fintype ι] [DecidableEq ι]
    [FiniteDimensional ℝ E] {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {A : ι → M → V} (hA : ∀ a, ContMDiff I 𝓘(ℝ, V) ∞ (A a)) :
    ∃ η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V, IsSmoothForm I η ∧
      (∀ x a, η x ![e a x] = A a x) ∧
      ∀ x v, η x ![v] = ∑ a, he.coeff a x v • A a x := by
  let co : (x : M) → ι → E →L[ℝ] ℝ := fun x a =>
    LinearMap.toContinuousLinearMap (he.coeff a x : E →ₗ[ℝ] ℝ)
  let η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] V := fun x =>
    show E [⋀^Fin 1]→L[ℝ] V from ContinuousAlternatingMap.ofSubsingleton ℝ E V (0 : Fin 1)
      (∑ a, (co x a).smulRight (A a x))
  have hval : ∀ x v, η x ![v] = ∑ a, he.coeff a x v • A a x := fun x v => by
    change (∑ a, (co x a).smulRight (A a x) : E →L[ℝ] V) (show E from v) = _
    exact (_root_.sum_apply (Finset.univ : Finset ι) (fun a => (co x a).smulRight (A a x))
      (show E from v)).trans (Finset.sum_congr rfl fun a _ => rfl)
  refine ⟨η, fun x₀ => ?_, fun x a => ?_, hval⟩
  swap
  · rw [hval]
    refine (Finset.sum_eq_single a (fun b _ hb => ?_) (fun h => absurd (Finset.mem_univ a) h)).trans ?_
    all_goals
      rw [IsLocalFrameOn.coeff, dif_pos (mem_univ x),
        ← IsLocalFrameOn.toBasisAt_coe he (mem_univ x) a, Module.Basis.coord_apply,
        Module.Basis.repr_self, Finsupp.single_apply]
    · rw [if_neg (Ne.symm hb), zero_smul]
    · rw [if_pos rfl, one_smul]
  -- the coefficients of a vector given in the chart at `x₀`
  set t := trivializationAt E (TangentSpace I) x₀ with ht
  let B : M → (ι → ℝ) →L[ℝ] E := fun y =>
    ∑ j : ι, (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).smulRight (t ⟨y, e j y⟩).2
  have hB : ∀ y ∈ (chartAt H x₀).source, ∀ w : E,
      B y (fun a => he.coeff a y w) = tangentCoordChange I y x₀ y w := fun y hy w => by
    simp only [B, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    conv_rhs => rw [show w = ∑ a, he.coeff a y w • e a y from by
      conv_lhs => rw [← (he.toBasisAt (mem_univ y)).sum_repr w]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [IsLocalFrameOn.coeff, dif_pos (mem_univ _), IsLocalFrameOn.toBasisAt_coe]
      rfl]
    refine Eq.trans ?_ (map_sum (tangentCoordChange I y x₀ y)
      (fun a => (show E from he.coeff a y w • e a y)) Finset.univ).symm
    exact Finset.sum_congr rfl fun j _ => ((tangentCoordChange I y x₀ y).map_smul _ _).symm
  have hBc : ∀ y ∈ (chartAt H x₀).source, ContMDiffAt I 𝓘(ℝ, (ι → ℝ) →L[ℝ] E) ∞ B y ∧
      ∃ L : (ι → ℝ) ≃L[ℝ] E, B y = (L : (ι → ℝ) →L[ℝ] E) := by
    intro y hy
    have hyb : y ∈ t.baseSet := hy
    refine ⟨contMDiffAt_finsetSum fun j _ => ?_, ?_⟩
    · exact (ContinuousLinearMap.smulRightL ℝ (ι → ℝ) E
        (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ)).contMDiff.contMDiffAt.comp y
          ((t.contMDiffAt_section_iff (x₀ := y) hyb).1 (he.contMDiffAt isOpen_univ (mem_univ y) j))
    · refine ⟨(((he.toBasisAt (mem_univ y)).equivFun.symm).trans
        (t.continuousLinearEquivAt ℝ y hyb).toLinearEquiv).toContinuousLinearEquiv, ?_⟩
      ext c
      show (∑ j : ι, (ContinuousLinearMap.proj j : (ι → ℝ) →L[ℝ] ℝ).smulRight (t ⟨y, e j y⟩).2) c =
        (t.continuousLinearEquivAt ℝ y hyb) ((he.toBasisAt (mem_univ y)).equivFun.symm c)
      rw [Module.Basis.equivFun_symm_apply, map_sum, _root_.sum_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, IsLocalFrameOn.toBasisAt_coe]
      rfl
  let Φ : E → E [⋀^Fin 1]→L[ℝ] V := fun z =>
    ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V) (0 : Fin 1)
      (∑ a, ((ContinuousLinearMap.proj a : (ι → ℝ) →L[ℝ] ℝ).comp
        (ContinuousLinearMap.inverse (B ((extChartAt I x₀).symm z)))).smulRight
          (A a ((extChartAt I x₀).symm z)))
  have hmem : ∀ {z : E}, z ∈ (extChartAt I x₀).target →
      (extChartAt I x₀).symm z ∈ (chartAt H x₀).source := fun hz => by
    have h := (extChartAt I x₀).map_target hz
    rwa [extChartAt_source] at h
  have hΦ : ContDiffOn ℝ ∞ Φ (extChartAt I x₀).target := by
    rw [← contMDiffOn_iff_contDiffOn]
    intro z hz
    obtain ⟨hc, L, hL⟩ := hBc _ (hmem hz)
    have hs := contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀ z hz
    have hinv : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] (ι → ℝ)) ∞
        (fun y => ContinuousLinearMap.inverse (B y)) ((extChartAt I x₀).symm z) := by
      have h1 : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (B ((extChartAt I x₀).symm z)) := by
        rw [hL]
        exact contDiffAt_map_inverse _
      exact h1.comp_contMDiffAt hc
    have hsum : ContMDiffAt I 𝓘(ℝ, E →L[ℝ] V) ∞ (fun y =>
        ∑ a, ((ContinuousLinearMap.proj a : (ι → ℝ) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.inverse (B y))).smulRight (A a y))
        ((extChartAt I x₀).symm z) := by
      refine contMDiffAt_finsetSum fun a _ => ?_
      exact ((contMDiffAt_const (c := ContinuousLinearMap.smulRightL ℝ E V)).clm_apply
        (contMDiffAt_const.clm_comp hinv)).clm_apply (hA a _)
    exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := V)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap.contMDiff.contMDiffAt.comp
        _ hsum).comp_contMDiffWithinAt z hs
  refine hΦ.congr fun z hz => ?_
  ext v
  obtain ⟨-, L, hL⟩ := hBc _ (hmem hz)
  rw [formInChart_apply]
  have hv : ∀ {W : Type _} (w : Fin 1 → W), w = ![w 0] := fun w => by
    funext i; fin_cases i; rfl
  rw [hv (fun i => tangentCoordChange I x₀ _ _ (v i))]
  refine (hval _ _).trans ?_
  change _ = (∑ a, _ : E →L[ℝ] V) (v 0)
  rw [_root_.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_comp,
    Function.comp_apply, ContinuousLinearMap.proj_apply]
  congr 1
  refine congrFun (f := fun b => he.coeff b ((extChartAt I x₀).symm z) _) ?_ a
  rw [hL, ContinuousLinearMap.inverse_equiv, ContinuousLinearEquiv.coe_coe, eq_comm,
    ContinuousLinearEquiv.symm_apply_eq, eq_comm]
  rw [show L _ = B ((extChartAt I x₀).symm z) _ from (congrFun (congrArg DFunLike.coe hL) _).symm,
    hB _ (hmem hz)]
  have hs : (extChartAt I x₀).symm z ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  refine (tangentCoordChange_comp (I := I) (w := x₀) (x := (extChartAt I x₀).symm z) (y := x₀)
    ⟨⟨hs, mem_extChartAt_source _⟩, hs⟩).trans ?_
  exact tangentCoordChange_self hs

end Manifold
