/-
The exterior derivative of a form of any degree on vector fields.
-/
import Canon.Lemmas.Manifold.FrameStokes
import Canon.Lemmas.Manifold.OneFormBracket
import Mathlib.Analysis.Calculus.DifferentialForm.VectorField

/-!
# The exterior derivative on vector fields

On a manifold without boundary the value of `dη` on smooth vector fields is given by the derivatives
of the values of `η` and by Lie brackets. This is `extDeriv_apply_vectorField` of Mathlib, read in
the chart at the point.

## Main results

* `Published2.Links.Manifold.extDeriv_apply_vectorField`: a form of any degree.
* `Published2.Links.Manifold.extDeriv_two_form_apply_frame`: a two-form in a frame of three fields.
-/

open Set Finset VectorField
open _root_.Manifold hiding extDeriv
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

omit [FiniteDimensional ℝ E] in
/-- The value of a form on vector fields, read in a chart. -/
private theorem formInChartB_chartVectorField (η : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] V)
    (X : Fin k → (x : M) → TangentSpace I x) (x₀ : M) {z : E} (hz : z ∈ (extChartAt I x₀).target) :
    formInChartB I x₀ η z (fun i => chartVectorField (X i) x₀ z) =
      η ((extChartAt I x₀).symm z) fun i => X i ((extChartAt I x₀).symm z) := by
  set p := (extChartAt I x₀).symm z with hp
  have hx : p ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  rw [formInChart_apply, ← hp]
  refine congrArg (η p) (funext fun i => ?_)
  rw [← tangentCoordChange_apply_eq_chartVectorField (X i) x₀ hz, ← hp]
  have key : ∀ w : E, tangentCoordChange I x₀ p p (tangentCoordChange I p x₀ p w) = w := fun w => by
    rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source p, hx⟩, mem_extChartAt_source p⟩,
      tangentCoordChange_self (mem_extChartAt_source p)]
  exact key _

omit [FiniteDimensional ℝ E] in
/-- A vector field at the centre of a chart is the field read in the chart. -/
private theorem chartVectorField_self (X : (x : M) → TangentSpace I x) (x : M) :
    chartVectorField (E := E) X x (extChartAt I x x) = X x := by
  have h := tangentCoordChange_apply_eq_chartVectorField X x (mem_extChartAt_target x)
  rw [extChartAt_to_inv] at h
  have key : ∀ w : E, tangentCoordChange I x x x w = w := fun w =>
    tangentCoordChange_self (mem_extChartAt_source x)
  exact h.symm.trans (key _)

/-- The bracket of two vector fields, read in the chart. -/
private theorem lieBracket_chartVectorField {X Y : (x : M) → TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle I M))
    (hY : ContMDiff I I.tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle I M)) (x : M) :
    mlieBracket I X Y x =
      lieBracket ℝ (chartVectorField (E := E) X x) (chartVectorField Y x) (extChartAt I x x) := by
  have hT : (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
    (isOpen_extChartAt_target_of_boundaryless x).mem_nhds (mem_extChartAt_target x)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have hpull := mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I) (f := (extChartAt I x).symm)
    (V := X) (W := Y) (x₀ := extChartAt I x x) (n := ∞) (hX.mdifferentiableAt (by simp))
    (hY.mdifferentiableAt (by simp))
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).contMDiffAt hT) h2
  have hE : ∀ Z W : (x : E) → TangentSpace 𝓘(ℝ, E) x,
      mlieBracket 𝓘(ℝ, E) Z W = lieBracket ℝ Z W := fun Z W => by
    rw [← mlieBracketWithin_univ, mlieBracketWithin_eq_lieBracketWithin]
    exact lieBracketWithin_univ
  have h := (chartVectorField_self (E := E) (mlieBracket I X Y) x).symm.trans
    (hpull.trans (congrFun (hE _ _) _))
  exact h

/-- **The exterior derivative on vector fields.** On a manifold without boundary, for a smooth form
`η` of degree `k + 1` and `k + 2` smooth vector fields. -/
theorem extDeriv_apply_vectorField {η : (x : M) → TangentSpace I x [⋀^Fin (k + 1)]→L[ℝ] V}
    (hη : IsSmoothForm I η) {X : Fin (k + 2) → (x : M) → TangentSpace I x}
    (hX : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, X i x⟩ : TangentBundle I M)) (x : M) :
    _root_.Manifold.extDeriv I η x (X · x) =
      (∑ i, (-1) ^ i.val • frameDeriv X i (fun y => η y (i.removeNth (X · y))) x) -
        ∑ i : Fin (k + 1), ∑ j ≥ i, (-1) ^ (i + j : ℕ) •
          η x (Matrix.vecCons (mlieBracket I (X i.castSucc) (X j.succ) x)
            (j.removeNth (i.castSucc.removeNth (X · x)))) := by
  set y₀ := extChartAt I x x with hy₀
  have hy : y₀ ∈ (extChartAt I x).target := mem_extChartAt_target x
  have hxy : (extChartAt I x).symm y₀ = x := extChartAt_to_inv x
  have hT : (extChartAt I x).target ∈ 𝓝 y₀ :=
    (isOpen_extChartAt_target_of_boundaryless x).mem_nhds hy
  have hF : DifferentiableAt ℝ (formInChartB I x η) y₀ :=
    ((hη x).contDiffAt hT).differentiableAt (by simp)
  have hW : ∀ i, DifferentiableAt ℝ (chartVectorField (E := E) (X i) x) y₀ := fun i =>
    ((contDiffOn_chartVectorField (hX i) x).contDiffAt hT).differentiableAt (by simp)
  have hval (i) : chartVectorField (E := E) (X i) x y₀ = X i x := chartVectorField_self _ x
  have hη0 (w : Fin (k + 1) → E) :
      (show E [⋀^Fin (k + 1)]→L[ℝ] V from η x) w = formInChartB I x η y₀ w := by
    rw [formInChart_apply, hxy]
    exact congrArg (show E [⋀^Fin (k + 1)]→L[ℝ] V from η x) (funext fun i =>
      (tangentCoordChange_self (mem_extChartAt_source x)).symm)
  have hd : _root_.Manifold.extDeriv I η x (X · x) = _root_.extDeriv (formInChartB I x η) y₀
      fun i => chartVectorField (X i) x y₀ := by
    simp only [hval]
    rw [_root_.Manifold.extDeriv, extDerivWithin,
      fderivWithin_of_mem_nhds (range_mem_nhds_extChartAt x)]
    rfl
  have hder (i : Fin (k + 2)) : frameDeriv X i (fun y => η y (i.removeNth (X · y))) x =
      fderiv ℝ (fun z => formInChartB I x η z (i.removeNth fun j => chartVectorField (X j) x z)) y₀
        (chartVectorField (X i) x y₀) := by
    have hev : (fun y => η y (i.removeNth (X · y))) ∘ (extChartAt I x).symm =ᶠ[𝓝 y₀]
        fun z => formInChartB I x η z (i.removeNth fun j => chartVectorField (X j) x z) := by
      filter_upwards [hT] with z hz
      exact (formInChartB_chartVectorField η (fun j => X (i.succAbove j)) x hz).symm
    have hf : MDifferentiableAt I 𝓘(ℝ, V) (fun y => η y (i.removeNth (X · y)))
        ((extChartAt I x).symm y₀) := by
      rw [hxy]
      have hg : DifferentiableAt ℝ (fun z => formInChartB I x η z fun j =>
          chartVectorField (E := E) (X (i.succAbove j)) x z) y₀ :=
        hF.continuousAlternatingMap_apply fun j => hW _
      refine (hg.mdifferentiableAt.comp x (mdifferentiableAt_extChartAt
        (mem_chart_source H x))).congr_of_eventuallyEq ?_
      filter_upwards [extChartAt_source_mem_nhds (I := I) x] with y hy
      have h := formInChartB_chartVectorField η (fun j => X (i.succAbove j)) x
        ((extChartAt I x).map_source hy)
      rw [(extChartAt I x).left_inv hy] at h
      exact h.symm
    have h := fderiv_comp_extChartAt_symm_chartVectorField (X i) x hy hf
    rw [hev.fderiv_eq, hxy] at h
    exact h.symm
  rw [hd, _root_.extDeriv_apply_vectorField hF hW]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun i _ => by rw [hder])
    (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg _ ?_)
  refine Eq.trans ?_ (hη0 _).symm
  rw [← lieBracket_chartVectorField (hX _) (hX _)]
  simp only [hval]
  rfl

/-- The exterior derivative of a smooth two-form in a frame of three fields is the divergence of the
components of the form. -/
theorem extDeriv_two_form_apply_frame {e : Fin 3 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V}
    (hη : IsSmoothForm I η) (x : M) :
    _root_.Manifold.extDeriv I η x ![e 0 x, e 1 x, e 2 x] =
      ∑ i : Fin 3, (frameDeriv e i (fun y => η y ![e (i + 1) y, e (i + 2) y]) x +
        frameDivergence he i x • η x ![e (i + 1) x, e (i + 2) x]) := by
  have hX : ∀ i, ContMDiff I I.tangent ∞ fun x => (⟨x, e i x⟩ : TangentBundle I M) := fun i =>
    contMDiffOn_univ.1 (he.contMDiffOn i)
  have hb : ∀ i j w, η x ![mlieBracket I (e i) (e j) x, w] =
      ∑ k, structureFunction he i j k x • η x ![e k x, w] := fun i j w => by
    let A : TangentSpace I x →ₗ[ℝ] V :=
      { toFun := fun v => η x ![v, w]
        map_add' := (η x).toAlternatingMap.map_vecCons_add ![w]
        map_smul' := (η x).toAlternatingMap.map_vecCons_smul ![w] }
    have h := congrArg A (he.coeff_sum_eq (mlieBracket I (e i) (e j)) (mem_univ x))
    rw [map_sum] at h
    exact h.trans (Finset.sum_congr rfl fun k _ => A.map_smul _ _)
  have hsw : ∀ (y : M) (v w : TangentSpace I y), η y ![v, w] = -η y ![w, v] := fun y v w => by
    refine Eq.trans (congrArg (η y) (funext fun i => ?_))
      ((η y).toAlternatingMap.map_swap ![w, v] (zero_ne_one (α := Fin 2)))
    fin_cases i <;> rfl
  have key : _root_.Manifold.extDeriv I η x ![e 0 x, e 1 x, e 2 x] =
      frameDeriv e 0 (fun y => η y ![e 1 y, e 2 y]) x -
        frameDeriv e 1 (fun y => η y ![e 0 y, e 2 y]) x +
        frameDeriv e 2 (fun y => η y ![e 0 y, e 1 y]) x -
        (η x ![mlieBracket I (e 0) (e 1) x, e 2 x] - η x ![mlieBracket I (e 0) (e 2) x, e 1 x] +
          η x ![mlieBracket I (e 1) (e 2) x, e 0 x]) := by
    have e0 : (Finset.Ici (0 : Fin (1 + 1))) = {0, 1} := by decide
    have e1 : (Finset.Ici (1 : Fin (1 + 1))) = {1} := by decide
    have hv : (e · x) = ![e 0 x, e 1 x, e 2 x] := funext fun i => by fin_cases i <;> rfl
    have h2 : ∀ (y : M) (v : Fin 2 → TangentSpace I y), v = ![v 0, v 1] := fun y v =>
      funext fun i => by fin_cases i <;> rfl
    have h3 : ∀ i : Fin 3, (fun y => η y (i.removeNth (e · y))) =
        fun y => η y ![e (i.succAbove 0) y, e (i.succAbove 1) y] := fun i =>
      funext fun y => congrArg (η y) (h2 y _)
    have h4 : ∀ (v : TangentSpace I x) (i : Fin 3) (j : Fin 2),
        Matrix.vecCons v (j.removeNth (Fin.removeNth i (e · x))) =
          ![v, e (i.succAbove (j.succAbove 0)) x] := fun v i j => h2 x _
    have h5 : ∀ a b c p q r : V, (-1 : ℤ) ^ 0 • a + (-1 : ℤ) ^ 1 • b + (-1 : ℤ) ^ 2 • c -
        ((-1 : ℤ) ^ (0 + 0) • p + (-1 : ℤ) ^ (0 + 1) • q + (-1 : ℤ) ^ (1 + 1) • r) =
          a - b + c - (p - q + r) := fun a b c p q r => by
      simp
      abel
    have h := extDeriv_apply_vectorField hη hX x
    erw [Fin.sum_univ_three, Fin.sum_univ_two, e0, e1, Finset.sum_pair zero_ne_one,
      Finset.sum_singleton, h3, h3, h3, h4, h4, h4] at h
    exact (congrArg _ hv.symm).trans (h.trans (h5 _ _ _ _ _ _))
  have h0 (v : TangentSpace I x) : η x ![v, v] = 0 :=
    (η x).map_eq_zero_of_eq ![v, v] (i := 0) (j := 1) rfl zero_ne_one
  have hd : frameDeriv e 1 (fun y => η y ![e 2 y, e 0 y]) x =
      -frameDeriv e 1 (fun y => η y ![e 0 y, e 2 y]) x := by
    rw [show (fun y => η y ![e 2 y, e 0 y]) = -fun y => η y ![e 0 y, e 2 y] from
      funext fun y => hsw y _ _, frameDeriv, mfderiv_neg]
    rfl
  have hc (i : Fin 3) : structureFunction he i i i x = 0 := by
    have := structureFunction_swap he i i i x
    linarith
  rw [key, hb, hb, hb]
  simp only [Fin.sum_univ_three, frameDivergence]
  have t1 : (1 : Fin 3) + 1 = 2 := rfl
  have t2 : (1 : Fin 3) + 2 = 0 := rfl
  have t3 : (2 : Fin 3) + 1 = 0 := rfl
  have t4 : (2 : Fin 3) + 2 = 1 := rfl
  simp only [zero_add, t1, t2, t3, t4, hd, hc, h0, structureFunction_swap he 1 0,
    structureFunction_swap he 2 0, structureFunction_swap he 2 1, hsw x (e 1 x) (e 0 x),
    hsw x (e 2 x) (e 0 x), hsw x (e 2 x) (e 1 x)]
  module

end Published2.Links.Manifold
