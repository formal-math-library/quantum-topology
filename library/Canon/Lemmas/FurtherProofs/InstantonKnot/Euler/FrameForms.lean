/-
Differential forms on Riemannian manifolds and their components in frames.
-/
import Canon.Lemmas.Manifold.DifferentialForm.OpensSheaf
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.GeneralPosition
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.FramePrimitive
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CovariantForm

/-!
# Differential forms in frames

A smooth one-form on a Riemannian manifold has components in the chosen frame.  They make up a
smooth section of the trivial bundle with values in one-forms, and all such sections arise.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.components T θ`: the components of a one-form.

## Main results

* `FurtherProofs.InstantonKnot.MetricFrame.isSmooth_components`,
  `FurtherProofs.InstantonKnot.MetricFrame.extDeriv_components`: smoothness and the exterior
  derivative.
* `FurtherProofs.InstantonKnot.MetricFrame.exists_components_eq`: each smooth section arises.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricFrame

open MetricBundle

/-- A one-form on a combination of vectors. -/
private theorem apply_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (η : E [⋀^Fin 1]→L[ℝ] ℝ) (c : ι → ℝ) (v : ι → E) :
    η ![∑ j, c j • v j] = ∑ j, c j * η ![v j] := by
  have h (w : E) : η ![w] = (ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)).symm η w :=
    congrArg η (funext fun i => by fin_cases i; rfl)
  simp only [h, map_sum, map_smul, smul_eq_mul]

/-- A two-form on combinations of vectors. -/
private theorem apply_sum_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (η : E [⋀^Fin 2]→L[ℝ] ℝ) (c d : ι → ℝ) (v : ι → E) :
    η ![∑ p, c p • v p, ∑ q, d q • v q] = ∑ p, ∑ q, (c p * d q) • η ![v p, v q] := by
  have h (w : E) : η ![∑ p, c p • v p, w] = ∑ p, c p * η ![v p, w] := by
    have h1 := congrArg (fun L : E [⋀^Fin 1]→L[ℝ] ℝ => L ![w])
      (map_sum η.curryLeft (fun p => c p • v p) Finset.univ)
    simp only [map_smul] at h1
    exact h1.trans (by simp)
  rw [h]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [show η ![v p, ∑ q, d q • v q] = η.curryLeft (v p) ![∑ q, d q • v q] from rfl, apply_sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => (mul_assoc _ _ _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} (T : MetricFrame I M n)

/-- The components of a one-form in the frame. -/
def components (θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ) (x : M) :
    PiLp 2 fun _ : Fin n => ℝ :=
  WithLp.toLp 2 fun i => θ x ![T.frame i x]

variable [FiniteDimensional ℝ E] {θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ}

/-- The components in a gauge. -/
theorem read_components (k : T.Index) (x : M) (i : Fin n) :
    (trivial T ℝ).forms.read k (T.components θ) x i = θ x ![T.gauge k i x] :=
  (apply_sum (E := E) (θ x) (fun j => T.turn k x i j) fun j => T.frame j x).symm

variable [BoundarylessManifold I M]

/-- The components of a smooth form are smooth. -/
theorem isSmooth_components (hθ : IsSmoothForm I θ) :
    (trivial T ℝ).forms.IsSmooth (T.components θ) := by
  refine isSmooth_forms_iff.2 fun k i x hx => ?_
  have h1 := (hθ.pullback (contMDiff_subtype_val (U := T.piece k))).contMDiff_apply_vectorField
    (contMDiffOn_univ.1 ((T.isLocalFrameOn_gaugeFrame k).contMDiffOn i))
  refine ((contMDiffAt_subtype_iff (U := T.piece k) (x := ⟨x, hx⟩)).1 ((h1 ⟨x, hx⟩)
    |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_))).contMDiffWithinAt
  exact (T.read_components k y i).trans (congrArg (fun η : E [⋀^Fin 1]→L[ℝ] ℝ =>
    η ![T.gaugeFrame k i y]) (pullback_subtypeVal_apply (T.piece k) θ y)).symm

omit [BoundarylessManifold I M] in
/-- A one-form on a framed manifold is given by its components. -/
private theorem ofFrame_apply_frame_eq {e : Fin n → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) : ofFrame he (fun i y => θ y ![e i y]) = θ :=
  funext fun y => form_eq_of_forall_frame he fun k => by
    have hk : (fun i => e (k i) y) = ![e (k 0) y] := by
      funext i
      fin_cases i
      rfl
    rw [hk, ofFrame_apply_frame]

/-- **The exterior derivative** in the frame. -/
theorem extDeriv_components (hθ : IsSmoothForm I θ) (i j : Fin n) (x : M) :
    (trivial T ℝ).extDeriv (T.components θ) i j x =
      Manifold.extDeriv I θ x ![T.frame i x, T.frame j x] := by
  set k := T.index x
  have hx : x ∈ T.source k := T.mem_source_index x
  have hs := T.isSmooth_components hθ
  have hθ' := hθ.pullback (contMDiff_subtype_val (U := T.piece k))
  have h1 (p : Fin n) (y : T.piece k) : pullback I I (Subtype.val : T.piece k → M) θ y
      ![T.gaugeFrame k p y] = (trivial T ℝ).forms.read k (T.components θ) y p :=
    (congrArg (fun η : E [⋀^Fin 1]→L[ℝ] ℝ => η ![T.gaugeFrame k p y])
      (pullback_subtypeVal_apply (T.piece k) θ y)).trans (T.read_components k y p).symm
  have h2 (p q : Fin n) : ∑ i, ∑ j, (T.turn k x p i * T.turn k x q j) •
      (trivial T ℝ).extDeriv (T.components θ) i j x =
        Manifold.extDeriv I θ x ![T.gauge k p x, T.gauge k q x] := by
    have h3 := extDeriv_ofFrame_apply (T.isLocalFrameOn_gaugeFrame k)
      (fun i => hθ'.contMDiff_apply_vectorField
        (contMDiffOn_univ.1 ((T.isLocalFrameOn_gaugeFrame k).contMDiffOn i))) p q ⟨x, hx⟩
    have h4 (q : Fin n) : MDifferentiableAt I 𝓘(ℝ)
        (fun y => (trivial T ℝ).forms.read k (T.components θ) y q) x := by
      have h7 : MDifferentiableAt I 𝓘(ℝ, PiLp 2 fun _ : Fin n => ℝ)
          ((trivial T ℝ).forms.read k (T.components θ)) x :=
        (hs.contMDiffAt hx).mdifferentiableAt (by simp)
      have h8 := (PiLp.proj 2 (fun _ : Fin n => ℝ) q).differentiableAt.comp_mdifferentiableAt h7
      exact h8
    have h5 (p q : Fin n) : frameDeriv (T.gaugeFrame k) p (fun y : T.piece k =>
        (trivial T ℝ).forms.read k (T.components θ) y q) ⟨x, hx⟩ = frameDeriv (T.gauge k) p
          (fun y => (trivial T ℝ).forms.read k (T.components θ) y q) x :=
      frameDeriv_gaugeFrame_eq (x := ⟨x, hx⟩) (h4 q) p
    have h6 := sum_turn_extDeriv hx (hs.isDiffAt x) p q
    simp only [trivial_turn, LinearIsometryEquiv.coe_refl, id_eq, trivial_form,
      LinearMap.zero_apply, smul_zero, Finset.sum_const_zero, sub_zero, add_zero] at h6
    rw [h6, ← h5, ← h5]
    rw [ofFrame_apply_frame_eq] at h3
    simp only [h1, T.structureFunction_gaugeFrame] at h3
    rw [← h3, extDeriv_pullback hθ contMDiff_subtype_val]
    exact congrArg (fun η : E [⋀^Fin 2]→L[ℝ] ℝ => η ![T.gaugeFrame k p ⟨x, hx⟩,
      T.gaugeFrame k q ⟨x, hx⟩]) (pullback_subtypeVal_apply (T.piece k) _ ⟨x, hx⟩)
  rw [← T.sum_turn_sum_turn k x (fun p q => (trivial T ℝ).extDeriv (T.components θ) p q x) i j]
  simp only [h2]
  rw [T.frame_eq_sum_gauge k i x, T.frame_eq_sum_gauge k j x]
  exact (apply_sum_sum (E := E) (Manifold.extDeriv I θ x) (fun p => T.turn k x p i)
    (fun q => T.turn k x q j) fun p => T.gauge k p x).symm

/-- **Each smooth section** consists of the components of a smooth form. -/
theorem exists_components_eq {a : M → PiLp 2 fun _ : Fin n => ℝ}
    (ha : (trivial T ℝ).forms.IsSmooth a) : ∃ θ, IsSmoothForm I θ ∧ T.components θ = a := by
  choose b hb using T.exists_basis_eq_frame
  let θ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ := fun x => show E [⋀^Fin 1]→L[ℝ] ℝ from
    ContinuousAlternatingMap.ofSubsingleton ℝ E ℝ (0 : Fin 1)
      (LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] ℝ from (b x).constr ℝ fun i => a x i))
  have hθ : T.components θ = a := funext fun x => PiLp.ext fun i =>
    (congrArg ((b x).constr ℝ fun i => a x i) (hb x i).symm).trans ((b x).constr_basis ℝ _ i)
  refine ⟨θ, isSmoothForm_iff_forall_restrict.2 fun x => ⟨T.piece (T.index x),
    T.mem_source_index x, ?_⟩, hθ⟩
  set k := T.index x
  have h1 : pullback I I (Subtype.val : T.piece k → M) θ =
      ofFrame (T.isLocalFrameOn_gaugeFrame k) fun i y => (trivial T ℝ).forms.read k a y i := by
    rw [← ofFrame_apply_frame_eq (T.isLocalFrameOn_gaugeFrame k)
      (θ := pullback I I (Subtype.val : T.piece k → M) θ)]
    congr
    funext i y
    rw [← hθ, read_components]
    exact congrArg (fun η : E [⋀^Fin 1]→L[ℝ] ℝ => η ![T.gaugeFrame k i y])
      (pullback_subtypeVal_apply (T.piece k) θ y)
  rw [h1]
  refine isSmoothForm_ofFrame _ fun i y => ?_
  exact ((PiLp.proj 2 (fun _ : Fin n => ℝ) i).contMDiff.contMDiffAt.comp _
    (ha.contMDiffAt y.2)).comp y (contMDiff_subtype_val y)

end FurtherProofs.InstantonKnot.MetricFrame
