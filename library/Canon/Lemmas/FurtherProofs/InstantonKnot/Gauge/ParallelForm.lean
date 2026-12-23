/-
Parallel one-forms on manifolds which are isometric to one with a parallel frame.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Isometry
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.ParallelFrame
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.RegaugeDivergence
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Trivial

/-!
# Parallel one-forms

An isometry carries the fields of a parallel frame to parallel fields.  In other frames these are
parallel one-forms.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsIsometry.exists_parallelForm`
-/

open scoped Manifold ContDiff Matrix MeasureTheory
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n}

omit [FiniteDimensional ℝ E] in
/-- The Levi-Civita connection does not depend on the frames. -/
private theorem connection_regauge {S : M → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i j, Measurable[borel M] fun x => S x i j) (k : T.Index) (i : Fin n) (x : M) :
    (T.regauge S hS hm).connection k i x = ∑ l, S x i l • T.connection k l x := by
  ext j m
  simp only [MetricFrame.connection, MetricFrame.leviCivita, T.bracket_regauge hS hm,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  show (T.turn k x * (S x)ᵀ) a i * _ = _
  rw [Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.transpose_apply]
  ring

/-- One-forms in turned frames. -/
private theorem forms_regauge {S : M → Matrix (Fin n) (Fin n) ℝ}
    (hS : ∀ x, S x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hm : ∀ i j, Measurable[borel M] fun x => S x i j) :
    ∃ (U : M → (PiLp 2 fun _ : Fin n => ℝ) ≃ₗᵢ[ℝ] PiLp 2 fun _ : Fin n => ℝ) (hU : _),
      (∀ x a i, U x a i = ∑ j, S x i j * a j) ∧
      IsParallel (MetricBundle.trivial (T.regauge S hS hm) ℝ).forms
        ((MetricBundle.trivial T ℝ).forms.regauge hS hm U hU) .id := by
  have hS' (x : M) : S x * (S x)ᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (Matrix.mem_specialOrthogonalGroup_iff.1 (hS x)).1
  have h1 (k : T.Index) (x : M) (a : PiLp 2 fun _ : Fin n => ℝ) :
      (MetricBundle.trivial T ℝ).forms.turn k x ((rotateForm (S x) (hS' x)).symm a) =
        (MetricBundle.trivial (T.regauge S hS hm) ℝ).forms.turn k x a :=
    PiLp.ext fun i => sum_smul_sum_smul (T.turn k x) (S x)ᵀ (fun j => a j) i
  refine ⟨fun x => rotateForm (S x) (hS' x), fun k a => ?_, fun x a i => rfl, fun {k x} _ a =>
    h1 k x a, fun {k x} _ i a => PiLp.ext fun j => ?_⟩
  · simp only [h1]
    exact (MetricBundle.trivial (T.regauge S hS hm) ℝ).forms.measurable_turn k a
  · have h2 (T : MetricFrame I M n) (k : T.Index) (i : Fin n) :
        (MetricBundle.trivial T ℝ).forms.form k i x a j = -(T.connection k i x).mulVec a j := by
      rw [MetricBundle.forms_form_apply]
      simp [MetricBundle.trivial, Matrix.mulVec, dotProduct]
    have h3 : ((MetricBundle.trivial T ℝ).forms.regauge hS hm
        (fun x => rotateForm (S x) (hS' x)) (fun k a => by
          simp only [h1]
          exact (MetricBundle.trivial (T.regauge S hS hm) ℝ).forms.measurable_turn k a)).form k i x
          a j = ∑ l, S x i l * (MetricBundle.trivial T ℝ).forms.form k l x a j := by
      show (∑ l, S x i l • (MetricBundle.trivial T ℝ).forms.form k l x) a j = _
      simp [LinearMap.sum_apply]
    refine h3.trans (Eq.trans ?_ ((congrArg (fun A : Matrix (Fin n) (Fin n) ℝ =>
      -(A.mulVec a j)) (connection_regauge (T := T) hS hm k i x)).symm.trans
        (h2 _ _ _).symm))
    rw [Matrix.sum_mulVec, Finset.sum_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => (congrArg (S x i l * ·) (h2 T k l)).trans ?_
    exact (mul_neg _ _).trans (congrArg Neg.neg
      (congrFun (Matrix.smul_mulVec (S x i l) (T.connection k l x) a) j).symm)

/-- **Parallel one-forms**: an isometry carries the fields of a parallel frame to them. -/
theorem MetricFrame.IsIsometry.exists_parallelForm {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
    [IsManifold I' ∞ N] {T' : MetricFrame I' N n} {j : OpenPartialHomeomorph N M}
    (hj : T'.IsIsometry T j) (ht : j.target = univ) (hT' : T'.IsParallel) (a : Fin n) :
    ∃ w : M → PiLp 2 fun _ : Fin n => ℝ, (MetricBundle.trivial T ℝ).forms.IsSmooth w ∧
      (MetricBundle.trivial T ℝ).forms.gradient w = 0 ∧ (∀ y, ‖w y‖ = 1) ∧ ∀ x ∈ j.source,
        mfderiv I' I j x (T'.frame a x) = ∑ i, w (j x) i • T.frame i (j x) := by
  obtain ⟨S, hS, hm, h, -⟩ := hj.exists_regauge
  obtain ⟨U, hU, hUS, hp⟩ := forms_regauge (T := T) hS hm
  have h1 := (h.trivial (V := ℝ)).forms
  let c : PiLp 2 fun _ : Fin n => ℝ := PiLp.single 2 a 1
  -- the constant section is parallel
  have h2 : InstantonKnot.IsParallel (MetricBundle.trivial T' (PiLp 2 fun _ : Fin n => ℝ))
      (MetricBundle.trivial T' ℝ).forms .id := by
    refine ⟨fun {k x} hk a => PiLp.ext fun i => ?_, fun {k x} hk i a => PiLp.ext fun i => ?_⟩
    · simp [MetricBundle.forms_turn_apply, hT'.turn hk, Matrix.one_apply, MetricBundle.trivial]
    · simp [MetricBundle.forms_form_apply, hT'.connection hk, MetricBundle.trivial]
  have h3 : (MetricBundle.trivial T' ℝ).forms.IsSmooth fun _ => c :=
    h2.isSmooth (MetricBundle.isSmooth_trivial.2 contMDiff_const)
  have h4 (y : M) : (MetricBundle.trivial (T.regauge S hS hm) ℝ).forms.IsSmoothAt (fun _ => c) y ∧
      (MetricBundle.trivial (T.regauge S hS hm) ℝ).forms.gradient (fun _ => c) y = 0 := by
    have hy : y ∈ j.target := ht ▸ mem_univ y
    rw [← j.right_inv hy]
    have h5 := (h1.isSmoothAt_comp_iff (f := fun _ => c) (j.map_target hy)).1 (h3.isSmoothAt _)
    refine ⟨h5, (h1.gradient_comp (j.map_target hy) h5.isDiffAt).symm.trans
      (PiLp.ext fun i => ?_)⟩
    refine (h2.deriv (f := fun _ => c) mdifferentiableAt_const i).trans ?_
    exact (MetricBundle.deriv_trivial i _ _).trans (frameDeriv_fun_const _ _ _ _)
  have h5 := hp.isSmooth (MetricBundle.isSmooth_of_forall fun y =>
    ⟨_, (T.regauge S hS hm).mem_source_index y, (h4 y).1⟩)
  let w (y : M) : PiLp 2 fun _ : Fin n => ℝ := WithLp.toLp 2 fun i => S y a i
  have hw : (fun y => U y (w y)) = fun _ => c := funext fun y => PiLp.ext fun i => by
    refine (hUS y (w y) i).trans ?_
    have h6 := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hS y)).1) i) a
    rw [Matrix.mul_apply] at h6
    exact h6.trans (by simp [c, Matrix.one_apply])
  refine ⟨w, ((MetricBundle.trivial T ℝ).forms.isSmooth_regauge hS hm U hU).1 (hw ▸ h5),
    funext fun y => PiLp.ext fun i => ?_, fun y => ?_, fun x hx => h.mfderiv_frame a x hx⟩
  swap
  · rw [← (U y).norm_map, congrFun hw y]
    simp [c]
  have h6 (i : Fin n) : ∑ j, S y i j • (MetricBundle.trivial T ℝ).forms.deriv j w y = 0 := by
    refine (U y).injective (((MetricBundle.trivial T ℝ).forms.deriv_regauge hS hm U hU i w
      y).symm.trans (Eq.trans ?_ (map_zero (U y)).symm))
    rw [hw]
    exact (hp.deriv (h4 y).1.isDiffAt i).trans
      (congrArg (fun b : PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ => b i) (h4 y).2)
  have h7 := sum_smul_sum_smul (S y)ᵀ (S y)
    (fun j => (MetricBundle.trivial T ℝ).forms.deriv j w y) i
  rw [transpose_mul_of_mem (hS y)] at h7
  simp only [h6, smul_zero, Finset.sum_const_zero, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true] at h7
  exact h7.symm

end FurtherProofs.InstantonKnot
