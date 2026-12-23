/-
The derivatives of maps in frames, on cylinders and for oriented manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Oriented
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Comap

/-!
# Maps of cylinders in frames

A map of Riemannian manifolds is a map of the cylinders over them.  In the frames of the cylinders
its derivative is that of the map, and one in the direction of the line.  So both have the same
determinant, which is positive if the frames and the map respect orientations.

## Main results

* `FurtherProofs.InstantonKnot.det_cylinderTurn`: the determinants.
* `FurtherProofs.InstantonKnot.MetricFrame.derivMatrix_prodMap`: the derivative.
* `FurtherProofs.InstantonKnot.MetricFrame.derivMatrix_prodMap_id`: that of a change of the time.
* `FurtherProofs.InstantonKnot.MetricFrame.IsOriented.det_derivMatrix_pos`: its sign.
-/

open scoped Manifold ContDiff
open Manifold

namespace FurtherProofs.InstantonKnot

theorem det_cylinderTurn {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    (cylinderTurn R).det = R.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [cylinderTurn_zero_zero, cylinderTurn_zero_succ, mul_zero, zero_mul,
    Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
  rfl

/-- The derivative of a map of the slices on the cylinders. -/
theorem MetricFrame.derivMatrix_prodMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {N : Type*}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ} (T' : MetricFrame I' N n)
    (T : MetricFrame I M n) {r : N → M} {p : ℝ × N} (hr : MDifferentiableAt I' I r p.2) :
    T'.cylinder.derivMatrix T.cylinder (Prod.map id r) p =
      cylinderTurn (T'.derivMatrix T r p.2) := by
  refine T.cylinder.eq_of_sum_smul_frame_eq (x := (p.1, r p.2)) fun i => ?_
  have h2 := ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) p.1).prodMap hr.hasMFDerivAt).mfderiv
  rw [mfderiv_id] at h2
  refine (mfderiv_frame_eq_sum T'.cylinder T.cylinder (Prod.map id r) p i).symm.trans ?_
  refine (congrArg (fun L : ℝ × E' →L[ℝ] ℝ × E => L (T'.cylinder.frame i p)) h2).trans ?_
  rw [Fin.sum_univ_succ]
  have h3 (c : ℝ) (a : Fin n → ℝ) : c • T.cylinder.frame 0 (p.1, r p.2) +
      ∑ j, a j • T.cylinder.frame j.succ (p.1, r p.2) = (c, ∑ j, a j • T.frame j (r p.2)) := by
    have h4 : ∑ j, a j • T.cylinder.frame j.succ (p.1, r p.2) =
        ((0 : ℝ), (∑ j, a j • T.frame j (r p.2) : E)) := by
      refine Prod.ext ((Prod.fst_sum ..).trans ?_) (Prod.snd_sum ..)
      exact Finset.sum_eq_zero fun j _ => mul_zero (a j)
    rw [h4]
    refine Prod.ext ?_ ?_
    · exact (add_zero _).trans (mul_one c)
    · exact (congrArg (· + _) (smul_zero c)).trans (zero_add _)
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Eq.trans ?_ (h3 _ _).symm
    refine Prod.ext rfl ((map_zero (mfderiv I' I r p.2)).trans (Eq.symm ?_))
    show ∑ j, cylinderTurn (T'.derivMatrix T r p.2) 0 j.succ • T.frame j (r p.2) = 0
    simp
  · refine Eq.trans ?_ (h3 _ _).symm
    exact Prod.ext rfl (mfderiv_frame_eq_sum T' T r p.2 i)

/-- A change of the time stretches one vector of the frame. -/
theorem MetricFrame.derivMatrix_prodMap_id {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} (T : MetricFrame I M n) {τ : ℝ → ℝ} {p : ℝ × M}
    (hτ : DifferentiableAt ℝ τ p.1) : T.cylinder.derivMatrix T.cylinder (Prod.map τ id) p =
      Matrix.diagonal (Fin.cons (deriv τ p.1) 1) := by
  refine T.cylinder.eq_of_sum_smul_frame_eq (x := Prod.map τ id p) fun i => ?_
  refine (mfderiv_frame_eq_sum _ _ _ p i).symm.trans ?_
  have h0 : HasMFDerivAt (𝓘(ℝ, ℝ).prod I) I Prod.snd p (.snd ℝ ℝ E) := hasMFDerivAt_snd p
  have h1 := ((hτ.hasFDerivAt.hasMFDerivAt.comp p (hasMFDerivAt_fst p)).prodMk h0).mfderiv
  refine (congrArg (fun L : ℝ × E →L[ℝ] ℝ × E => L (cylinderFrame T.frame i p)) h1).trans ?_
  refine Eq.trans ?_ (sum_smul_cylinderFrame _ _).symm
  refine Fin.cases (Prod.ext ?_ ?_) (fun i => Prod.ext ?_ ?_) i
  · show fderiv ℝ τ p.1 1 = Matrix.diagonal (Fin.cons (deriv τ p.1) 1) 0 0
    simp
  · show (0 : E) = ∑ l : Fin n, Matrix.diagonal (Fin.cons (deriv τ p.1) 1) 0 l.succ •
      (T.frame l p.2 : E)
    refine (Finset.sum_eq_zero fun l _ => ?_).symm
    rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero l).symm]
    exact zero_smul ℝ (T.frame l p.2 : E)
  · show fderiv ℝ τ p.1 0 = Matrix.diagonal (Fin.cons (deriv τ p.1) 1) i.succ 0
    rw [Matrix.diagonal_apply_ne _ (Fin.succ_ne_zero i), map_zero]
  · show (T.frame i p.2 : E) = ∑ l : Fin n, Matrix.diagonal (Fin.cons (deriv τ p.1) 1) i.succ
      l.succ • (T.frame l p.2 : E)
    simp [Matrix.diagonal_apply]

/-- Maps which preserve orientations have positive determinants. -/
theorem MetricFrame.IsOriented.det_derivMatrix_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {n : ℕ}
    {T : MetricFrame I M n} {T' : MetricFrame I' N n} {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' N} (hT' : T'.IsOriented o') (hT : T.IsOriented o) {r : N → M}
    {x : N} (h : o'.PreservesAt o r x) : 0 < (T'.derivMatrix T r x).det := by
  obtain ⟨hn, h1⟩ := hT
  obtain ⟨hn', h1'⟩ := hT'
  subst hn
  obtain ⟨B, hB, h2⟩ := exists_matrix_of_frameSign
    ((frameSign_mfderiv_of_preservesAt h hn'.symm _).trans (h1' x)) (h1 (r x))
  rwa [T.eq_of_sum_smul_frame_eq (x := r x) fun i =>
    (mfderiv_frame_eq_sum T' T r x i).symm.trans (h2 i)]

end FurtherProofs.InstantonKnot
