/-
The energy of an anti-self-dual connection is the integral of tr (F ∧ F).
-/
import Canon.Lemmas.Gauge.MatrixBundle.EnergyDensity
import Canon.Lemmas.Riemannian.VolumeMeasureForm

/-!
# The energy identity for anti-self-dual connections

For an anti-self-dual connection `tr (F ∧ F)` is the energy density times the volume form, so
its integral, `8π²` times the second Chern number, is the energy.

## Main results

* `Gauge.MatrixBundle.Connection.traceFormSq_apply_of_antiSelfDual`: the pointwise identity.
* `Gauge.MatrixBundle.Connection.integral_traceFormSq_eq_integral_curvatureDensity`: the
  identity of the integrals.
-/

open Set Module MeasureTheory
open scoped Manifold ContDiff Bundle Matrix.Norms.L2Operator
open Gauge.CurvatureEstimates (Space basisVec)
open Gauge.EnergyQuantization Gauge.ChartBridge

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace Gauge.MatrixBundle.Connection

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 4) M] [IsManifold (𝓡 4) ∞ M]
  {N : ℕ} {P : MatrixBundle.{w} (𝓡 4) M (Matrix.specialUnitaryGroup (Fin N) ℂ)}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡 4) ∞ (Space 4) (fun x : M => TangentSpace (𝓡 4) x))
  {o : Manifold.Orientation (𝓡 4) M} {A : P.Connection}

/-- **The pointwise identity.**  On a positively oriented basis `tr (F ∧ F)` of an anti-self-dual
connection is the energy density times the volume. -/
theorem traceFormSq_apply_of_antiSelfDual (hA : A.IsAntiSelfDual g o) {x : M}
    (d : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x))
    (hd : (d.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) :
    A.traceFormSq x d =
      √(Matrix.of fun p q => g.inner x (d p) (d q)).det * A.curvatureDensity g x := by
  set i := (P.exists_mem x).choose
  have hi : x ∈ P.baseSet i := (P.exists_mem x).choose_spec
  let : Bundle.RiemannianBundle (fun x : M => TangentSpace (𝓡 4) x) := ⟨g.toRiemannianMetric⟩
  set H : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun p q => g.inner x (d p) (d q)
  have hpos : H.PosDef := by
    have h : H = Matrix.gram ℝ d := by
      ext p q
      rfl
    rw [h]
    exact Matrix.posDef_gram_iff_linearIndependent.2 d.linearIndependent
  have hunit := hpos.det_pos.ne'.isUnit
  have hHG : ∀ k p, ∑ j, H k j * H⁻¹ j p = if k = p then 1 else 0 := fun k p => by
    rw [← Matrix.mul_apply, Matrix.mul_nonsing_inv _ hunit, Matrix.one_apply]
  have hGH : ∀ k p, ∑ j, H⁻¹ k j * H j p = if k = p then 1 else 0 := fun k p => by
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hunit, Matrix.one_apply]
  have heq := (hodgeStar_eq_neg_iff_coord g o finrank_euclideanSpace_fin d hd
    (fun p q => H⁻¹ p q) hHG (A.curvature i)).1 (hA i x hi)
  have hden := density_mul_eq_of_antiSelfDual frobForm heq
  rw [A.curvatureDensity_eq_sum_gram g hi d
    (fun p q => by simpa using (hpos.inv.isHermitian.apply q p)) hGH]
  refine Eq.trans ?_ hden.symm
  refine (map_wedgeAt_two_two (traceRe N)
    (show Space 4 [⋀^Fin 2]→L[ℝ] Matrix (Fin N) (Fin N) ℂ from A.curvature i x) _).trans ?_
  rw [one_div]
  congr 1
  refine congrArg alt4 ?_
  funext a b c e
  rw [frobForm_of_skew (A.star_curvature hi _ _), neg_neg]
  rfl

variable [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

/-- **The energy identity.**  The energy of an anti-self-dual connection over a closed oriented
four-manifold is the integral of `tr (F ∧ F)`. -/
theorem integral_traceFormSq_eq_integral_curvatureDensity (hA : A.IsAntiSelfDual g o) :
    Manifold.integral (𝓡 4) o A.traceFormSq =
      ∫ x, A.curvatureDensity g x ∂(Riemannian.volumeMeasure g) :=
  Riemannian.integral_eq_integral_volumeMeasure g o (α := A.traceFormSq)
    (A.continuous_curvatureDensity g) fun _ d hd => traceFormSq_apply_of_antiSelfDual g hA d hd

end Gauge.MatrixBundle.Connection

end
