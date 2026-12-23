/-
The Sobolev norm of a connection form and the Sobolev inner products of its components.
-/
import Canon.Gauge.DomainConnection
import Canon.Published3.Analysis.SobolevInner
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Sobolev norm of a connection form

* `Published3.sobolevNorm_sq`: over an open set, the square of the norm of class `L²_1` of a
  connection form is the sum of the Sobolev inner products of order 1 of its components with
  themselves.
-/

namespace Published3

open MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

set_option maxSynthPendingDepth 3

section

variable {E 𝔸 F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedRing 𝔸]
  [NormedAlgebra ℝ 𝔸] [NormedAddCommGroup F] [NormedSpace ℝ F] {G : Submonoid 𝔸} {s : Set E}
  (A : Gauge.DomainConnection G s)

/-- The derivative of a component of the form, over an open set. -/
theorem fderiv_component (hs : IsOpen s) (f : 𝔸 →+ F) (hf : Continuous f) {x : E} (hx : x ∈ s)
    (u v : E) :
    fderiv ℝ (fun y => f (A.form y v)) x u = f (A.partialDeriv x u v) := by
  have h1 : HasFDerivAt A.form (fderivWithin ℝ A.form s x) x := by
    rw [fderivWithin_of_isOpen hs hx]
    exact ((A.smoothOn.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h2 := (f.toRealLinearMap hf).hasFDerivAt.comp x (h1.clm_apply (hasFDerivAt_const v x))
  have h3 := congrArg (fun T => T u) h2.fderiv
  simpa [Gauge.DomainConnection.partialDeriv, Function.comp_def] using h3

/-- The components of the form are continuous. -/
theorem continuousOn_form (v : E) : ContinuousOn (fun x => A.form x v) s :=
  A.smoothOn.continuousOn.clm_apply continuousOn_const

/-- The derivatives of the components are continuous. -/
theorem continuousOn_partialDeriv (u v : E) : ContinuousOn (fun x => A.partialDeriv x u v) s :=
  ((A.smoothOn.continuousOn_fderivWithin A.uniqueDiffOn (by simp)).clm_apply
    continuousOn_const).clm_apply continuousOn_const

end

/-- Over an open set, the square of the norm of class `L²_1` of a connection form is the sum of the
Sobolev inner products of order 1 of its components with themselves. -/
theorem sobolevNorm_sq {E 𝕜 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [RCLike 𝕜] {N : ℕ}
    [NormedAlgebra ℝ (Matrix (Fin N) (Fin N) 𝕜)] {G : Submonoid (Matrix (Fin N) (Fin N) 𝕜)}
    {s : Set E} (hs : IsOpen s) (A : Gauge.DomainConnection G s) (hA : A.sobolevNorm ≠ ∞) :
    A.sobolevNorm ^ 2 = ENNReal.ofReal (∑ i, ∑ p, ∑ q,
      sobolevInner (volume.restrict s) (stdOrthonormalBasis ℝ E) 1
        (fun x => A.form x (stdOrthonormalBasis ℝ E i) p q)
        (fun x => A.form x (stdOrthonormalBasis ℝ E i) p q)) := by
  let e := stdOrthonormalBasis ℝ E
  have hc : ∀ p q : Fin N, Continuous (Matrix.entryAddMonoidHom 𝕜 p q) := fun p q =>
    continuous_id.matrix_elem p q
  have hd : ∀ x ∈ s, ∀ i j p q, fderiv ℝ (fun y => A.form y (e i) p q) x (e j) =
      A.partialDeriv x (e j) (e i) p q := fun x hx i j p q =>
    fderiv_component A hs (Matrix.entryAddMonoidHom 𝕜 p q) (hc p q) hx (e j) (e i)
  let u (a : Fin (Module.finrank ℝ E) × Fin N × Fin N) x := ‖A.form x (e a.1) a.2.1 a.2.2‖ ^ 2
  let w (b : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E) × Fin N × Fin N) x :=
    ‖A.partialDeriv x (e b.1) (e b.2.1) b.2.2.1 b.2.2.2‖ ^ 2
  let Φ x := ∑ a, u a x + ∑ b, w b x
  have hu : ∀ a, ContinuousOn (u a) s := fun a =>
    (((hc _ _).comp_continuousOn (continuousOn_form A _)).norm).pow 2
  have hw : ∀ b, ContinuousOn (w b) s := fun b =>
    (((hc _ _).comp_continuousOn (continuousOn_partialDeriv A _ _)).norm).pow 2
  have h0 : ∀ x, 0 ≤ Φ x := fun x => by positivity
  have h1 : A.sobolevNorm ^ 2 = ∫⁻ x in s, ENNReal.ofReal (Φ x) := by
    rw [Gauge.DomainConnection.sobolevNorm, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num [Φ, u, w, e, Fintype.sum_prod_type]
  have hint : IntegrableOn Φ s := by
    refine ⟨((continuousOn_finsetSum _ fun a _ => hu a).add
      (continuousOn_finsetSum _ fun b _ => hw b)).aestronglyMeasurable hs.measurableSet, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (.of_forall h0), ← h1]
    exact ENNReal.pow_lt_top (lt_top_iff_ne_top.2 hA)
  have hu' : ∀ a, IntegrableOn (u a) s := fun a => by
    refine hint.mono' ((hu a).aestronglyMeasurable hs.measurableSet) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (Finset.single_le_sum (f := fun a => u a x) (fun _ _ => by positivity)
      (Finset.mem_univ a)).trans (le_add_of_nonneg_right (by positivity))
  have hw' : ∀ b, IntegrableOn (w b) s := fun b => by
    refine hint.mono' ((hw b).aestronglyMeasurable hs.measurableSet) (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact (Finset.single_le_sum (f := fun b => w b x) (fun _ _ => by positivity)
      (Finset.mem_univ b)).trans (le_add_of_nonneg_left (by positivity))
  have h2 : ∀ i p q, sobolevInner (volume.restrict s) e 1 (fun x => A.form x (e i) p q)
      (fun x => A.form x (e i) p q) =
        (∫ x in s, u (i, p, q) x) + ∑ j, ∫ x in s, w (j, i, p, q) x := by
    intro i p q
    simp only [sobolevInner, real_inner_self_eq_norm_sq]
    congr 1
    refine Finset.sum_congr rfl fun j _ => setIntegral_congr_fun hs.measurableSet fun x hx => ?_
    simp only [hd x hx, w]
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall h0)]
  congr 1
  rw [integral_add (integrable_finsetSum _ fun a _ => hu' a)
    (integrable_finsetSum _ fun b _ => hw' b), integral_finsetSum _ fun a _ => hu' a,
    integral_finsetSum _ fun b _ => hw' b]
  simp only [Fintype.sum_prod_type]
  change _ = ∑ i, ∑ p, ∑ q, sobolevInner (volume.restrict s) e 1 (fun x => A.form x (e i) p q)
      (fun x => A.form x (e i) p q)
  simp only [h2, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]

end Published3
