/-
Independence of values of elements of the algebra of a family is an open condition.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Constancy.WalkFamily
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Topology.Instances.Matrix

/-!
# Independent values stay independent

* `TubaWenzl.WalkFamily.eventually_linearIndependent`: elements with independent values in one
  model have independent values in every model at a nearby point.
-/

open scoped Topology

namespace TubaWenzl

universe u v v' w

/-- Independent elements of a finite-dimensional algebra with a nondegenerate trace form are
paired to the identity matrix by some elements. -/
theorem exists_dual_family {k : Type u} [Field k] {A : Type v} [Ring A] [Algebra k A]
    (f : A →ₗ[k] k) (hf : ∀ a, (∀ w, f (w * a) = 0) → a = 0) {N : ℕ} {e : Fin N → A}
    (he : LinearIndependent k e) :
    ∃ w : Fin N → A, ∀ i j, f (w i * e j) = if i = j then 1 else 0 := by
  let φ : A →ₗ[k] (Fin N → k) := LinearMap.pi fun j => f ∘ₗ LinearMap.mulRight k (e j)
  have hφ : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top]
    by_contra h
    obtain ⟨d, hd, hd'⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 h)
      inferInstance
    have hc : ∀ j, d (Pi.single j 1) = 0 := by
      refine Fintype.linearIndependent_iff.1 he (fun j => d (Pi.single j 1)) (hf _ fun w => ?_)
      have h0 : d (φ w) = 0 := by
        have hm := Submodule.mem_map_of_mem (f := d) (LinearMap.mem_range_self φ w)
        rwa [hd', Submodule.mem_bot] at hm
      rw [← h0]
      conv_rhs => rw [pi_eq_sum_univ' (φ w)]
      simp [φ, Finset.mul_sum, mul_comm]
    exact hd (LinearMap.pi_ext' fun j => LinearMap.ext_ring (hc j))
  choose w hw using fun i => hφ (Pi.single i 1)
  refine ⟨w, fun i j => ?_⟩
  have h := congrFun (hw i) j
  simp only [φ, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.mulRight_apply] at h
  rw [h, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

namespace WalkFamily

variable {k : Type u} [Field k] [TopologicalSpace k] [IsTopologicalRing k] [ContinuousInv₀ k]
  [T1Space k] {G : Type w} [TopologicalSpace G] {F : ParamFamily k G} {W : WalkFamily F}

/-- Elements with independent values in one model have independent values in every model at a
nearby point. -/
theorem eventually_linearIndependent {t₀ : G} (M₀ : W.Model.{u, v} t₀) {n N : ℕ}
    (e : Fin N → F.BWM n) (he : LinearIndependent k fun i => M₀.eval (e i)) :
    ∀ᶠ t in 𝓝 t₀, ∀ M : W.Model.{u, v'} t, LinearIndependent k fun i => M.eval (e i) := by
  obtain ⟨w', hw'⟩ := exists_dual_family (M₀.tau n) (fun a ha =>
    M₀.isNondegenerate.2.2 n a fun b => by
      rw [M₀.isNondegenerate.2.1]
      exact M₀.tau_eq_zero_iff.1 (ha b)) he
  choose w hw using fun i => M₀.eval_surjective n (w' i)
  choose c hc hc' using fun i j =>
    ParamFamily.exists_hasTrace.{u, v, v'} F n (w i * e j)
  have hdet : (Matrix.of fun i j => c i j t₀).det ≠ 0 := by
    have h1 : (Matrix.of fun i j => c i j t₀) = 1 := by
      ext i j
      rw [Matrix.of_apply, Matrix.one_apply, ← M₀.tau_eval (hc i j), ← hw' i j, ← hw i]
      simp only [Model.eval, map_mul]
    rw [h1, Matrix.det_one]
    exact one_ne_zero
  have hcont : Continuous fun t => (Matrix.of fun i j => c i j t).det :=
    Continuous.matrix_det (continuous_matrix fun i j => (c i j).continuous)
  filter_upwards [hcont.continuousAt.eventually_ne hdet] with t ht M
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  have hv : (Matrix.of fun i j => c i j t).mulVec g = 0 := by
    ext a
    have h := congrArg (fun x => M.tau n (M.eval (w a) * x)) hg
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, mul_zero, map_zero] at h
    rw [Pi.zero_apply, ← h, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.of_apply, ← M.tau_eval (hc' a j), smul_eq_mul, mul_comm]
    simp only [Model.eval, map_mul]
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero ht hv) i

end WalkFamily

end TubaWenzl
