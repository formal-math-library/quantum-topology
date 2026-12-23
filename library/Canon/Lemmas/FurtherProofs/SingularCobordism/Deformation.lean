/-
The linearised equation of anti-self-duality over a cobordism, read on a manifold over it.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Deformation
import Canon.Lemmas.FurtherProofs.SingularCobordism.Divergence

/-!
# The deformation operator over the complement of a surface

The covariant divergence of a one-form over a cobordism and the self-dual part of its covariant
exterior derivative are given in the frame `(∂/∂t, e₁, e₂, e₃)`.  On a manifold over `ℝ × S³` they
are the deformation operator.

## Main result

* `FurtherProofs.InstantonKnot.IsCobordismReading.deformation_readPath`: the deformation operator.
-/

open scoped Manifold ContDiff Quaternion
open SingularInstanton Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.IsCobordismReading

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] [BoundarylessManifold I N] {T : MetricFrame I N 4}
  {W : ℝ → Set ℍ[ℝ]} {G R : Gram4} {A₀ u : PairPath} {F : QuaternionBundle T} {p : N → ℝ × ℍ[ℝ]}
  {y : N}

/-- The commutators of two one-forms on two combinations of the frame. -/
private theorem lie_sub_lie (v w : Fin 4 → ℝ) (a b : Fin 4 → ℍ[ℝ]) :
    ⁅∑ ν, v ν • a ν, ∑ ν, w ν • b ν⁆ - ⁅∑ ν, w ν • a ν, ∑ ν, v ν • b ν⁆ =
      twoForm (fun k => ⁅a 0, b k.succ⁆ - ⁅a k.succ, b 0⁆)
        (fun k => ⁅a (k + 1).succ, b (k + 2).succ⁆ - ⁅a (k + 2).succ, b (k + 1).succ⁆) v w := by
  simp only [twoForm, Ring.lie_def, Fin.sum_univ_succ (n := 3), Fin.sum_univ_three, Fin.isValue,
    zero_add, Fin.reduceAdd, add_mul, mul_add, smul_mul_smul_comm]
  module

/-- The covariant exterior derivative for a connection over the cobordism. -/
private theorem covExtDeriv_readPath (h : IsCobordismReading W G A₀ R F p)
    (hu : ∀ ν, IsSmoothOver W (component u ν)) (v : PairPath) (hy : (p y).2 ∈ W (p y).1)
    (i j : Fin 4) : F.covExtDeriv (readPath R p v) (readPath R p u) i j y =
      twoForm (fun a => electric (A₀ + v) u (p y).1 a (p y).2)
        (fun a => covCurl ((A₀ + v) (p y).1).2 (u (p y).1).2 a (p y).2) (R (p y).1 (p y).2 i)
        (R (p y).1 (p y).2 j) := by
  have h1 : ⁅readPath R p v y i, readPath R p u y j⁆ -
      ⁅readPath R p v y j, readPath R p u y i⁆ = _ := lie_sub_lie _ _
        (fun ν => component v ν (p y).1 (p y).2) fun ν => component u ν (p y).1 (p y).2
  rw [QuaternionBundle.covExtDeriv, add_sub_assoc, h1, h.extDeriv_readPath hu hy]
  simp only [twoForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [add_add_add_comm, ← smul_add, ← smul_add]
  congr 2
  · simp [electric, component, covDeriv, Ring.lie_def, add_mul, mul_add]
    abel
  · simp [covCurl, component, Ring.lie_def, add_mul, mul_add]
    abel

/-- **The deformation operator** for a connection over the cobordism. -/
theorem deformation_readPath (h : IsCobordismReading W G A₀ R F p)
    (hu : ∀ ν, IsSmoothOver W (component u ν)) (v : PairPath) (hy : (p y).2 ∈ W (p y).1) :
    F.deformation (readPath R p v) (readPath R p u) y =
      readValue R p (fun t => (divergence G (A₀ + v) u t,
        selfDualPart G (electric (A₀ + v) u) (fun s => covCurl ((A₀ + v) s).2 (u s).2) t)) y := by
  refine PiLp.ext (Fin.cases ?_ fun i => ?_)
  · have h0 := (h.det_pos hy).ne'
    have h1 : (R (p y).1 (p y).2).det • ∑ a, ⁅component v a (p y).1 (p y).2,
        raise G u a (p y).1 (p y).2⁆ = ∑ i, ⁅readPath R p v y i, readPath R p u y i⁆ := by
      have h6 (i) : readPath R p v y i =
          ∑ a, R (p y).1 (p y).2 i a • component v a (p y).1 (p y).2 := rfl
      simp only [h.raise_eq u hy, h6, Ring.lie_def, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
        Finset.sum_mul, ← smul_sub, ← Finset.smul_sum, ← Finset.sum_sub_distrib, smul_inv_smul₀ h0]
      exact Finset.sum_comm
    have h2 : divergence G (A₀ + v) u (p y).1 (p y).2 = divergence G A₀ u (p y).1 (p y).2 +
        (R (p y).1 (p y).2).det • ∑ a, ⁅component v a (p y).1 (p y).2,
          raise G u a (p y).1 (p y).2⁆ := by
      rw [divergence, divergence, h.sqrt_det hy, inv_inv, ← smul_add, Fin.sum_univ_succ (n := 3)]
      refine congrArg _ ?_
      simp only [component, Fin.cons_zero, Fin.cons_succ, Pi.add_apply, Prod.fst_add, Prod.snd_add,
        Ring.lie_def, add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      abel
    rw [QuaternionBundle.deformation_apply_zero, h.divergence_readPath hu hy, ← h1, ← h2]
    rfl
  · rw [QuaternionBundle.deformation_apply_succ]
    simp only [h.covExtDeriv_readPath hu v hy]
    exact h.selfDual_twoForm hy _ _ i

end FurtherProofs.InstantonKnot.IsCobordismReading
