/-
Sign changes of coordinates, free points and Jacobian matrices for orbifold charts.
-/
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Canon.InstantonFloer.Webs.Bifold

/-!
# Sign changes and Jacobians

Facts about the local groups of a bifold chart that hold in every dimension: a sign change is a
smooth map with a diagonal Jacobian, it is a change of charts of each chart whose group contains
it, and the free points are open.

## Main results

* `GaugeAnalysis.jacobian_signAct`, `GaugeAnalysis.isLift_signAct`: sign changes as changes of charts.
* `GaugeAnalysis.isOpen_setOf_isFree`: free points form an open set.
* `GaugeAnalysis.jacobian_comp`: the chain rule.
-/

open scoped ContDiff Manifold
open Set InstantonWeb

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ}

/-- A sign change is smooth. -/
theorem contDiff_signAct (s : Fin n → ℤˣ) : ContDiff ℝ ∞ (signAct s) :=
  contDiff_euclidean.2 fun k => (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.const_smul
    ((s k : ℤ) : ℝ)

/-- A sign change is continuous. -/
theorem continuous_signAct (s : Fin n → ℤˣ) : Continuous (signAct s) :=
  (contDiff_signAct s).continuous

/-- A sign change is linear: its Jacobian is diagonal with the signs. -/
theorem jacobian_signAct (s : Fin n → ℤˣ) (r : Coord n) :
    jacobian (signAct s) r = Matrix.diagonal fun k => ((s k : ℤ) : ℝ) := by
  have hd : ∀ k, HasFDerivAt (fun x : Coord n => signAct s x k)
      (((s k : ℤ) : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) k) r := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.const_smul ((s k : ℤ) : ℝ)
  have h : HasFDerivAt (signAct s) (fderiv ℝ (signAct s) r) r :=
    ((differentiableAt_euclidean).2 fun k => (hd k).differentiableAt).hasFDerivAt
  ext a b
  have e := ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp r h).unique (hd a)
  have e' := DFunLike.congr_fun e (EuclideanSpace.single b (1 : ℝ))
  simp only [ContinuousLinearMap.comp_apply] at e'
  rw [jacobian, Matrix.of_apply, show fderiv ℝ (signAct s) r (EuclideanSpace.single b 1) a =
    (EuclideanSpace.proj (𝕜 := ℝ) a) (fderiv ℝ (signAct s) r (EuclideanSpace.single b 1)) from rfl,
    e']
  by_cases hab : a = b <;> simp [hab]

/-- The free points of a group of sign changes form an open set. -/
theorem isOpen_setOf_isFree (T : Finset (Fin n)) : IsOpen {x : Coord n | IsFree T x} := by
  have : {x : Coord n | IsFree T x} =
      ⋂ s ∈ {s | s ∈ signGroup T ∧ s ≠ 1}, {x | signAct s x ≠ x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter]
    exact ⟨fun h s hs e => hs.2 (h s hs.1 e), fun h s hs e => by_contra fun hne => h s ⟨hs, hne⟩ e⟩
  rw [this]
  exact (Set.toFinite _).isOpen_biInter fun s _ =>
    isOpen_ne_fun (continuous_signAct s) continuous_id

/-- Two sign changes of a group that move a free point to the same point are equal. -/
theorem eq_of_signAct_eq {T : Finset (Fin n)} {s t : Fin n → ℤˣ} (hs : s ∈ signGroup T)
    (ht : t ∈ signGroup T) {r : Coord n} (hr : IsFree T r) (h : signAct t r = signAct s r) :
    t = s := by
  have hst : s * t ∈ signGroup T := by
    refine ⟨fun k hk => by simp [hs.1 k hk, ht.1 k hk], ?_⟩
    simp [Finset.prod_mul_distrib, hs.2, ht.2]
  have h1 : s * t = 1 := hr _ hst (by
    ext k
    have e : ((t k : ℤ) : ℝ) * r k = ((s k : ℤ) : ℝ) * r k := congrArg (fun v : Coord n => v k) h
    show (((s * t) k : ℤ) : ℝ) * r k = r k
    rw [Pi.mul_apply, Units.val_mul, Int.cast_mul, mul_assoc, e, ← mul_assoc, ← Int.cast_mul,
      ← Units.val_mul, Int.units_mul_self]
    simp)
  funext k
  have := congrFun h1 k
  calc t k = s k * (s k * t k) := by rw [← mul_assoc, Int.units_mul_self, one_mul]
    _ = s k := by rw [show s k * t k = 1 from this, mul_one]

/-- The chain rule for Jacobian matrices. -/
theorem jacobian_comp {φ ψ : Coord n → Coord n} {x : Coord n}
    (hφ : DifferentiableAt ℝ φ (ψ x)) (hψ : DifferentiableAt ℝ ψ x) :
    jacobian (φ ∘ ψ) x = jacobian φ (ψ x) * jacobian ψ x := by
  ext a b
  rw [jacobian, Matrix.of_apply, fderiv_comp x hφ hψ, ContinuousLinearMap.comp_apply]
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
    (fderiv ℝ ψ x (EuclideanSpace.single b 1))]
  simp [map_sum, map_smul, Matrix.mul_apply, jacobian, mul_comm]

/-- The Jacobian of the identity. -/
theorem jacobian_id (x : Coord n) : jacobian id x = 1 := by
  ext a b
  simp [jacobian, Matrix.one_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas n I M S}

/-- An element of the group of a chart is a change of the chart to itself. -/
theorem isLift_signAct (i : A.Index) {s : Fin n → ℤˣ} (hs : s ∈ signGroup (A.axes i)) :
    A.IsLift i i (A.domain i) (signAct s) :=
  ⟨A.isOpen_domain i, subset_rfl, A.stable_domain i s hs, (contDiff_signAct s).contDiffOn,
    fun r hr => ((A.chart_eq_iff i r hr _ (A.stable_domain i s hs hr)).2 ⟨s, hs, rfl⟩).symm⟩

end GaugeAnalysis

end
