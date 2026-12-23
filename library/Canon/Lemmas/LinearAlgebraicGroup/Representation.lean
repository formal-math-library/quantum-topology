/-
Lemmas on rational representations of a complex linear algebraic group: the trivial
representation and tensor products.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Maps
import Canon.LinearAlgebraicGroup.Representation

/-!
# Lemmas on rational representations

* `LinearAlgebraicGroup.isRational_trivial`, `isDifferential_trivial`: the trivial representation
  is rational, with differential zero.
* `LinearAlgebraicGroup.isRational_tprod`, `isDifferential_tprod`: the tensor product of two
  rational representations of finite dimension is rational, and its differential is
  `r ⊗ 1 + 1 ⊗ r'`.
-/

open scoped Matrix.Norms.L2Operator TensorProduct

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] (G : Subgroup (GL n ℂ))
  {V : Type*} [AddCommGroup V] [Module ℂ V] {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem isRational_trivial : IsRational G (Representation.trivial ℂ G V) := fun v φ =>
  ⟨algebraMap ℂ (GL n ℂ → ℂ) (φ v), Subalgebra.algebraMap_mem _ _, fun g => by simp⟩

theorem isDifferential_trivial :
    IsDifferential G (Representation.trivial ℂ G V) (fun _ => 0) := fun A γ _ v φ => by
  simpa using hasDerivAt_const (0 : ℝ) (φ v)

/-- A linear form on a tensor product, evaluated on a pure tensor, in coordinates. -/
theorem dual_tmul_eq_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (b : Module.Basis ι ℂ V)
    (c : Module.Basis κ ℂ W) (ψ : Module.Dual ℂ (V ⊗[ℂ] W)) (x : V) (y : W) :
    ψ (x ⊗ₜ[ℂ] y) = ∑ i, ∑ j, b.repr x i * c.repr y j * ψ (b i ⊗ₜ[ℂ] c j) := by
  conv_lhs => rw [← b.sum_repr x, ← c.sum_repr y]
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul_smul,
    map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]

theorem isRational_tprod [Module.Finite ℂ V] [Module.Finite ℂ W] {R : Representation ℂ G V}
    {S : Representation ℂ G W} (hR : IsRational G R) (hS : IsRational G S) :
    IsRational G (R.tprod S) := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  let c := Module.Free.chooseBasis ℂ W
  intro z ψ
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_mem _, fun g => by simp⟩
  | add z z' hz hz' =>
    obtain ⟨f, hf, hfz⟩ := hz
    obtain ⟨f', hf', hfz'⟩ := hz'
    exact ⟨f + f', add_mem hf hf', fun g => by
      rw [map_add, map_add, hfz g, hfz' g, Pi.add_apply]⟩
  | tmul v w =>
    choose fR hfR hfR' using fun i => hR v (b.coord i)
    choose fS hfS hfS' using fun j => hS w (c.coord j)
    refine ⟨∑ i, ∑ j, ψ (b i ⊗ₜ[ℂ] c j) • (fR i * fS j), ?_, fun g => ?_⟩
    · exact Subalgebra.sum_mem _ fun i _ => Subalgebra.sum_mem _ fun j _ =>
        Subalgebra.smul_mem _ (mul_mem (hfR i) (hfS j)) _
    · rw [Representation.tprod_apply, TensorProduct.map_tmul, dual_tmul_eq_sum b c]
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h1 := hfR' i g
      have h2 := hfS' j g
      simp only [Module.Basis.coord_apply] at h1 h2
      rw [h1, h2]
      ring

theorem isDifferential_tprod [Module.Finite ℂ V] [Module.Finite ℂ W] {R : Representation ℂ G V}
    {S : Representation ℂ G W} {r : lieAlgebra G → Module.End ℂ V}
    {s : lieAlgebra G → Module.End ℂ W} (hR : IsDifferential G R r) (hS : IsDifferential G S s) :
    IsDifferential G (R.tprod S)
      (fun A => Module.End.rTensorAlgHom ℂ V W (r A) + Module.End.lTensorAlgHom ℂ W V (s A)) := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  let c := Module.Free.chooseBasis ℂ W
  intro A γ hγ z ψ
  have hγ0 : γ 0 = 1 := by
    apply Subtype.ext
    apply Units.ext
    rw [hγ 0]
    simp
  induction z using TensorProduct.induction_on with
  | zero => simpa using hasDerivAt_const (0 : ℝ) (0 : ℂ)
  | add z z' hz hz' =>
    have h := hz.add hz'
    simp only [map_add]
    exact h
  | tmul v w =>
    have key : (fun t : ℝ => ψ (R.tprod S (γ t) (v ⊗ₜ[ℂ] w))) = fun t : ℝ =>
        ∑ i, ∑ j, b.coord i (R (γ t) v) * c.coord j (S (γ t) w) * ψ (b i ⊗ₜ[ℂ] c j) := by
      funext t
      rw [Representation.tprod_apply, TensorProduct.map_tmul, dual_tmul_eq_sum b c]
      rfl
    rw [key]
    have hval : ψ ((Module.End.rTensorAlgHom ℂ V W (r A) + Module.End.lTensorAlgHom ℂ W V (s A))
        (v ⊗ₜ[ℂ] w)) = ∑ i, ∑ j, (b.coord i (r A v) * c.coord j (S (γ 0) w) +
          b.coord i (R (γ 0) v) * c.coord j (s A w)) * ψ (b i ⊗ₜ[ℂ] c j) := by
      change ψ ((r A).rTensor W (v ⊗ₜ[ℂ] w) + (s A).lTensor V (v ⊗ₜ[ℂ] w)) = _
      rw [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, map_add, dual_tmul_eq_sum b c,
        dual_tmul_eq_sum b c, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hγ0, map_one, map_one]
      simp only [Module.End.one_apply, Module.Basis.coord_apply]
      ring
    rw [hval]
    exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
      ((hR A γ hγ v (b.coord i)).mul (hS A γ hγ w (c.coord j))).mul_const _

end LinearAlgebraicGroup
