/-
The tangent vectors at the identity of a group of complex matrices and the exponential curves that
lie in the group.
-/
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Canon.Lemmas.FurtherNotions.LinearAlgebraicGroup.TangentSpace

/-!
# Tangent vectors and exponential curves

Let `G` be a subgroup of `GL n ℂ`.  A tangent vector of `G` at `1` is an algebra homomorphism from
the regular functions on `GL n ℂ` to the dual numbers that lies over the evaluation at `1` and
kills the functions vanishing on `G`; its `ε`-parts at the matrix entries form a matrix `X`.  Along
the curve `z ↦ exp (z X)` a regular function has as derivative its left invariant derivative, and
the left invariant derivative preserves the functions vanishing on `G`, so all derivatives of such
a function at `z = 0` are zero and the curve lies in the Zariski closure of `G`.  Conversely a
matrix whose exponential curve lies in `G` is the matrix of a tangent vector.

## Main results

* `FurtherNotions.TangentSpace.apply_exp_eq_zero`: the exponential curve of a tangent vector.
* `FurtherNotions.TangentSpace.exists_of_forall_exp_mem`: the tangent vector of an exponential curve.
* `FurtherNotions.TangentSpace.exists_iff_forall_exp_mem`, `mem_lieSpan_iff`: for a Zariski closed
  group the tangent space at `1`, the set of the matrices whose exponential curve lies in the
  group, and the Lie algebra that this set generates are the same.
-/

open LinearAlgebraicGroup TrivSqZeroExt
open scoped Matrix.Norms.L2Operator Topology

namespace FurtherNotions.TangentSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The derivative of an entry of `exp (z X)` is that entry of `exp (z X) X`. -/
theorem hasDerivAt_exp_entry (X : Matrix n n ℂ) (i j : n) (z : ℂ) :
    HasDerivAt (fun w : ℂ => NormedSpace.exp (w • X) i j) ((NormedSpace.exp (z • X) * X) i j) z :=
  (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).hasFDerivAt.comp_hasDerivAt z
    (hasDerivAt_exp_smul_const (𝕂 := ℂ) X z)

/-- A regular function is complex differentiable along `z ↦ exp (z X)`. -/
theorem differentiable_comp_exp (X : Matrix n n ℂ) (f : regularFunctions n ℂ) :
    Differentiable ℂ fun z : ℂ => (f : GL n ℂ → ℂ) (Matrix.isUnit_exp (z • X)).unit := by
  have hentry : ∀ i j, Differentiable ℂ fun z : ℂ => NormedSpace.exp (z • X) i j :=
    fun i j z => (hasDerivAt_exp_entry X i j z).differentiableAt
  obtain ⟨f, hf⟩ := f
  refine Algebra.adjoin_induction (p := fun f _ =>
    Differentiable ℂ fun z : ℂ => f (Matrix.isUnit_exp (z • X)).unit) ?_ ?_ ?_ ?_ hf
  · rintro f (⟨p, rfl⟩ | rfl)
    · exact hentry p.1 p.2
    · have hdet : Differentiable ℂ fun z : ℂ => (NormedSpace.exp (z • X)).det := by
        simp only [Matrix.det_apply']
        exact Differentiable.fun_sum fun σ _ => (differentiable_const _).mul
          (Differentiable.fun_finsetProd fun i _ => hentry _ _)
      exact Differentiable.fun_inv hdet fun z =>
        ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp (z • X))).ne_zero
  · exact fun c => differentiable_const c
  · exact fun f g _ _ hf hg => hf.add hg
  · exact fun f g _ _ hf hg => hf.mul hg

section Tangent

variable {φ : regularFunctions n ℂ →ₐ[ℂ] DualNumber ℂ}
  (hφ : ∀ f : regularFunctions n ℂ, fst (φ f) = (f : GL n ℂ → ℂ) 1) {X : Matrix n n ℂ}
  (hX : ∀ i j, snd (φ ⟨_, entry_mem_regularFunctions ℂ i j⟩) = X i j)

include hφ hX

/-- Along `z ↦ exp (z X)` the derivative of a regular function is its left invariant derivative
along the tangent vector with matrix `X`. -/
theorem hasDerivAt_comp_exp (f : regularFunctions n ℂ) (z : ℂ) :
    HasDerivAt (fun w : ℂ => (f : GL n ℂ → ℂ) (Matrix.isUnit_exp (w • X)).unit)
      ((derivative φ hφ f : GL n ℂ → ℂ) (Matrix.isUnit_exp (z • X)).unit) z := by
  let P : Subalgebra ℂ (regularFunctions n ℂ) :=
    { carrier := {f | HasDerivAt (fun w : ℂ => (f : GL n ℂ → ℂ) (Matrix.isUnit_exp (w • X)).unit)
        ((derivative φ hφ f : GL n ℂ → ℂ) (Matrix.isUnit_exp (z • X)).unit) z}
      mul_mem' := fun {a b} ha hb => by
        have h := HasDerivAt.fun_mul ha hb
        refine h.congr_deriv ?_
        rw [derivative_mul]
        change _ = (a : GL n ℂ → ℂ) _ * (derivative φ hφ b : GL n ℂ → ℂ) _ +
          (b : GL n ℂ → ℂ) _ * (derivative φ hφ a : GL n ℂ → ℂ) _
        ring
      add_mem' := fun {a b} ha hb => by
        have h := HasDerivAt.fun_add ha hb
        refine h.congr_deriv ?_
        rw [map_add]
        rfl
      algebraMap_mem' := fun c => by
        refine (hasDerivAt_const z c).congr_deriv ?_
        rw [derivative_algebraMap]
        rfl }
  let d : regularFunctions n ℂ := ⟨_, det_mem_regularFunctions ℂ⟩
  let e : regularFunctions n ℂ := ⟨_, det_inv_mem_regularFunctions ℂ⟩
  have hentry : ∀ i j, (⟨_, entry_mem_regularFunctions ℂ i j⟩ : regularFunctions n ℂ) ∈ P := by
    intro i j
    refine (hasDerivAt_exp_entry X i j z).congr_deriv ?_
    rw [derivative_entry, Matrix.mul_apply]
    simp only [hX, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, IsUnit.unit_spec, mul_comm]
  have hd : d ∈ P := by
    have hs : d = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) •
        ∏ i, (⟨_, entry_mem_regularFunctions ℂ (σ i) i⟩ : regularFunctions n ℂ) := by
      refine Subtype.ext (funext fun g => ?_)
      simp [d, Matrix.det_apply']
    rw [hs]
    exact sum_mem fun σ _ => Subalgebra.smul_mem _ (prod_mem fun i _ => hentry _ _) _
  have he : e ∈ P := by
    have hde : d * e = 1 := Subtype.ext (funext fun g =>
      mul_inv_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero)
    have hval : ∀ g : GL n ℂ, (d : GL n ℂ → ℂ) g * (e : GL n ℂ → ℂ) g = 1 :=
      fun g => congrFun (congrArg Subtype.val hde) g
    have h1 := (differentiable_comp_exp X e z).hasDerivAt
    have h2 := (HasDerivAt.fun_mul hd h1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => (hval (Matrix.isUnit_exp (w • X)).unit).symm)
    have h3 := h2.unique (hasDerivAt_const z (1 : ℂ))
    have hD : d * derivative φ hφ e + e * derivative φ hφ d = 0 := by
      rw [← derivative_mul, hde, ← map_one (algebraMap ℂ (regularFunctions n ℂ)),
        derivative_algebraMap]
    have h4 := congrFun (congrArg Subtype.val hD) (Matrix.isUnit_exp (z • X)).unit
    change (d : GL n ℂ → ℂ) _ * (derivative φ hφ e : GL n ℂ → ℂ) _ +
      (e : GL n ℂ → ℂ) _ * (derivative φ hφ d : GL n ℂ → ℂ) _ = 0 at h4
    refine h1.congr_deriv ?_
    have h5 := hval (Matrix.isUnit_exp (z • X)).unit
    linear_combination (e : GL n ℂ → ℂ) (Matrix.isUnit_exp (z • X)).unit * (h3 - h4) +
      ((derivative φ hφ e : GL n ℂ → ℂ) (Matrix.isUnit_exp (z • X)).unit -
        deriv (fun w : ℂ => (e : GL n ℂ → ℂ) (Matrix.isUnit_exp (w • X)).unit) z) * h5
  obtain ⟨f, hf⟩ := f
  refine Algebra.adjoin_induction
    (p := fun f hf => (⟨f, hf⟩ : regularFunctions n ℂ) ∈ P) ?_ ?_ ?_ ?_ hf
  · rintro f (⟨p, rfl⟩ | rfl)
    · exact hentry p.1 p.2
    · exact he
  · exact fun c => P.algebraMap_mem c
  · exact fun a b _ _ ha hb => P.add_mem ha hb
  · exact fun a b _ _ ha hb => P.mul_mem ha hb

end Tangent

variable {G : Subgroup (GL n ℂ)} {X : Matrix n n ℂ}

/-- **The exponential curve of a tangent vector.**  A regular function that vanishes on `G`
vanishes at `exp (z X)` for every complex number `z`, when `X` is the matrix of a tangent vector of
`G` at `1`. -/
theorem apply_exp_eq_zero {x : (regularFunctions n ℂ ⧸
      AlgebraicSet.vanishingIdeal (regularFunctions n ℂ) (G : Set (GL n ℂ))) →ₐ[ℂ] DualNumber ℂ}
    (hx : ∀ f : regularFunctions n ℂ, fst (x (Ideal.Quotient.mk _ f)) = (f : GL n ℂ → ℂ) 1)
    (hX : ∀ i j, snd (x (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions ℂ i j⟩)) = X i j)
    {f : regularFunctions n ℂ} (hf : ∀ g ∈ G, (f : GL n ℂ → ℂ) g = 0) (z : ℂ) :
    (f : GL n ℂ → ℂ) (Matrix.isUnit_exp (z • X)).unit = 0 := by
  let φ := x.comp (Ideal.Quotient.mkₐ ℂ _)
  have hφ : ∀ f : regularFunctions n ℂ, fst (φ f) = (f : GL n ℂ → ℂ) 1 := hx
  have hφG : ∀ f : regularFunctions n ℂ, (∀ g ∈ G, (f : GL n ℂ → ℂ) g = 0) → φ f = 0 :=
    fun f hf => (congrArg x (mk_eq_zero hf)).trans (map_zero x)
  have key : ∀ (k : ℕ) (f : regularFunctions n ℂ), (∀ g ∈ G, (f : GL n ℂ → ℂ) g = 0) →
      iteratedDeriv k (fun z : ℂ => (f : GL n ℂ → ℂ) (Matrix.isUnit_exp (z • X)).unit) 0 = 0 := by
    intro k
    induction k with
    | zero =>
      intro f hf
      have h : (Matrix.isUnit_exp ((0 : ℂ) • X)).unit = 1 := Units.ext (by simp)
      rw [iteratedDeriv_zero, h]
      exact hf 1 (one_mem G)
    | succ k ih =>
      intro f hf
      rw [iteratedDeriv_succ', funext fun z => (hasDerivAt_comp_exp hφ hX f z).deriv]
      exact ih _ fun g hg => derivative_eq_zero_of_mem hφ hφG hf hg
  have h := Complex.taylorSeries_eq_of_entire' (0 : ℂ) z (differentiable_comp_exp X f)
  simp only [key _ f hf, mul_zero, zero_mul, tsum_zero] at h
  exact h.symm

/-- **The tangent vector of an exponential curve.**  If `exp (t X)` lies in `G` for every real
number `t`, then `X` is the matrix of a tangent vector of `G` at `1`: differentiation along the
curve. -/
theorem exists_of_forall_exp_mem
    (h : ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (t • X)) :
    ∃ x : (regularFunctions n ℂ ⧸
        AlgebraicSet.vanishingIdeal (regularFunctions n ℂ) (G : Set (GL n ℂ))) →ₐ[ℂ] DualNumber ℂ,
      (∀ f : regularFunctions n ℂ, fst (x (Ideal.Quotient.mk _ f)) = (f : GL n ℂ → ℂ) 1) ∧
      ∀ i j, snd (x (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions ℂ i j⟩)) = X i j := by
  have h0 : (Matrix.isUnit_exp ((0 : ℂ) • X)).unit = 1 := Units.ext (by simp)
  have hd := fun f : regularFunctions n ℂ => (differentiable_comp_exp X f 0).hasDerivAt
  obtain ⟨φ, hφ⟩ := exists_algHom_of_derivation
    ((Pi.evalAlgHom ℂ (fun _ : GL n ℂ => ℂ) 1).comp (regularFunctions n ℂ).val)
    { toFun := fun f => deriv (fun z : ℂ => (f : GL n ℂ → ℂ) (Matrix.isUnit_exp (z • X)).unit) 0
      map_add' := fun f f' => ((hd f).fun_add (hd f')).deriv
      map_smul' := fun c f => ((hd f).const_mul c).deriv } fun f f' => by
    have h1 := ((hd f).fun_mul (hd f')).deriv
    rw [h0] at h1
    refine h1.trans ?_
    rw [add_comm, mul_comm (deriv _ _)]
    rfl
  obtain ⟨x, hx⟩ := exists_factorization (G := G) (φ := φ) fun f hf => by
    ext
    · exact (hφ f).1.trans (hf 1 (one_mem G))
    · have h1 := (hd f).comp_ofReal (z := 0)
      have h2 : (fun t : ℝ => (f : GL n ℂ → ℂ) (Matrix.isUnit_exp ((t : ℂ) • X)).unit) =
          fun _ => 0 := by
        funext t
        obtain ⟨g, hg, hgt⟩ := h t
        rw [show (Matrix.isUnit_exp ((t : ℂ) • X)).unit = g from
          Units.ext ((congrArg _ (Complex.coe_smul t X)).trans hgt.symm)]
        exact hf g hg
      rw [h2] at h1
      exact (hφ f).2.trans (h1.unique (hasDerivAt_const (0 : ℝ) (0 : ℂ)))
  refine ⟨x, fun f => (congrArg fst (hx f)).trans (hφ f).1, fun i j => ?_⟩
  refine (congrArg snd (hx _)).trans ((hφ _).2.trans ((hasDerivAt_exp_entry X i j 0).deriv.trans ?_))
  simp

/-- **Tangent vectors and exponential curves.**  For a Zariski closed subgroup `G` of `GL n ℂ`, the
matrices of the tangent vectors of `G` at `1` are exactly the matrices `X` such that `exp (t X)`
lies in `G` for every real number `t`. -/
theorem exists_iff_forall_exp_mem (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) :
    (∃ x : (regularFunctions n ℂ ⧸
        AlgebraicSet.vanishingIdeal (regularFunctions n ℂ) (G : Set (GL n ℂ))) →ₐ[ℂ] DualNumber ℂ,
      (∀ f : regularFunctions n ℂ, fst (x (Ideal.Quotient.mk _ f)) = (f : GL n ℂ → ℂ) 1) ∧
      ∀ i j, snd (x (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions ℂ i j⟩)) = X i j) ↔
      ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (t • X) := by
  refine ⟨fun ⟨x, hx, hX⟩ t => ?_, exists_of_forall_exp_mem⟩
  obtain ⟨S, hS⟩ := (AlgebraicSet.isClosed_iff (regularFunctions n ℂ) (G : Set (GL n ℂ))).1 hG
  refine ⟨(Matrix.isUnit_exp ((t : ℂ) • X)).unit, ?_, by simp⟩
  change (Matrix.isUnit_exp ((t : ℂ) • X)).unit ∈ (G : Set (GL n ℂ))
  rw [hS]
  intro f hf
  refine apply_exp_eq_zero hx hX (fun g hg => ?_) t
  have hg' : g ∈ (G : Set (GL n ℂ)) := hg
  rw [hS] at hg'
  exact hg' f hf

attribute [local instance] LieRing.ofAssociativeRing in
/-- **The Lie algebra of a linear algebraic group is its tangent space.**  For a Zariski closed
subgroup `G` of `GL n ℂ`, the complex Lie algebra of matrices generated by the matrices `X` with
`exp (t X)` in `G` for every real number `t` consists of the matrices of the tangent vectors of `G`
at `1`. -/
theorem mem_lieSpan_iff (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) :
    X ∈ LieSubalgebra.lieSpan ℂ (Matrix n n ℂ) {X : Matrix n n ℂ |
        ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (t • X)} ↔
      ∃ x : (regularFunctions n ℂ ⧸
          AlgebraicSet.vanishingIdeal (regularFunctions n ℂ) (G : Set (GL n ℂ))) →ₐ[ℂ]
            DualNumber ℂ,
        (∀ f : regularFunctions n ℂ, fst (x (Ideal.Quotient.mk _ f)) = (f : GL n ℂ → ℂ) 1) ∧
        ∀ i j, snd (x (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions ℂ i j⟩)) = X i j := by
  let K : LieSubalgebra ℂ (Matrix n n ℂ) :=
    { carrier := {X | ∃ x : (regularFunctions n ℂ ⧸
          AlgebraicSet.vanishingIdeal (regularFunctions n ℂ) (G : Set (GL n ℂ))) →ₐ[ℂ]
            DualNumber ℂ,
        (∀ f : regularFunctions n ℂ, fst (x (Ideal.Quotient.mk _ f)) = (f : GL n ℂ → ℂ) 1) ∧
        ∀ i j, snd (x (Ideal.Quotient.mk _ ⟨_, entry_mem_regularFunctions ℂ i j⟩)) = X i j}
      add_mem' := fun ⟨_, hx, hX⟩ ⟨_, hy, hY⟩ => exists_add hx hy hX hY
      zero_mem' := exists_zero G
      smul_mem' := fun c _ ⟨_, hx, hX⟩ => exists_smul c hx hX
      lie_mem' := fun ⟨_, hx, hX⟩ ⟨_, hy, hY⟩ => exists_commutator hx hy hX hY }
  have hle : LieSubalgebra.lieSpan ℂ (Matrix n n ℂ) {X : Matrix n n ℂ |
      ∀ t : ℝ, ∃ g ∈ G, (g : Matrix n n ℂ) = NormedSpace.exp (t • X)} ≤ K :=
    LieSubalgebra.lieSpan_le.2 fun _ hY => exists_of_forall_exp_mem hY
  exact ⟨fun h => hle h, fun h => LieSubalgebra.subset_lieSpan ((exists_iff_forall_exp_mem hG).1 h)⟩

end FurtherNotions.TangentSpace
