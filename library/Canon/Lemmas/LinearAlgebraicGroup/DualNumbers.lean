/-
The Lie algebra of a Zariski closed subgroup of the group of invertible complex matrices as the
kernel of the reduction from its points with values in the dual numbers.
-/
import Mathlib.Algebra.DualNumber
import Canon.Lemmas.LinearAlgebraicGroup.ExpDensity

/-!
# The Lie algebra and the points with values in the dual numbers

For a Zariski closed subgroup `G` of `GL n ℂ` the coordinate ring is the quotient of the regular
functions on `GL n ℂ` by those that vanish on `G`.  A point of `G` with values in the dual numbers
`ℂ[ε]` above the identity is an algebra homomorphism `φ` from the regular functions to `ℂ[ε]`
that kills the functions vanishing on `G` and has constant part the evaluation at `1`.  On the
matrix entries it is `1 + ε X` for a matrix `X`, and these matrices are exactly the Lie algebra
of `G`.

## Main results

* `LinearAlgebraicGroup.exists_dualNumber_point`: every matrix `X` gives the point `1 + ε X` of
  `GL n ℂ`, by differentiation along `exp (z X)`.
* `LinearAlgebraicGroup.dualNumber_point_ext`: such a point is determined by its matrix entries.
* `LinearAlgebraicGroup.mem_lieAlgebra_iff_exists_dualNumber`: the Lie algebra of `G` is the
  kernel of `G(ℂ[ε]) → G(ℂ)`.
-/

open scoped Matrix.Norms.L2Operator Topology
open TrivSqZeroExt

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Differentiation along `exp (z X)` at `z = 0` gives the point `1 + ε X` of `GL n ℂ` with
values in the dual numbers. -/
theorem exists_dualNumber_point (X : Matrix n n ℂ) :
    ∃ φ : regularFunctions n ℂ →ₐ[ℂ] DualNumber ℂ, ∀ f : regularFunctions n ℂ,
      fst (φ f) = (f : GL n ℂ → ℂ) 1 ∧
        snd (φ f) = deriv (fun z : ℂ => (f : GL n ℂ → ℂ) (expUnit (z • X))) 0 := by
  have hd : ∀ f : regularFunctions n ℂ,
      DifferentiableAt ℂ (fun z : ℂ => (f : GL n ℂ → ℂ) (expUnit (z • X))) 0 :=
    fun f => differentiable_comp_expUnit f.2 X 0
  refine ⟨{ toFun := fun f => inl ((f : GL n ℂ → ℂ) 1) +
              inr (deriv (fun z : ℂ => (f : GL n ℂ → ℂ) (expUnit (z • X))) 0)
            map_one' := ?_
            map_mul' := fun f f' => ?_
            map_zero' := ?_
            map_add' := fun f f' => ?_
            commutes' := fun c => ?_ }, fun f => ⟨by simp, by simp⟩⟩
  · ext <;> simp
  · ext
    · simp
    · simp [deriv_fun_mul (hd f) (hd f')]
      ring
  · ext <;> simp
  · ext
    · simp
    · simp [deriv_fun_add (hd f) (hd f')]
  · ext <;> simp [Algebra.algebraMap_eq_smul_one]

/-- A point of `GL n ℂ` with values in the dual numbers is determined by its matrix entries. -/
theorem dualNumber_point_ext {φ ψ : regularFunctions n ℂ →ₐ[ℂ] DualNumber ℂ}
    (h : ∀ i j, φ ⟨_, entry_mem_regularFunctions ℂ i j⟩ =
      ψ ⟨_, entry_mem_regularFunctions ℂ i j⟩) : φ = ψ := by
  let d : regularFunctions n ℂ := ⟨_, det_mem_regularFunctions ℂ⟩
  let e : regularFunctions n ℂ := ⟨_, det_inv_mem_regularFunctions ℂ⟩
  let x : n × n → regularFunctions n ℂ := fun p => ⟨_, entry_mem_regularFunctions ℂ p.1 p.2⟩
  have hde : d * e = 1 := Subtype.ext (funext fun g =>
    mul_inv_cancel₀ ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit).ne_zero)
  have hd : φ d = ψ d := by
    have hs : d = ∑ σ : Equiv.Perm n, ((Equiv.Perm.sign σ : ℤ) : ℂ) • ∏ i, x (σ i, i) := by
      refine Subtype.ext (funext fun g => ?_)
      simp [d, x, Matrix.det_apply']
    simp only [hs, map_sum, map_smul, map_prod, x, h]
  have he : φ e = ψ e := by
    have h1 : φ d * φ e = 1 := by rw [← map_mul, hde, map_one]
    have h2 : φ d * ψ e = 1 := by rw [hd, ← map_mul, hde, map_one]
    calc φ e = φ e * (φ d * ψ e) := by rw [h2, mul_one]
      _ = φ d * φ e * ψ e := by ring
      _ = ψ e := by rw [h1, one_mul]
  refine AlgHom.adjoin_ext fun f hf => ?_
  rcases hf with ⟨p, rfl⟩ | rfl
  · exact h p.1 p.2
  · exact he

/-- **The Lie algebra is the kernel of `G(ℂ[ε]) → G(ℂ)`.**  For a Zariski closed subgroup `G`, a
matrix `X` lies in its Lie algebra exactly when `1 + ε X` is a point of `G` with values in the
dual numbers: an algebra homomorphism from the regular functions to `ℂ[ε]` that kills the
functions vanishing on `G`, has constant part the evaluation at `1`, and sends the entry at
`(i, j)` to a dual number with `ε`-part `X i j`. -/
theorem mem_lieAlgebra_iff_exists_dualNumber {G : Subgroup (GL n ℂ)}
    (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ))) (X : Matrix n n ℂ) :
    X ∈ lieAlgebra G ↔ ∃ φ : regularFunctions n ℂ →ₐ[ℂ] DualNumber ℂ,
      (∀ f : regularFunctions n ℂ, fst (φ f) = (f : GL n ℂ → ℂ) 1) ∧
      (∀ f : regularFunctions n ℂ, (∀ g ∈ G, (f : GL n ℂ → ℂ) g = 0) → φ f = 0) ∧
      ∀ i j, snd (φ ⟨_, entry_mem_regularFunctions ℂ i j⟩) = X i j := by
  obtain ⟨ψ, hψ⟩ := exists_dualNumber_point X
  have hentry : ∀ i j, snd (ψ ⟨_, entry_mem_regularFunctions ℂ i j⟩) = X i j := fun i j => by
    rw [(hψ _).2]
    have hexp : HasDerivAt (fun z : ℂ => NormedSpace.exp (z • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℂ) X (0 : ℂ)
    exact ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℂ) hexp).deriv
  constructor
  · intro hX
    refine ⟨ψ, fun f => (hψ f).1, fun f hf => ?_, hentry⟩
    have hline : (fun z : ℂ => (f : GL n ℂ → ℂ) (expUnit (z • X))) = fun _ => 0 := by
      funext z
      obtain ⟨g, hg, e⟩ := exists_exp_complex_smul_of_isClosed_zariski hG
        ((mem_lieAlgebra_iff_of_isClosed_zariski hG X).1 hX) z
      rw [show expUnit (z • X) = g from Units.ext e.symm]
      exact hf g hg
    ext
    · rw [(hψ f).1, fst_zero]
      exact hf 1 (one_mem G)
    · rw [(hψ f).2, hline, deriv_const, snd_zero]
  · rintro ⟨φ, hfst, hker, hX⟩
    have hφψ : φ = ψ := dualNumber_point_ext fun i j => by
      ext
      · rw [hfst, (hψ _).1]
      · rw [hX, hentry]
    refine mem_lieAlgebra_of_forall_deriv hG X fun f hf hf0 => ?_
    rw [← (hψ ⟨f, hf⟩).2, ← hφψ, hker ⟨f, hf⟩ hf0, snd_zero]

end LinearAlgebraicGroup
