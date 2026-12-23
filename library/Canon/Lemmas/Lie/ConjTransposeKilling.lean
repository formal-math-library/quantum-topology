/-
Lie algebras of complex matrices that are stable under the conjugate transpose.
-/
import Mathlib.Algebra.Lie.Killing
import Mathlib.Algebra.Lie.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Killing forms of self-adjoint Lie algebras of matrices

A complex Lie algebra of matrices that is stable under the conjugate transpose carries the inner
product `tr (aᴴ b)`, for which the adjoint of `ad z` is `ad zᴴ`.  So the Killing form of `z` and
`zᴴ` is the squared norm of `ad zᴴ`, and the Killing form is nondegenerate once the centre is
trivial.  The centre is trivial if the algebra is perfect.

## Main results

* `LieSubalgebra.isKilling_of_conjTranspose_mem`
* `Matrix.eq_zero_of_forall_commute_of_conjTranspose_mem`
-/

open Matrix Module
open scoped ComplexOrder

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- An element of a perfect subspace of matrices, stable under the conjugate transpose, that
commutes with all of it is zero. -/
theorem Matrix.eq_zero_of_forall_commute_of_conjTranspose_mem
    {L : Submodule ℂ (Matrix n n ℂ)} (hstar : ∀ x ∈ L, xᴴ ∈ L)
    (hperf : L ≤ Submodule.span ℂ {c | ∃ a ∈ L, ∃ b ∈ L, a * b - b * a = c})
    {z : Matrix n n ℂ} (hz : z ∈ L) (hc : ∀ w ∈ L, z * w = w * z) : z = 0 := by
  suffices h : ∀ w ∈ Submodule.span ℂ {c | ∃ a ∈ L, ∃ b ∈ L, a * b - b * a = c},
      (z * w).trace = 0 from
    trace_mul_conjTranspose_self_eq_zero_iff.1 (h _ (hperf (hstar _ hz)))
  intro w hw
  induction hw using Submodule.span_induction with
  | mem c hc' =>
    obtain ⟨a, ha, b, -, rfl⟩ := hc'
    rw [mul_sub, trace_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc a ha, sub_eq_zero,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, trace_mul_comm]
  | zero => simp
  | add a b _ _ ha hb => simp [mul_add, trace_add, ha, hb]
  | smul r a _ ha => simp [trace_smul, ha]

/-- **Self-adjoint Lie algebras without centre are semisimple.** -/
theorem LieSubalgebra.isKilling_of_conjTranspose_mem (L : LieSubalgebra ℂ (Matrix n n ℂ))
    (hstar : ∀ x ∈ L, xᴴ ∈ L) (hc : ∀ z ∈ L, (∀ w ∈ L, ⁅z, w⁆ = 0) → z = 0) :
    LieAlgebra.IsKilling ℂ L := by
  refine ⟨(LieSubmodule.eq_bot_iff _).2 fun z hz => ?_⟩
  let φ : L →ₗ[ℂ] EuclideanSpace ℂ (n × n) :=
    { toFun := fun x => WithLp.toLp 2 fun p => (x : Matrix n n ℂ) p.1 p.2
      map_add' := fun x y => by ext p; rfl
      map_smul' := fun c x => by ext p; rfl }
  have hinj : Function.Injective φ := fun x y h => Subtype.ext <| Matrix.ext fun i j =>
    congrArg (fun v : EuclideanSpace ℂ (n × n) => v (i, j)) h
  let e : L ≃ₗ[ℂ] φ.range := LinearEquiv.ofInjective φ hinj
  have hinner : ∀ x y : L, inner ℂ (φ x) (φ y) =
      ((x : Matrix n n ℂ)ᴴ * (y : Matrix n n ℂ)).trace := fun x y => by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fintype.sum_prod_type, Matrix.trace, diag_apply, Matrix.mul_apply,
      conjTranspose_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  let s : L := ⟨(z : Matrix n n ℂ)ᴴ, hstar _ z.2⟩
  have hT : LinearMap.trace ℂ L (LieAlgebra.ad ℂ L z ∘ₗ LieAlgebra.ad ℂ L s) = 0 := by
    rw [← killingForm_apply_apply, LieModule.traceForm_comm]
    exact (LieIdeal.mem_killingCompl ℂ L ⊤).1 hz s trivial
  set b := stdOrthonormalBasis ℂ φ.range
  rw [← LinearMap.trace_conj' _ e, LinearMap.trace_eq_sum_inner _ b] at hT
  have hsq : ∀ i, inner ℂ (b i)
      ((e.conj (LieAlgebra.ad ℂ L z ∘ₗ LieAlgebra.ad ℂ L s)) (b i)) =
      (((⁅s, e.symm (b i)⁆ : L) : Matrix n n ℂ)ᴴ *
        ((⁅s, e.symm (b i)⁆ : L) : Matrix n n ℂ)).trace := fun i => by
    set y := e.symm (b i) with hy
    have hb : b i = e y := (e.apply_symm_apply _).symm
    rw [Submodule.coe_inner, LinearEquiv.conj_apply_apply, hb, LinearEquiv.symm_apply_apply]
    simp only [e, LinearEquiv.ofInjective_apply, LinearMap.coe_comp, Function.comp_apply,
      LieAlgebra.ad_apply, hinner]
    set w : L := ⁅s, y⁆ with hw
    rw [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket, mul_sub, trace_sub]
    conv_rhs => rw [hw, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
      conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
      show (s : Matrix n n ℂ)ᴴ = z from conjTranspose_conjTranspose _,
      sub_mul, trace_sub]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_cycle (y : Matrix n n ℂ)ᴴ (w : Matrix n n ℂ)
      (z : Matrix n n ℂ)]
    rfl
  rw [Finset.sum_congr rfl fun i _ => hsq i] at hT
  have hzero : ∀ i, ⁅s, e.symm (b i)⁆ = 0 := fun i => Subtype.ext <|
    trace_conjTranspose_mul_self_eq_zero_iff.1 <|
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        (posSemidef_conjTranspose_mul_self _).trace_nonneg).1 hT i (Finset.mem_univ i)
  have had : LieAlgebra.ad ℂ L s = 0 :=
    (b.toBasis.map e.symm).ext fun i => by simpa using hzero i
  have hs : (z : Matrix n n ℂ)ᴴ = 0 := hc _ s.2 fun w hw =>
    congrArg Subtype.val (LinearMap.congr_fun had ⟨w, hw⟩)
  exact Subtype.ext (conjTranspose_eq_zero.1 hs)
