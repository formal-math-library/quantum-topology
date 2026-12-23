import Canon.Lemmas.LMO.TruncatedUnit
import Canon.Lemmas.FurtherNotions.GraphCoproduct.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The coproduct and the projections between truncated algebras

The algebra of trivalent graphs of degree at most `n` projects to the algebra of those of degree at
most `m`, for `m ≤ n`. Keeping only the empty graph on one side of the coproduct gives such a
projection. So a class whose coproduct is a product of two classes projects to a multiple of each
of them.

## Main definitions and results

* `FurtherNotions.GraphCoproduct.truncate`: the projections.
* `FurtherNotions.GraphCoproduct.map_truncate_truncatedCoproduct`: the empty graph on one side.
* `FurtherNotions.GraphCoproduct.truncate_eq_smul_of_truncatedCoproduct_eq`: the multiple.
-/

open scoped TensorProduct
open Jacobi Checks.ConnectedPart

noncomputable section

namespace FurtherNotions.GraphCoproduct

/-- The projection from the graphs of degree at most `n` to those of degree at most `m`. -/
def truncate (R : Type*) [CommRing R] {m n : ℕ} (h : m ≤ n) :
    Space.Truncated R n →ₐ[R] Space.Truncated R m :=
  Ideal.Quotient.factorₐ R (Ideal.span_mono fun _ ⟨k, hk, hD⟩ => ⟨k, by omega, hD⟩)

variable {R : Type*} [CommRing R]

/-- The projection of a class. -/
theorem truncate_mk {m n : ℕ} (h : m ≤ n) (x : Space R Empty) :
    truncate R h (Space.Truncated.mk R n x) = Space.Truncated.mk R m x :=
  rfl

/-- A connected graph has a vertex. -/
theorem mk_zero_eq_zero {x : Space R Empty} (hx : x ∈ connSubmodule R Empty) :
    Space.Truncated.mk R 0 x = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Space.Truncated.mk R 0).toLinearMap)).2 ?_ hx
  rintro _ ⟨n, D, ⟨⟨v | l⟩, -⟩, rfl⟩
  · exact Space.Truncated.mk_eq_zero_of_mem R (by have := v.isLt; omega)
      (Space.of_mem_trivalentPart R n D)
  · exact l.elim

/-- **The empty graph on one side of the coproduct** leaves the whole graph on the other side. -/
theorem map_truncate_truncatedCoproduct (m n : ℕ) (x : Space.Truncated R (m + n)) :
    Algebra.TensorProduct.map (truncate R (Nat.zero_le m)) (AlgHom.id R (Space.Truncated R n))
        (truncatedCoproduct R m n x) = 1 ⊗ₜ truncate R (Nat.le_add_left n m) x := by
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  let φ : Space R Empty →ₐ[R] Space.Truncated R 0 ⊗[R] Space.Truncated R n :=
    (Algebra.TensorProduct.map (truncate R (Nat.zero_le m)) (AlgHom.id R _)).comp
      ((truncatedCoproduct R m n).comp (Space.Truncated.mk R (m + n)))
  let ψ : Space R Empty →ₐ[R] Space.Truncated R 0 ⊗[R] Space.Truncated R n :=
    Algebra.TensorProduct.includeRight.comp (Space.Truncated.mk R n)
  change φ y = ψ y
  induction y using Space.induction_on with
  | h0 => simp only [map_zero]
  | hof k D =>
    refine of_mem R (S := AlgHom.equalizer φ ψ) (fun x hx => ?_) k D
    change Algebra.TensorProduct.map _ _ (Algebra.TensorProduct.map _ _ (coproduct R x)) = _
    rw [coproduct_of_mem_connSubmodule R hx, map_add, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, truncate_mk, mk_zero_eq_zero hx, TensorProduct.zero_tmul,
      zero_add, map_one, map_one]
    rfl
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul r x hx => simp only [map_smul, hx]

/-- **Classes whose coproduct is a product.** The projection to the graphs of the degrees of one
factor is this factor times the constant term of the other. -/
theorem truncate_eq_smul_of_truncatedCoproduct_eq {K : Type*} [Field K] {m n : ℕ}
    {a : Space.Truncated K (m + n)} {b : Space.Truncated K m} {c : Space.Truncated K n}
    (h : truncatedCoproduct K m n a = b ⊗ₜ c) {r : K}
    (hb : truncate K (Nat.zero_le m) b = r • 1) :
    truncate K (Nat.le_add_left n m) a = r • c := by
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective
    (LinearMap.toSpanSingleton K _ (1 : Space.Truncated K 0))
    (LinearMap.ker_toSpanSingleton K (Space.Truncated.one_ne_zero K 0))
  have h1 : φ 1 = 1 := by simpa using LinearMap.congr_fun hφ 1
  have h2 := map_truncate_truncatedCoproduct m n a
  rw [h, Algebra.TensorProduct.map_tmul, hb] at h2
  have h3 := congrArg (TensorProduct.lid K _ ∘ TensorProduct.map φ LinearMap.id) h2
  simpa [h1] using h3.symm

end FurtherNotions.GraphCoproduct

end
