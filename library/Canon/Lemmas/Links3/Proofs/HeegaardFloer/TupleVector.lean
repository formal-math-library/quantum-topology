import Canon.Lemmas.HeegaardFloer.DivisorLift
import Canon.Published3.LinearAlgebra.SymProjectiveLine
import Mathlib.LinearAlgebra.Lagrange

/-!
# The vector of an unordered tuple of points of the projective line

`HeegaardFloer.DivisorLift.tupleVec` sends `d` vectors of `ℂ²` to a vector of `ℂ^(d+1)`.  On lines
it is the official identification of the symmetric product of the projective line with projective
`d`-space, where a polynomial of degree at most `d` is given by its values at `0, …, d`.

## Main result

* `Published3.Links.TupleVector.map_symProjectiveLineEquiv`
-/

open Polynomial HeegaardFloer
open scoped LinearAlgebra.Projectivization

namespace Published3.Links.TupleVector

/-- The values at `0, …, d` of a polynomial of degree at most `d`. -/
noncomputable def values (d : ℕ) : degreeLT ℂ (d + 1) →ₗ[ℂ] Fin (d + 1) → ℂ :=
  LinearMap.pi fun i => (leval ((i : ℕ) : ℂ)).comp (Submodule.subtype _)

/-- The values at `0, …, d` determine the polynomial. -/
theorem values_injective (d : ℕ) : Function.Injective (values d) := by
  refine (injective_iff_map_eq_zero _).2 fun q hq => Subtype.ext ?_
  refine eq_zero_of_degree_lt_of_eval_index_eq_zero (v := fun i : Fin (d + 1) => ((i : ℕ) : ℂ))
    Finset.univ (fun i _ j _ h => Fin.ext (Nat.cast_injective h)) ?_ fun i _ => congrFun hq i
  simpa using mem_degreeLT.1 q.2

/-- **The vector of a tuple** of vectors spans the line that belongs to the unordered tuple of their
lines. -/
theorem map_symProjectiveLineEquiv {d : ℕ} (v : Fin d → {v : ℂ × ℂ // v ≠ 0}) :
    Projectivization.map (values d) (values_injective d)
        (symProjectiveLineEquiv ℂ d (LinearFormProduct.tuple v)) =
      .mk ℂ (DivisorLift.tupleVec fun i => (v i).1)
        (DivisorLift.tupleVec_ne_zero fun i => (v i).2) := by
  obtain ⟨q, hq, h, h'⟩ := LinearFormProduct.toForm_tuple v
  have hv : values d q = DivisorLift.tupleVec fun i => (v i).1 := by
    funext i
    show (q : ℂ[X]).eval ((i : ℕ) : ℂ) = _
    rw [h, eval_prod, DivisorLift.tupleVec]
    exact Finset.prod_congr rfl fun j _ => by simp [mul_comm (v j).1.2]
  refine (congrArg _ h').trans ?_
  simp only [Projectivization.map_mk, hv]

end Published3.Links.TupleVector
