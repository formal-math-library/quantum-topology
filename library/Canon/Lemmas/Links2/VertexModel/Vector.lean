/-
The vertex models of the vector representations are given by braiding data.
-/
import Canon.Lemmas.BMW.VectorDatum
import Canon.Lemmas.Links2.VertexModel.Datum
import Canon.Published2.VertexModel.VectorRepresentation

/-!
# The vertex models of the vector representations and their braiding data

* `Published2.VertexModel.vectorRepresentation_eq_ofWeights`: the weights of the vertex model of a
  vector representation are the coordinates of the braiding datum.
-/

namespace Published2.VertexModel

open YangBaxter BMW

variable {K : Type*} [Field K] {ε : ℤˣ} {N : ℕ} {q : K} {d : Datum K K (Fin N)}

/-- The inverse of the braiding of a vector representation. -/
theorem inv_vectorBraiding (h : IsVector ε N q d) (x y u v : Fin N) :
    (vectorBraiding ε N q)⁻¹ (x, y) (u, v) = datumInv d x y u v := by
  have e : vectorBraiding ε N q * Matrix.of (fun a b => datumInv d a.1 a.2 b.1 b.2) = 1 := by
    ext ⟨x, y⟩ ⟨u, v⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, ← h.X_eq, Matrix.of_apply,
      sum_X_mul_datumInv, Matrix.one_apply, Prod.mk.injEq]
  rw [Matrix.inv_eq_right_inv e, Matrix.of_apply]

/-- The weights of the vertex model of a vector representation are the coordinates of its braiding
datum. -/
theorem vectorRepresentation_eq_ofWeights (h : IsVector ε N q d) :
    vectorRepresentation ε N q = ofWeights d.D d.C d.X (datumInv d) := by
  have e : vectorRepresentation ε N q =
    ofWeights (fun i j => if j = Fin.rev i then (vectorWeight ε N q i)⁻¹ else 0)
      (fun i j => if i = Fin.rev j then vectorWeight ε N q j else 0)
      (fun x y u v => vectorBraiding ε N q (x, y) (u, v))
      fun x y u v => (vectorBraiding ε N q)⁻¹ (x, y) (u, v) := rfl
  rw [e]
  congr 1
  · ext i j
    exact (h.D_eq i j).symm
  · ext i j
    exact (h.C_eq i j).symm
  · ext x y u v
    exact (h.X_eq x y u v).symm
  · ext x y u v
    exact inv_vectorBraiding h x y u v

end Published2.VertexModel
