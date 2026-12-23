import Canon.Lemmas.JonesRep.PathModel
import Canon.Lemmas.Links3.FaceModel.Generator

/-!
# The path model of Aharonov, Jones and Landau as a face model

The walks of the path model are those on the line graph with the vertices `1, …, r - 1`, and its
braid matrices are the generators of the face model with the Boltzmann weights

`W l d r u = A √(λ_u λ_d) / λ_l` for `l = r`, plus `A⁻¹` for `u = d`.

* `Published3.FaceModel.lineAdj r`, `Published3.FaceModel.jonesWeight r`: the graph and the weights.
* `Published3.FaceModel.walkOfPath`: the walks of the path model are the walks on this graph.
* `Published3.FaceModel.generator_jonesWeight`: the generators are the braid matrices.
* `Published3.FaceModel.isUnitaryBraided_jonesWeight`: the face model is braided.
-/

namespace Published3.FaceModel

open JonesRep

/-- The line graph on the vertices `1, …, r - 1` among the numbers below `r`. -/
def lineAdj (r : ℕ) (v w : Fin r) : Prop :=
  (v : ℕ) ≠ 0 ∧ (w : ℕ) ≠ 0 ∧ ((v : ℕ) + 1 = w ∨ (w : ℕ) + 1 = v)

instance (r : ℕ) : DecidableRel (lineAdj r) := fun _ _ => by
  unfold lineAdj
  infer_instance

/-- The Boltzmann weights of the path model of Aharonov, Jones and Landau. -/
noncomputable def jonesWeight (r : ℕ) (x d y u : Fin r) : ℂ :=
  kauffmanA r * (if x = y then ((Real.sqrt (weight r u * weight r d) / weight r x : ℝ) : ℂ) else 0) +
    (kauffmanA r)⁻¹ * (if u = d then 1 else 0)

variable {r n ℓ : ℕ}

/-- The walks of the path model from `1` to `ℓ` are the walks of the face model on the line
graph. -/
def walkOfPath (h1 : 1 < r) (hℓ : ℓ < r) :
    JonesRep.Path r n ℓ ≃ Walk (lineAdj r) n ⟨1, h1⟩ ⟨ℓ, hℓ⟩ where
  toFun p := ⟨p.1, Fin.ext p.2.1, Fin.ext p.2.2.1, fun j =>
    ⟨p.2.2.2.1 _, p.2.2.2.1 _, p.2.2.2.2 j⟩⟩
  invFun p := ⟨p.1, congrArg Fin.val p.2.1, congrArg Fin.val p.2.2.1, fun j => by
    induction j using Fin.cases with
    | zero => exact (congrArg Fin.val p.2.1).trans_ne one_ne_zero
    | succ j => exact (p.2.2.2 j).2.1, fun j => (p.2.2.2 j).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The generators of the face model with the weights of Aharonov, Jones and Landau are the braid
matrices of the path model. -/
theorem generator_jonesWeight (h1 : 1 < r) (hℓ : ℓ < r) (i : Fin (n - 1)) :
    generator (lineAdj r) (jonesWeight r) n ⟨1, h1⟩ ⟨ℓ, hℓ⟩ i =
      (braidMatrix r n ℓ i).submatrix (walkOfPath h1 hℓ).symm (walkOfPath h1 hℓ).symm := by
  ext1 p q
  obtain ⟨p, rfl⟩ := (walkOfPath h1 hℓ).surjective p
  obtain ⟨q, rfl⟩ := (walkOfPath h1 hℓ).surjective q
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply, braidMatrix,
    Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    smul_eq_mul, Matrix.one_apply]
  by_cases h : ∀ j : Fin (n + 1), (j : ℕ) ≠ i + 1 → p.1 j = q.1 j
  · rw [generator_of_forall (p := walkOfPath h1 hℓ p) (q := walkOfPath h1 hℓ q) _ i h]
    have hpq : p = q ↔ p.1 ⟨i + 1, by omega⟩ = q.1 ⟨i + 1, by omega⟩ := by
      refine ⟨fun h' => by rw [h'], fun h' => Subtype.ext (funext fun j => ?_)⟩
      by_cases hj : (j : ℕ) = i + 1
      · rwa [show j = ⟨i + 1, by omega⟩ from Fin.ext hj]
      · exact h j hj
    have hv : ∀ k (hk : k < n + 1), q.vertex k = (q.1 ⟨k, hk⟩ : ℕ) := fun k hk => q.vertex_eq hk
    have ht : tl r n ℓ i p q = if q.1 ⟨i, by omega⟩ = q.1 ⟨i + 2, by omega⟩ then
        Real.sqrt (weight r (p.1 ⟨i + 1, by omega⟩) * weight r (q.1 ⟨i + 1, by omega⟩)) /
          weight r (q.1 ⟨i, by omega⟩) else 0 := by
      unfold tl
      rw [hv i (by omega), hv (i + 2) (by omega), hv (i + 1) (by omega),
        p.vertex_eq (j := i + 1) (by omega)]
      exact if_congr ⟨fun h' => Fin.ext h'.2, fun h' => ⟨h, congrArg Fin.val h'⟩⟩ rfl rfl
    rw [ht, jonesWeight, apply_ite Complex.ofReal, Complex.ofReal_zero]
    congr 2
    exact if_congr hpq.symm rfl rfl
  · have hpq : p ≠ q := fun h' => h fun j _ => by rw [h']
    have ht : tl r n ℓ i p q = 0 := if_neg fun h' => h h'.1
    rw [ht, if_neg hpq, Complex.ofReal_zero, mul_zero, mul_zero, add_zero]
    exact if_neg h

/-- The path model of Aharonov, Jones and Landau is a braided face model. -/
theorem isUnitaryBraided_jonesWeight (h1 : 1 < r) (hℓ : ℓ < r) :
    IsUnitaryBraided (lineAdj r) (jonesWeight r) n ⟨1, h1⟩ ⟨ℓ, hℓ⟩ where
  unitary i := by
    rw [generator_jonesWeight, Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, ← Matrix.star_eq_conjTranspose,
      braidMatrix_mul_star, Matrix.submatrix_one_equiv]
  braid i j h := by
    simp only [generator_jonesWeight, Matrix.submatrix_mul_equiv, braidMatrix_braid h.symm]

end Published3.FaceModel
