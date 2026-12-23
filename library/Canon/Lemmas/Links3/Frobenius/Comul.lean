import Canon.Lemmas.Frobenius.CentralTensor
import Canon.Lemmas.Frobenius.Copairing
import Canon.RingTheory.Frobenius.Comultiplication

/-!
# The comultiplication of a Frobenius triple

For a Frobenius triple `(A, ε, e)` the library also has the maps `LinearMap.frobeniusCopairing ε`
and `LinearMap.frobeniusComul ε`, which choose a copairing for `ε`.

* `Published3.Frobenius.frobeniusCopairing_one`: the chosen copairing is `e`.
* `Published3.Frobenius.frobeniusComul_apply`: the comultiplication is `a ↦ (a ⊗ 1) e`.
-/

open scoped TensorProduct

namespace Published3.Frobenius

open _root_.Frobenius

variable {k M A : Type*} [CommRing k] [AddCommMonoid M] [Module k M] [Ring A] [Algebra k A]

/-- The left snake of a form and a map `γ : k → M ⊗ M` is the left contraction of `γ 1`. -/
theorem leftSnake_eq (b : M →ₗ[k] M →ₗ[k] k) (γ : k →ₗ[k] M ⊗[k] M) :
    LinearMap.leftSnake b γ = leftContraction b (γ 1) := by
  ext v
  simp only [LinearMap.leftSnake, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.rid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  induction γ 1 using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, leftContraction_add, hx, hy,
      LinearMap.add_apply]

/-- The right snake of a form and a map `γ : k → M ⊗ M` is the right contraction of `γ 1`. -/
theorem rightSnake_eq (b : M →ₗ[k] M →ₗ[k] k) (γ : k →ₗ[k] M ⊗[k] M) :
    LinearMap.rightSnake b γ = rightContraction b (γ 1) := by
  ext v
  simp only [LinearMap.rightSnake, LinearMap.comp_apply, LinearEquiv.coe_coe,
    TensorProduct.lid_symm_apply, TensorProduct.map_tmul, LinearMap.id_apply]
  induction γ 1 using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, rightContraction_add, hx, hy,
      LinearMap.add_apply]

/-- The copairing chosen for the counit of a Frobenius triple is that of the triple. -/
theorem frobeniusCopairing_one {ε : A →ₗ[k] k} {e : A ⊗[k] A} (h : IsFrobeniusTriple ε e) :
    LinearMap.frobeniusCopairing ε 1 = e := by
  obtain ⟨hr, hl⟩ := (snakeRelations_iff _ _).1 h.snakeRelations
  have he : LinearMap.toSpanSingleton k (A ⊗[k] A) e 1 = e := one_smul k e
  have hn : ((LinearMap.mul k A).compr₂ ε).IsNondegenerate :=
    ⟨⟨LinearMap.toSpanSingleton k _ e, by rw [leftSnake_eq, he, hl]⟩,
      ⟨LinearMap.toSpanSingleton k _ e, by rw [rightSnake_eq, he, hr]⟩⟩
  rw [LinearMap.frobeniusCopairing, dif_pos hn]
  have hγ := leftSnake_eq _ hn.1.choose ▸ hn.1.choose_spec
  have := rTensor_rightContraction_eq_lTensor_leftContraction ((LinearMap.mul k A).compr₂ ε) e
    (hn.1.choose 1)
  rwa [hr, hγ, LinearMap.rTensor_id, LinearMap.lTensor_id] at this

/-- The comultiplication chosen for the counit of a Frobenius triple is `a ↦ (a ⊗ 1) e`. -/
theorem frobeniusComul_apply {ε : A →ₗ[k] k} {e : A ⊗[k] A} (h : IsFrobeniusTriple ε e) (a : A) :
    LinearMap.frobeniusComul ε a = (a ⊗ₜ[k] (1 : A)) * e := by
  rw [← CentralTensor.mul'_rTensor_assoc_symm_tmul, ← frobeniusCopairing_one h]
  rfl

end Published3.Frobenius
