/-
Associativity of products of Hamiltonian algebras of powers of one group.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Associativity
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Interface
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Product

/-!
# Associativity of products

The rebracketing of a threefold tensor product is an isomorphism of the products.

## Main results

* `GarsideBaxter.MooreTachikawa.prod_assoc`: the associativity.
-/

noncomputable section

open TensorProduct
open HamiltonianAlgebra (isomorphic_iff)

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α β γ : Type}

/-- Products are associative. -/
theorem prod_assoc (X : HamiltonianAlgebra fun _ : α ↦ G) (Y : HamiltonianAlgebra fun _ : β ↦ G)
    (W : HamiltonianAlgebra fun _ : γ ↦ G) :
    (prod (prod X Y) W).Isomorphic ((prod X (prod Y W)).reindex (Equiv.sumAssoc α β γ)) := by
  let R := TensorProduct.rotate X.carrier Y.carrier W.carrier
  let E : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] W.carrier ≃ₐ[ℂ]
      X.carrier ⊗[ℂ] (Y.carrier ⊗[ℂ] W.carrier) :=
    R.trans (Algebra.TensorProduct.comm ℂ (Y.carrier ⊗[ℂ] W.carrier) X.carrier)
  have hmap : ∀ (f : X.carrier →ₐ[ℂ] X.carrier) (g : Y.carrier →ₐ[ℂ] Y.carrier)
      (h : W.carrier →ₐ[ℂ] W.carrier) z,
      E (Algebra.TensorProduct.map (Algebra.TensorProduct.map f g) h z) =
        Algebra.TensorProduct.map f (Algebra.TensorProduct.map g h) (E z) := fun f g h z ↦
    (congrArg (Algebra.TensorProduct.comm ℂ (Y.carrier ⊗[ℂ] W.carrier) X.carrier)
      (TensorProduct.rotate_map f g h z)).trans
      (DFunLike.congr_fun (Algebra.TensorProduct.ext' fun u v ↦ rfl :
        (Algebra.TensorProduct.comm ℂ (Y.carrier ⊗[ℂ] W.carrier) X.carrier).toAlgHom.comp
          (Algebra.TensorProduct.map (Algebra.TensorProduct.map g h) f) =
            (Algebra.TensorProduct.map f (Algebra.TensorProduct.map g h)).comp
              (Algebra.TensorProduct.comm ℂ (Y.carrier ⊗[ℂ] W.carrier) X.carrier).toAlgHom) (R z))
  refine isomorphic_iff.2 ⟨E, fun u v ↦ (congrArg (Algebra.TensorProduct.comm ℂ _ _)
    (TensorProduct.rotate_bracket X.poisson Y.poisson W.poisson u v)).trans
      (PoissonAlgebra.comm_tensorProduct_bracket (Y.poisson.tensorProduct W.poisson) X.poisson _ _),
    ?_, ?_⟩
  · rintro ((a | b) | c) g u
    · show E _ = ((prod X (prod Y W)).action (.inl a)).act g (E u)
      rw [prod_act_inl, prod_act_inl, prod_act_inl]
      exact (hmap _ _ _ u).trans (DFunLike.congr_fun (congrArg (Algebra.TensorProduct.map _)
        Algebra.TensorProduct.map_id) _)
    · show E _ = ((prod X (prod Y W)).action (.inr (.inl b))).act g (E u)
      rw [prod_act_inl, prod_act_inr, prod_act_inr, prod_act_inl]
      exact hmap _ _ _ u
    · show E _ = ((prod X (prod Y W)).action (.inr (.inr c))).act g (E u)
      rw [prod_act_inr, prod_act_inr, prod_act_inr]
      have h : Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) (AlgHom.id ℂ Y.carrier) =
          AlgHom.id ℂ (X.carrier ⊗[ℂ] Y.carrier) := Algebra.TensorProduct.map_id
      let u' : (X.carrier ⊗[ℂ] Y.carrier) ⊗[ℂ] W.carrier := u
      show E (Algebra.TensorProduct.map (AlgHom.id ℂ (X.carrier ⊗[ℂ] Y.carrier))
        ((W.action c).act g) u') = _
      rw [← h]
      exact hmap _ _ _ u'
  · rintro ((a | b) | c) ξ
    · show E _ = ((prod X (prod Y W)).action (.inl a)).comoment ξ
      rw [prod_comoment_inl, prod_comoment_inl, prod_comoment_inl]
      exact congrArg (Algebra.TensorProduct.comm ℂ _ _) (TensorProduct.rotate_tmul _ _ _)
    · show E _ = ((prod X (prod Y W)).action (.inr (.inl b))).comoment ξ
      rw [prod_comoment_inl, prod_comoment_inr, prod_comoment_inr, prod_comoment_inl]
      exact congrArg (Algebra.TensorProduct.comm ℂ _ _) (TensorProduct.rotate_tmul _ _ _)
    · show E _ = ((prod X (prod Y W)).action (.inr (.inr c))).comoment ξ
      rw [prod_comoment_inr, prod_comoment_inr, prod_comoment_inr]
      exact congrArg (Algebra.TensorProduct.comm ℂ _ _) (TensorProduct.rotate_tmul _ _ _)

end GarsideBaxter.MooreTachikawa
