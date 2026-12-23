/-
The product of Hamiltonian algebras of powers of one group.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Power
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Action
import Mathlib.RingTheory.FiniteStability

/-!
# Products of Hamiltonian algebras of powers of a group

The tensor product of Hamiltonian algebras of `G^α` and `G^β` is one of `G^(α ⊕ β)`.

## Main definitions

* `GarsideBaxter.MooreTachikawa.prod X Y`: the product.
* `GarsideBaxter.MooreTachikawa.point G α`: the point, for an empty index type `α`.

## Main results

* `GarsideBaxter.MooreTachikawa.finiteType_prod`: products keep finite type.
-/

noncomputable section

open TensorProduct

namespace GarsideBaxter.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α β : Type}

/-- The product of Hamiltonian algebras of `G^α` and of `G^β`. -/
def prod (X : HamiltonianAlgebra fun _ : α ↦ G) (Y : HamiltonianAlgebra fun _ : β ↦ G) :
    HamiltonianAlgebra fun _ : α ⊕ β ↦ G where
  carrier := X.carrier ⊗[ℂ] Y.carrier
  poisson := X.poisson.tensorProduct Y.poisson
  action
    | .inl a => (X.action a).tensor (HamiltonianAction.trivial Y.poisson G)
    | .inr b => (HamiltonianAction.trivial X.poisson G).tensor (Y.action b)
  act_comm := by
    rintro (a | b) (a' | b') hne g h x <;>
      simp only [HamiltonianAction.tensor_act] <;>
      induction x using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u v =>
        simp only [Algebra.TensorProduct.map_tmul, HamiltonianAction.trivial_act] <;>
          first
            | rw [X.act_comm a a' (fun e ↦ hne (congrArg Sum.inl e))]
            | rw [Y.act_comm b b' (fun e ↦ hne (congrArg Sum.inr e))]
  act_comoment := by
    rintro (a | b) (a' | b') hne g ξ <;>
      simp only [HamiltonianAction.tensor_act, HamiltonianAction.tensor_comoment,
        HamiltonianAction.trivial_comoment, tmul_zero, zero_tmul, add_zero, zero_add,
        Algebra.TensorProduct.map_tmul, map_one, HamiltonianAction.trivial_act]
    · rw [X.act_comoment a a' (fun e ↦ hne (congrArg Sum.inl e))]
    · rw [Y.act_comoment b b' (fun e ↦ hne (congrArg Sum.inr e))]

variable {X : HamiltonianAlgebra fun _ : α ↦ G} {Y : HamiltonianAlgebra fun _ : β ↦ G}

/-- A factor on the left acts on the left. -/
theorem prod_act_inl (a : α) (g : G.Point) :
    ((prod X Y).action (.inl a)).act g =
      Algebra.TensorProduct.map ((X.action a).act g) (AlgHom.id ℂ Y.carrier) :=
  (HamiltonianAction.tensor_act _ _ g).trans
    (congrArg (Algebra.TensorProduct.map _) (AlgHom.ext (HamiltonianAction.trivial_act g)))

/-- A factor on the right acts on the right. -/
theorem prod_act_inr (b : β) (g : G.Point) :
    ((prod X Y).action (.inr b)).act g =
      Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) ((Y.action b).act g) :=
  (HamiltonianAction.tensor_act _ _ g).trans
    (congrArg (Algebra.TensorProduct.map · _) (AlgHom.ext (HamiltonianAction.trivial_act g)))

/-- The comoment map of a factor on the left. -/
theorem prod_comoment_inl (a : α) (ξ : G.LieAlg) :
    ((prod X Y).action (.inl a)).comoment ξ = (X.action a).comoment ξ ⊗ₜ (1 : Y.carrier) :=
  (congrArg (_ + ·) (tmul_zero Y.carrier (1 : X.carrier))).trans (add_zero _)

/-- The comoment map of a factor on the right. -/
theorem prod_comoment_inr (b : β) (ξ : G.LieAlg) :
    ((prod X Y).action (.inr b)).comoment ξ = (1 : X.carrier) ⊗ₜ (Y.action b).comoment ξ :=
  (congrArg (· + _) (zero_tmul X.carrier (1 : Y.carrier))).trans (zero_add _)

/-- The bracket of two functions of the left factor. -/
theorem prod_bracket_inl (p q : X.carrier) :
    (prod X Y).poisson.bracket (p ⊗ₜ (1 : Y.carrier)) (q ⊗ₜ (1 : Y.carrier)) =
      X.poisson.bracket p q ⊗ₜ (1 : Y.carrier) := by
  refine (PoissonAlgebra.tensorProductBracket_tmul _ _ p q 1 1).trans ?_
  rw [Y.poisson.bracket_self, tmul_zero, add_zero, mul_one]

/-- The bracket of two functions of the right factor. -/
theorem prod_bracket_inr (c d : Y.carrier) :
    (prod X Y).poisson.bracket ((1 : X.carrier) ⊗ₜ c) ((1 : X.carrier) ⊗ₜ d) =
      (1 : X.carrier) ⊗ₜ Y.poisson.bracket c d := by
  refine (PoissonAlgebra.tensorProductBracket_tmul _ _ 1 1 c d).trans ?_
  rw [X.poisson.bracket_self, zero_tmul, zero_add, mul_one]

/-- The two factors commute. -/
theorem prod_bracket_inl_inr (p : X.carrier) (c : Y.carrier) :
    (prod X Y).poisson.bracket (p ⊗ₜ (1 : Y.carrier)) ((1 : X.carrier) ⊗ₜ c) = 0 := by
  have hp : X.poisson.bracket p 1 = 0 := by simpa using X.poisson.leibniz p 1 1
  have hc : Y.poisson.bracket 1 c = 0 := by
    simpa using Y.poisson.bracket_skew_and_leibniz.2 1 1 c
  refine (PoissonAlgebra.tensorProductBracket_tmul _ _ p 1 1 c).trans ?_
  rw [hp, hc, zero_tmul, tmul_zero, add_zero]
  rfl

/-- A product of algebras of finite type is of finite type. -/
theorem finiteType_prod {X : HamiltonianAlgebra fun _ : α ↦ G}
    {Y : HamiltonianAlgebra fun _ : β ↦ G} [Algebra.FiniteType ℂ X.carrier]
    [Algebra.FiniteType ℂ Y.carrier] : Algebra.FiniteType ℂ (prod X Y).carrier :=
  show Algebra.FiniteType ℂ (X.carrier ⊗[ℂ] Y.carrier) from
    Algebra.FiniteType.trans (S := X.carrier) inferInstance inferInstance

variable (G α) in
/-- The point, a Hamiltonian algebra of no group. -/
def point [IsEmpty α] : HamiltonianAlgebra fun _ : α ↦ G where
  carrier := ℂ
  poisson :=
    { bracket := 0
      bracket_self := by simp
      leibniz := by simp
      jacobi := by simp }
  action i := isEmptyElim i
  act_comm i := isEmptyElim i
  act_comoment i := isEmptyElim i

end GarsideBaxter.MooreTachikawa
