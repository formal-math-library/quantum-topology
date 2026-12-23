/-
Reading a leg of a Hamiltonian algebra through conjugate involutions.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Twist
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism

/-!
# Conjugate twists

The points of a group act on a Hamiltonian algebra by automorphisms.  So a leg read through an
involution, and the same leg read through the involution followed by a conjugation, give isomorphic
Hamiltonian algebras.

## Main results

* `FurtherTheory.GinzburgKazhdan.act_act`: acting twice is acting by the product.
* `FurtherTheory.GinzburgKazhdan.isomorphic_twist_of_conjugation`: the isomorphism.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule WithConv GarsideBaxter.MooreTachikawa
open HamiltonianAlgebra (isomorphic_iff)

namespace FurtherTheory.GinzburgKazhdan

variable {G : ComplexAlgebraicGroup}

/-- The points act: acting twice is acting by the product. -/
theorem act_act {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    (a : HamiltonianAction P G) (g h : G.Point) (x : A) :
    a.act g (a.act h x) = a.act (toConv g * toConv h).ofConv x := by
  simp only [HamiltonianAction.act_apply, formAction_apply]
  rw [← rid_lTensor_rTensor a.coaction.coact h.toLinearMap, rid_lTensor_tensor,
    assoc_rTensor_coact, ← LinearMap.lTensor_comp_apply, ← LinearMap.lTensor_comp_apply]
  congr 3
  refine LinearMap.ext fun f ↦ ?_
  rw [AlgHom.toLinearMap_apply, AlgHom.convMul_apply]
  simp only [LinearMap.comp_apply]
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul u v => simp [mul_comm]

/-- The unit acts trivially. -/
theorem act_one {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    (a : HamiltonianAction P G) (x : A) : a.act (1 : WithConv G.Point).ofConv x = x := by
  rw [HamiltonianAction.act_apply]
  exact rid_lTensor_counit_coact a.coaction x

/-- A point acts by an automorphism. -/
def actEquiv {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}
    (a : HamiltonianAction P G) (g : G.Point) : A ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom (a.act g) (a.act (pointInv g))
    (AlgHom.ext fun x ↦ by
      rw [AlgHom.comp_apply, act_act, toConv_pointInv, mul_inv_cancel, act_one]; rfl)
    (AlgHom.ext fun x ↦ by
      rw [AlgHom.comp_apply, act_act, toConv_pointInv, inv_mul_cancel, act_one]; rfl)

variable {α : Type}

/-- A leg read through an involution or through a conjugate of it gives isomorphic algebras. -/
theorem isomorphic_twist_of_conjugation [DecidableEq α] {θ θ' : GroupInvolution G} {u : G.Point}
    (hu : ∀ f, θ'.hom f = pointConjugation u (θ.hom f)) (X : HamiltonianAlgebra fun _ : α ↦ G)
    (j : α) : (twist θ X fun i ↦ decide (i = j)).Isomorphic
      (twist θ' X fun i ↦ decide (i = j)) := by
  have hmul : ∀ g h : G.Point, toConv (θ.point (toConv g * toConv h).ofConv) =
      toConv (θ.point g) * toConv (θ.point h) := fun g h ↦
    ofConv_injective (AlgHom.convMul_comp_bialgHom_distrib (toConv g) (toConv h) θ.hom)
  have hpoint : ∀ g : G.Point, toConv (θ'.point g) * toConv (θ.point u) =
      toConv (θ.point u) * toConv (θ.point g) := fun g ↦ by
    have h : θ'.point g = θ.point (toConv (toConv u * toConv g).ofConv *
        toConv (pointInv u)).ofConv := AlgHom.ext fun f ↦ by
      rw [θ'.point_apply, hu]
      exact apply_pointConjugation u (toConv g.toLinearMap) (θ.hom f)
    rw [h, hmul, ← θ.pointInv_point, toConv_pointInv, inv_mul_cancel_right, hmul]
  have hlie : ∀ ξ, PointDerivation.adjoint (θ.point u) (θ.lie ξ) = θ'.lie ξ := fun ξ ↦ by
    rw [← θ.lie_adjoint]
    refine PointDerivation.ext fun f ↦ ?_
    rw [θ.toForm_lie, θ'.toForm_lie, PointDerivation.adjoint_apply, hu]
  have hact : ∀ i g x, (X.action j).act (θ.point u) ((twistIf θ (decide (i = j)) (X.action i)).act
      g x) = (twistIf θ' (decide (i = j)) (X.action i)).act g ((X.action j).act (θ.point u) x) :=
    fun i g x ↦ by
      rw [twistIf_act, twistIf_act]
      by_cases hij : i = j
      · subst hij
        simp only [decide_true, cond_true]
        rw [act_act, act_act, hpoint]
      · simp only [hij, decide_false, cond_false]
        exact X.act_comm j i (Ne.symm hij) _ _ _
  have hmom : ∀ i ξ, (X.action j).act (θ.point u) ((twistIf θ (decide (i = j))
      (X.action i)).comoment ξ) = (twistIf θ' (decide (i = j)) (X.action i)).comoment ξ :=
    fun i ξ ↦ by
      rw [twistIf_comoment, twistIf_comoment]
      by_cases hij : i = j
      · subst hij
        simp only [decide_true, cond_true]
        rw [← hlie]
        exact (X.action i).act_comoment_adjoint _ _
      · simp only [hij, decide_false, cond_false]
        exact X.act_comoment j i (Ne.symm hij) _ _
  exact isomorphic_iff.2 ⟨(AlgEquiv.refl : (twist θ X fun i ↦ decide (i = j)).carrier ≃ₐ[ℂ]
    X.carrier).trans ((actEquiv (X.action j) (θ.point u)).trans (AlgEquiv.refl : X.carrier ≃ₐ[ℂ]
      (twist θ' X fun i ↦ decide (i = j)).carrier)),
    (X.action j).act_bracket_apply (θ.point u), hact, hmom⟩

end FurtherTheory.GinzburgKazhdan

end
