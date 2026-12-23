import Canon.Lemmas.InvariantTheory.Comodule.Algebra
import Canon.Published3.CharacterStack.UniversalRepresentation
import Mathlib.RingTheory.Bialgebra.TensorProduct

/-!
# Conjugation of representations, on functions

An affine group scheme `G = Spec H` acts by conjugation on the homomorphisms from a group `Γ` to its
points. The map `(ρ, g) ↦ g⁻¹ ρ g` is given on functions by a map of algebras, which is
coassociative and counital.

## Main statements

* `Published3.CharacterStack.conjHom`: the map of algebras.
* `Published3.CharacterStack.map_comp_conjHom`: it is given by conjugation on points.
* `Published3.CharacterStack.coassoc_conjHom`, `Published3.CharacterStack.counit_conjHom`: the laws
  of an action.
-/

noncomputable section

open TensorProduct

namespace Published3.CharacterStack

open AffineGroup RepAlgebra

universe u v w

section Action

variable (k H A : Type*) [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing A] [Algebra k A]

/-- The projection `(a, g) ↦ g`, as a point of the group. -/
def rightPoint : Points k H (A ⊗[k] H) :=
  Points.of Algebra.TensorProduct.includeRight

/-- The pullback of functions under `(a, g, h) ↦ (a, g)`. -/
def pullFst : A ⊗[k] H →ₐ[k] A ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.map (AlgHom.id k A) Algebra.TensorProduct.includeLeft

/-- The pullback of functions under `(a, g, h) ↦ (a, h)`. -/
def pullSnd : A ⊗[k] H →ₐ[k] A ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.map (AlgHom.id k A) Algebra.TensorProduct.includeRight

/-- The pullback of functions under `(a, g, h) ↦ (a, g h)`. -/
def pullMul : A ⊗[k] H →ₐ[k] A ⊗[k] (H ⊗[k] H) :=
  Algebra.TensorProduct.map (AlgHom.id k A) (Bialgebra.comulAlgHom k H)

variable {k H A}

/-- The pullback of functions under `(a, g, h) ↦ (a g, h)`, for a map `(a, g) ↦ a g` given on
functions. -/
def pullAct (c : A →ₐ[k] A ⊗[k] H) : A ⊗[k] H →ₐ[k] A ⊗[k] (H ⊗[k] H) :=
  (Algebra.TensorProduct.assoc k k k A H H).toAlgHom.comp
    (Algebra.TensorProduct.map c (AlgHom.id k H))

/-- The product of the two projections to the group is the point `(a, g, h) ↦ g h`. -/
theorem map_pullMul_rightPoint : Points.map (pullMul k H A) (rightPoint k H A) =
    Points.map (pullFst k H A) (rightPoint k H A) *
      Points.map (pullSnd k H A) (rightPoint k H A) := by
  refine Points.ext fun h => ?_
  rw [Points.mul_hom]
  have h2 : ∀ t : H ⊗[k] H, (1 : A) ⊗ₜ[k] t = Algebra.TensorProduct.lmul' k
      (Algebra.TensorProduct.map (Points.map (pullFst k H A) (rightPoint k H A)).hom
        (Points.map (pullSnd k H A) (rightPoint k H A)).hom t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lmul'_apply_tmul]
      change _ = (1 : A) ⊗ₜ (a ⊗ₜ 1) * (1 : A) ⊗ₜ ((1 : H) ⊗ₜ b)
      simp
    | add a b ha hb => rw [tmul_add, ha, hb, map_add, map_add]
  exact h2 (Coalgebra.comul (R := k) h)

theorem assoc_tmul_one (t : A ⊗[k] H) :
    Algebra.TensorProduct.assoc k k k A H H (t ⊗ₜ[k] 1) = pullFst k H A t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => rw [add_tmul, map_add, map_add, ha, hb]

theorem pullAct_comp_includeLeft (c : A →ₐ[k] A ⊗[k] H) :
    (pullAct c).comp Algebra.TensorProduct.includeLeft = (pullFst k H A).comp c :=
  AlgHom.ext fun a => assoc_tmul_one (c a)

theorem map_pullAct_rightPoint (c : A →ₐ[k] A ⊗[k] H) :
    Points.map (pullAct c) (rightPoint k H A) = Points.map (pullSnd k H A) (rightPoint k H A) := by
  refine Points.ext fun h => ?_
  change Algebra.TensorProduct.assoc k k k A H H (c 1 ⊗ₜ h) = (1 : A) ⊗ₜ ((1 : H) ⊗ₜ h)
  rw [map_one]
  rfl

theorem pullFst_comp_includeLeft : (pullFst k H A).comp Algebra.TensorProduct.includeLeft =
    (pullMul k H A).comp Algebra.TensorProduct.includeLeft := by
  refine AlgHom.ext fun a => ?_
  change a ⊗ₜ[k] ((1 : H) ⊗ₜ[k] (1 : H)) = a ⊗ₜ Coalgebra.comul (R := k) (1 : H)
  rw [Bialgebra.comul_one]
  rfl

end Action

/-- Maps of algebras that agree on the universal representation are equal. -/
theorem algHom_ext_universalRep {k H Γ S : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
    [Group Γ] [CommRing S] [Algebra k S] {f f' : RepAlgebra k H Γ →ₐ[k] S}
    (h : ∀ γ, Points.map f (universalRep γ) = Points.map f' (universalRep γ)) : f = f' :=
  RepAlgebra.algHom_ext fun γ x => congrArg (fun g => Points.hom g x) (h γ)

variable (k : Type u) [CommRing k] (H : Type v) [CommRing H] [HopfAlgebra k H]
variable (Γ : Type w) [Group Γ]

/-- The map of functions given by the conjugation `(ρ, g) ↦ g⁻¹ ρ g` of representations. -/
def conjHom : RepAlgebra k H Γ →ₐ[k] RepAlgebra k H Γ ⊗[k] H :=
  eval ((MulAut.conj (rightPoint k H (RepAlgebra k H Γ))⁻¹).toMonoidHom.comp
    ((Points.map Algebra.TensorProduct.includeLeft).comp universalRep))

variable {k H Γ}

/-- The image of the conjugated universal representation under a map of algebras. -/
theorem map_comp_conjHom {S : Type*} [CommRing S] [Algebra k S]
    (f : RepAlgebra k H Γ ⊗[k] H →ₐ[k] S) (γ : Γ) :
    Points.map (f.comp (conjHom k H Γ)) (universalRep γ) =
      (Points.map f (rightPoint k H (RepAlgebra k H Γ)))⁻¹ *
        Points.map (f.comp Algebra.TensorProduct.includeLeft) (universalRep γ) *
          Points.map f (rightPoint k H (RepAlgebra k H Γ)) := by
  have h : Points.map (conjHom k H Γ) (universalRep γ) = (rightPoint k H (RepAlgebra k H Γ))⁻¹ *
      Points.map Algebra.TensorProduct.includeLeft (universalRep γ) *
        rightPoint k H (RepAlgebra k H Γ) := (map_eval_coordHom _ γ).trans (by simp)
  rw [Points.map_comp, h, map_mul, map_mul, map_inv, ← Points.map_comp]

variable (k H Γ)

/-- The conjugation by one is the identity. -/
theorem counit_conjHom :
    ((Algebra.TensorProduct.rid k k (RepAlgebra k H Γ)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (RepAlgebra k H Γ))
        (Bialgebra.counitAlgHom k H))).comp (conjHom k H Γ) = AlgHom.id k (RepAlgebra k H Γ) := by
  refine algHom_ext_universalRep fun γ => ?_
  have h1 : Points.map ((Algebra.TensorProduct.rid k k (RepAlgebra k H Γ)).toAlgHom.comp
      (Algebra.TensorProduct.map (AlgHom.id k (RepAlgebra k H Γ)) (Bialgebra.counitAlgHom k H)))
      (rightPoint k H (RepAlgebra k H Γ)) = 1 := by
    refine Points.ext fun h => ?_
    simp [rightPoint, Algebra.algebraMap_eq_smul_one]
  rw [map_comp_conjHom, h1, inv_one, one_mul, mul_one]
  refine Points.ext fun h => ?_
  simp

/-- The conjugation by a product is the composite of the conjugations. -/
theorem coassoc_conjHom : (pullAct (conjHom k H Γ)).comp (conjHom k H Γ) =
    (pullMul k H (RepAlgebra k H Γ)).comp (conjHom k H Γ) := by
  refine algHom_ext_universalRep fun γ => ?_
  rw [map_comp_conjHom, map_comp_conjHom, pullAct_comp_includeLeft, map_comp_conjHom,
    pullFst_comp_includeLeft, map_pullAct_rightPoint, map_pullMul_rightPoint, mul_inv_rev]
  simp only [mul_assoc]

end Published3.CharacterStack
