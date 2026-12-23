import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Norm.SmashStep
import Canon.Published3.Hopf.SmashProjection

/-!
# Smash products with finite groups

`GarsideBaxter.FiniteGeneration.SmashData` presents a bialgebra over a field as the smash product of
a bialgebra with a finite group. This is the official smash product: there the action of the group
is multiplicative, which follows from the other conditions.

## Main results

* `Published3.Links.SmashProduct.equiv`: the two structures have the same data.
* `Published3.Links.SmashProduct.proj_eq`: the projections onto the group algebra agree.
-/

universe u

open GarsideBaxter.FiniteGeneration

namespace Published3.Links.SmashProduct

section

variable {k K A Γ : Type*} [Field k] [Ring K] [Bialgebra k K] [Ring A] [Bialgebra k A] [Group Γ]
  [Fintype Γ]

/-- The coefficient of a group element is determined by the product. -/
theorem incl_mul_point_injective (D : SmashData k K A Γ) (g : Γ) :
    Function.Injective fun x => D.incl x * D.point g := by
  classical
  intro x y h
  have := @D.bijective.1 (Pi.single g x) (Pi.single g y) ?_
  · simpa using congrFun this g
  · simp only
    rw [Finset.sum_eq_single g, Finset.sum_eq_single g]
    all_goals simp +contextual [h]

/-- **Smash products with finite groups agree.** A smash product in the sense of the proofs is one
in the official sense, with the same inclusion, the same group elements and the same action. -/
def equiv : SmashData k K A Γ ≃ Published3.SmashProduct k K A Γ where
  toFun D :=
    { action :=
        { toFun := D.act
          map_one' := by
            ext x
            exact incl_mul_point_injective D 1 ((D.point_mul_incl 1 x).symm.trans (by simp))
          map_mul' := fun g h => by
            ext x
            refine incl_mul_point_injective D (g * h) ((D.point_mul_incl (g * h) x).symm.trans ?_)
            simp only [BialgHom.mul_apply, map_mul]
            rw [mul_assoc, D.point_mul_incl, ← mul_assoc, D.point_mul_incl, mul_assoc] }
      incl := D.incl
      elt :=
        { toFun := fun g => ⟨D.point g, D.isGroupLikeElem_point g⟩
          map_one' := by ext; simp
          map_mul' := fun g h => by ext; simp }
      elt_mul_incl := D.point_mul_incl
      bijective_sum := by
        convert D.bijective.comp Finsupp.equivFunOnFinite.bijective using 1
        funext f
        exact Finsupp.sum_fintype _ _ fun g => by simp }
  invFun S :=
    { incl := S.incl
      point := (GroupLike.valMonoidHom (R := k) (A := A)).comp S.elt
      isGroupLikeElem_point := fun g => (S.elt g).2
      act := S.action
      point_mul_incl := S.elt_mul_incl
      bijective := by
        convert S.bijective_sum.comp Finsupp.equivFunOnFinite.symm.bijective using 1
        funext f
        exact (Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm f)
          (fun g x => S.incl x * (S.elt g : A)) fun g => by simp).symm }
  left_inv _ := rfl
  right_inv _ := rfl

end

/-- **The projections onto the group algebra agree.** -/
theorem proj_eq {k K A Γ : Type u} [Field k] [Ring K] [Bialgebra k K] [Ring A] [Bialgebra k A]
    [Group Γ] [Fintype Γ] (D : SmashData k K A Γ) : D.proj = (equiv D).projection :=
  BialgHom.ext fun a => LinearMap.congr_fun ((equiv D).linearMap_ext fun g x =>
    (D.projLinear_mul x g).trans ((equiv D).counitCoeff_mulElt g x).symm) a

end Published3.Links.SmashProduct
