import Canon.Lemmas.TensorCat.VecG.SVecBridge
import Canon.Published.TensorCategory.GradedToSVec

/-!
# Two functors from graded vector spaces to super vector spaces

A complex vector space graded by `ℤ/2` is a representation of the group `ℤ/2` whose generator acts
by the parity. The functor `TensorCat.VecG.toSVec` builds this action from the Koszul signs, and the
functor `Published.TensorCategory.gradedToSVec` gives it by the products of the degrees.

## Main results

* `Published.Links.GradedToSVec.toSVec_eq`: the two functors are equal.
* `Published.Links.GradedToSVec.iso`: the natural isomorphism with identities as components.
-/

open CategoryTheory TensorCat groupCohomology

noncomputable section

namespace Published.Links.GradedToSVec

variable {ω : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ}

/-- The Koszul sign of two elements `a` and `b` of `ℤ/2` is `(-1)^(a * b)`. -/
theorem koszulSign_eq (a b : Multiplicative (ZMod 2)) :
    VecG.koszulSign a b = (VecG.zsign ℂ (a.toAdd * b.toAdd) : ℂ) := by
  have h : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := by decide
  rcases SVec.eq_one_or_eq_ofAdd_one a with rfl | rfl <;>
    rcases SVec.eq_one_or_eq_ofAdd_one b with rfl | rfl <;>
    simp [VecG.koszulSign, VecG.zsign, h]

/-- The two actions of the group `ℤ/2` on the space of a graded space agree. -/
theorem parityRep_eq (X : VecG ℂ ω) : VecG.parityRep X = TensorCategory.degreeAction X :=
  MonoidHom.ext fun a => FGModuleCat.hom_ext <| LinearMap.ext fun (x : X.ι → ℂ) => funext fun i =>
    (VecG.toLinearMapRight'_monomial_apply (Equiv.refl X.ι) _ x i).trans <|
      (mul_comm _ _).trans (congrArg (· * x i) (koszulSign_eq a (X.deg i)))

variable (ω)

/-- **`TensorCat.VecG.toSVec` agrees with `Published.TensorCategory.gradedToSVec`.** The two
functors from the graded to the super vector spaces are equal, for every cocycle. -/
theorem toSVec_eq : VecG.toSVec ω = TensorCategory.gradedToSVec ω := by
  have key {V W : FGModuleCat.{0} ℂ} {ρ ρ' : Multiplicative (ZMod 2) →* End V}
      {σ σ' : Multiplicative (ZMod 2) →* End W} (hρ : ρ = ρ') (hσ : σ = σ') (f : V ⟶ W) (c c') :
      HEq (⟨f, c⟩ : Action.Hom ⟨V, ρ⟩ ⟨W, σ⟩) (⟨f, c'⟩ : Action.Hom ⟨V, ρ'⟩ ⟨W, σ'⟩) := by
    subst hρ hσ
    rfl
  exact Functor.hext (fun X => congrArg (Action.mk _) (parityRep_eq X))
    fun X Y f => key (parityRep_eq X) (parityRep_eq Y) _ _ _

/-- The natural isomorphism between the two functors that is the identity on the underlying vector
spaces. -/
def iso : VecG.toSVec ω ≅ TensorCategory.gradedToSVec ω :=
  NatIso.ofComponents
    (fun X => Action.mkIso (Iso.refl ((TensorCategory.forgetGrading ℂ ω).obj X)) fun a =>
      (Category.comp_id _).trans
        ((DFunLike.congr_fun (parityRep_eq X) a).trans (Category.id_comp _).symm))
    fun _ => Action.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The components of the isomorphism are identities. -/
theorem iso_hom_app_hom (X : VecG ℂ ω) :
    ((iso ω).hom.app X).hom = 𝟙 ((TensorCategory.forgetGrading ℂ ω).obj X) :=
  rfl

end Published.Links.GradedToSVec
