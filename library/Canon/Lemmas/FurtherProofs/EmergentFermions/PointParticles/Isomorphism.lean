import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.Lemmas.Checks.RepNilpotent.Inflation

/-!
# Point particles of isomorphic supergroups

Representations can be restricted along an isomorphism of supergroups. So the point particles that
are representations of one supergroup are also those of an isomorphic one. Hence a fermion and the
unit are the representations of fermion parity.

## Main results

* `FurtherProofs.EmergentFermions.hasPointParticles_of_iso`
* `FurtherProofs.EmergentFermions.hasPointParticles_fermionParity`
-/

universe w w' v u

open CategoryTheory MonoidalCategory HigherFusion

namespace FurtherProofs.EmergentFermions

variable {k : Type w} [Field k] [NeZero (2 : k)] {B : Type u} [Bicategory.{w', v} B]
  [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)]
  {MB : Bicategory.MonoidalBicategory B}

/-- The point particles of isomorphic supergroups are the same. -/
theorem hasPointParticles_of_iso {S T : FiniteSupergroup.{w}} (e : FiniteSupergroup.Iso S T)
    (h : HasPointParticles k MB T) : HasPointParticles k MB S := by
  obtain ⟨θ, E, _, hl, hE⟩ := h
  let f := e.1.toMonoidHom
  let R : FDRep k T.carrier ≌ FDRep k S.carrier := Action.resEquiv (FGModuleCat k) e.1
  let _ : R.functor.Monoidal := Checks.RepNilpotent.resMonoidal (FGModuleCat k) f
  have : R.functor.Linear k := inferInstanceAs ((Action.res (FGModuleCat k) f).Linear k)
  refine ⟨θ, E.trans R, inferInstanceAs (E.functor ⋙ R.functor).Monoidal,
    inferInstanceAs ((E.functor ⋙ R.functor).Linear k), fun X Y => Action.Hom.ext ?_⟩
  let V := E.functor.obj X
  let W := E.functor.obj Y
  let F (a : V.V ⟶ V.V) (b : W.V ⟶ W.V) : V.V ⊗ W.V ⟶ W.V ⊗ V.V :=
    (2 : k)⁻¹ • ((𝟙 _ + a ▷ W.V + V.V ◁ b - a ▷ _ ≫ _ ◁ b) ≫ (β_ _ _).hom)
  have hF : (FDRep.superBraiding S.parity S.parity_mem_center (R.functor.obj V)
      (R.functor.obj W)).hom = (FDRep.superBraiding T.parity T.parity_mem_center V W).hom :=
    congrArg₂ F (congrArg (Action.ρ V) e.2) (congrArg (Action.ρ W) e.2)
  have h : (Functor.LaxMonoidal.μ E.functor X Y).hom ≫ (E.functor.map _).hom = _ :=
    congrArg Action.Hom.hom (hE X Y)
  refine (congrArg (· ≫ (E.functor.map _).hom) (Category.id_comp _)).trans (h.trans ?_)
  exact congrArg₂ (· ≫ ·) hF.symm (Category.id_comp _).symm

/-- A supergroup with two elements and a fermion is that of fermion parity. -/
theorem hasPointParticles_fermionParity {k : Type} [Field k] [NeZero (2 : k)]
    [∀ a b : B, Linear k (a ⟶ b)] {S : FiniteSupergroup.{0}} (hS : S.IsFermionic)
    (h₂ : Nat.card S.carrier = 2) (h : HasPointParticles k MB S) :
    HasPointParticles k MB .fermionParity := by
  have hi : Function.Injective S.parityHom := (injective_iff_map_eq_one _).2 fun u hu => by
    by_contra h
    exact hS ((if_neg h).symm.trans hu)
  have hb := (Nat.bijective_iff_injective_and_card S.parityHom).2 ⟨hi, by simp [h₂]⟩
  exact hasPointParticles_of_iso ⟨MulEquiv.ofBijective _ hb, S.ofFermionParity.2⟩ h

end FurtherProofs.EmergentFermions
