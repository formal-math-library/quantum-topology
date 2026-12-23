import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.Hopf.AntipodeUnique
import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelUnitary.FormObject
import Canon.Published3.Hopf.BraidedForm
import Canon.Published3.Hopf.HopfStarAlgebra

/-!
# Twisted hermitian forms on modules in a ribbon category

The proofs' own notions of a star that reverses the coproduct, of an invariant pairing, of the
braided tensor product of two forms and of a form object are the official ones.
-/

open CategoryTheory MonoidalCategory ComplexConjugate
open scoped TensorProduct Coalgebra
open Canon Canon.FinDimModule

noncomputable section

namespace Published3.Links.TwistedForm

universe v

variable {H : Type v} [Ring H] [HopfAlgebra ℂ H]

/-- A star operation reverses the coproduct and conjugates the counit exactly when it makes the Hopf
algebra an official Hopf *-algebra: it then commutes with the antipode. -/
theorem isCoalgebraStar_iff [StarRing H] [StarModule ℂ H] :
    IsCoalgebraStar (star : H → H) ↔ IsHopfStarAlgebra ℂ H := by
  have hc (x : H) : ∑ i ∈ (ℛ ℂ x).index, star ((ℛ ℂ x).right i) ⊗ₜ[ℂ] star ((ℛ ℂ x).left i) =
      TensorProduct.comm ℂ H H (star (Coalgebra.comul (R := ℂ) x)) := by
    conv_rhs => rw [← (ℛ ℂ x).eq, star_sum, map_sum]
    rfl
  refine ⟨fun h => ?_, fun h => ⟨fun x => (h.comul_star x).trans (hc x).symm, h.counit_star⟩⟩
  have hΔ (x : H) := (h.comul_apply x).trans (hc x)
  refine ⟨h.counit_apply, hΔ, fun x => ?_⟩
  let S : H →ₗ[ℂ] H :=
    { toFun := fun x => star (HopfAlgebra.antipode ℂ (star x))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp }
  have hS (t : H ⊗[ℂ] H) : LinearMap.mul' ℂ H (S.lTensor H t) = star (LinearMap.mul' ℂ H
      ((HopfAlgebra.antipode ℂ).rTensor H (TensorProduct.comm ℂ H H (star t)))) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, hs, ht, star_add]
    | tmul a b => simp [S]
  have key : HopfAlgebra.antipode ℂ (A := H) = S :=
    Hopf.antipode_unique HopfAlgebra.mul_antipode_rTensor_comul <| LinearMap.ext fun x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hS, ← hΔ,
        HopfAlgebra.mul_antipode_rTensor_comul_apply, h.counit_apply, starRingEnd_apply,
        algebraMap_star_comm, star_star]
      rfl
  rw [show HopfAlgebra.antipode ℂ x = star (HopfAlgebra.antipode ℂ (star x)) from
    LinearMap.congr_fun key x, star_star]

section Pairing

variable {σ τ : H → H}

/-- A pairing for which `σ` is the adjoint is an official contravariant pairing for the inverse of
`σ`, and so for `σ` when this map is an involution. -/
theorem isInvariantPairing_iff (h : Function.LeftInverse σ τ) (h' : Function.RightInverse σ τ)
    {X X' : FinDimModule ℂ H} {G : X →ₗ⋆[ℂ] Module.Dual ℂ X'} :
    IsInvariantPairing σ X X' G ↔ IsContravariant τ X.action X'.action G :=
  ⟨fun hG a x y => by rw [← hG, h a], fun hG u x y => by rw [hG, h' u]⟩

variable {P : ObjectProperty (FinDimModule ℂ H)}

variable (P) in
/-- The official representations of the modules of a class. -/
def repFunctor : P.FullSubcategory ⥤ Hopf.FDRep ℂ H where
  obj X := { V := X.obj.toFGModuleCat, ρ := X.obj.action }
  map f := ⟨lin f, fun u => f.hom.comm u⟩

variable [P.IsMonoidal]

variable (P) in
/-- The passage to the official representations is monoidal, with identity comparison maps. -/
@[instance_reducible]
def repFunctorCoreMonoidal : (repFunctor P).CoreMonoidal where
  εIso := Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.refl ℂ ℂ) fun _ => rfl
  μIso X Y := Hopf.FDRep.isoOfLinearEquiv (LinearEquiv.refl ℂ (X.obj ⊗[ℂ] Y.obj)) fun _ => rfl
  μIso_hom_natural_left _ _ := Hopf.FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  μIso_hom_natural_right _ _ := Hopf.FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  associativity _ _ _ := Hopf.FDRep.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
  left_unitality _ := Hopf.FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)
  right_unitality _ := Hopf.FDRep.hom_ext (TensorProduct.ext' fun _ _ => rfl)

instance : (repFunctor P).Monoidal := (repFunctorCoreMonoidal P).toMonoidal

variable [BraidedCategory P.FullSubcategory]

/-- The form on a tensor product is the official braided tensor product of the two forms. -/
theorem tensorForm_eq_braidedForm {X Y : P.FullSubcategory} (G : X.obj →ₗ⋆[ℂ] Module.Dual ℂ X.obj)
    (K : Y.obj →ₗ⋆[ℂ] Module.Dual ℂ Y.obj) :
    tensorForm G K = braidedForm G K (braidMap X Y) :=
  TensorProduct.ext' fun _ _ => rfl

/-- The braidings are unitary for a form in the sense of the proofs exactly when they carry the
official braided tensor products of the form with the contravariant forms to each other. -/
theorem isBraidUnitary_iff (h : Function.LeftInverse σ τ) (h' : Function.RightInverse σ τ)
    {X : P.FullSubcategory} {G : X.obj →ₗ⋆[ℂ] Module.Dual ℂ X.obj} :
    IsBraidUnitary σ X G ↔ ∀ (Y : P.FullSubcategory) (K : Y.obj →ₗ⋆[ℂ] Module.Dual ℂ Y.obj),
      IsContravariant τ Y.obj.action Y.obj.action K → ∀ a b,
        braidedForm G K (braidMap X Y) (braidMap Y X a) (braidMap Y X b) =
          braidedForm K G (braidMap Y X) a b := by
  refine forall_congr' fun Y => forall_congr' fun K =>
    imp_congr (isInvariantPairing_iff h h') ⟨fun hu a b => ?_, fun hu c c' => ?_⟩
  · rw [← tensorForm_eq_braidedForm, ← tensorForm_eq_braidedForm, tensorForm_apply,
      tensorForm_apply, hu]
    exact congrArg (flipPairing K G a) (lin_inv_lin_hom (β_ X Y) _)
  · have := hu c (lin (β_ Y X).inv (braidInvMap X Y c'))
    rw [← tensorForm_eq_braidedForm, ← tensorForm_eq_braidedForm, tensorForm_apply,
      tensorForm_apply, lin_hom_lin_inv (β_ Y X)] at this
    rw [← this]
    exact congrArg (flipPairing G K _) (lin_hom_lin_inv (β_ X Y) c').symm

variable [RightRigidCategory P.FullSubcategory] [RibbonCategory P.FullSubcategory]

variable (P) in
/-- A class of modules that is a ribbon category, as an official linear ribbon category. -/
abbrev ribbonCat : TensorCat.LinearRibbonCat ℂ where
  Obj := P.FullSubcategory
  twist := TensorCat.otherTwist P.FullSubcategory
  isRibbon := TensorCat.isRibbon_otherTwist P.FullSubcategory

/-- The braidings of the official representations are those of the modules. -/
theorem repBraiding_eq (X Y : P.FullSubcategory) :
    repBraiding (C := ribbonCat P) (repFunctor P) X Y = braidMap X Y :=
  LinearMap.ext fun _ => rfl

/-- A form on a space of finite dimension for which no vector is orthogonal to all others takes all
linear forms as values. -/
theorem surjective_of_separatingRight {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {G : V →ₗ⋆[ℂ] Module.Dual ℂ V} (hG : G.SeparatingRight) :
    Function.Surjective G := by
  have h : (LinearMap.range G).dualCoannihilator = ⊥ :=
    eq_bot_iff.2 fun y hy => hG y fun x =>
      (Submodule.mem_dualCoannihilator _).1 hy _ (LinearMap.mem_range_self G x)
  rw [← LinearMap.range_eq_top, ← Subspace.dualCoannihilator_dualAnnihilator_eq
    (W := LinearMap.range G), h, Submodule.dualAnnihilator_bot]

/-- The form of a form object is non-degenerate. -/
theorem nondegenerate_form (A : FormObject P σ) : A.form.Nondegenerate :=
  ⟨fun x hx => A.form_ext fun y => by rw [hx y, map_zero, LinearMap.zero_apply], fun y hy =>
    (Module.forall_dual_apply_eq_zero_iff ℂ y).1 fun φ => by
      obtain ⟨x, rfl⟩ := A.surjective φ
      exact hy x⟩

/-- The form objects are the modules with an official hermitian form in the ribbon category. -/
def formObjectEquiv (h : Function.LeftInverse σ τ) (h' : Function.RightInverse σ τ) :
    FormObject P σ ≃ {p : Σ X : P.FullSubcategory, X.obj →ₗ⋆[ℂ] Module.Dual ℂ X.obj //
      IsRibbonHermitian (C := ribbonCat P) (repFunctor P) τ p.1 p.2} where
  toFun A := ⟨⟨A.obj, A.form⟩, (isInvariantPairing_iff h h').1 A.invariant, nondegenerate_form A,
    A.conj_form, (isBraidUnitary_iff h h').1 A.unitary⟩
  invFun p := ⟨p.1.1, p.1.2, (isInvariantPairing_iff h h').2 p.2.contravariant,
    surjective_of_separatingRight p.2.nondegenerate.2, p.2.conj_apply,
    (isBraidUnitary_iff h h').2 p.2.unitary⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The form on the tensor product of two form objects is the official braided tensor product. -/
theorem form_tensor (hσ : IsCoalgebraStar σ) (A B : FormObject P σ) :
    (FormObject.tensor hσ A B).form = braidedForm A.form B.form (braidMap A.obj B.obj) :=
  tensorForm_eq_braidedForm A.form B.form

end Pairing

end Published3.Links.TwistedForm
