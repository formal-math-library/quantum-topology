import Canon.Hopf.CoendProduct
import Canon.Hopf.FDRep.Braided
import Canon.Hopf.FDRep.LeftDual
import Canon.Lemmas.Hopf.Adjoint
import Canon.Lemmas.Hopf.Antipode
import Canon.Lemmas.Hopf.DrinfeldMapTrace
import Canon.Lemmas.Hopf.FDRepDualCoend
import Canon.Lemmas.Hopf.FDRepSemisimple
import Canon.Lemmas.Hopf.RMatrix
import Canon.Lemmas.CategoryTheory.LeftDualMonoidal
import Canon.Lemmas.TensorCat.DualCoendMul
import Canon.TensorCat.ThreeModular
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The coend `∫ X ⊗ X∨` of the modules of a finite-dimensional Hopf algebra

Let `A` be a finite-dimensional Hopf algebra over a field `k`, in any two universes, and let the
dual `X∨` of a module be the dual space with `a` acting by the transpose of `S⁻¹ a`, so that
`X ⊗ X∨ → k`, `x ⊗ φ ↦ φ x` is a homomorphism.  The coend of `X ⊗ X∨` in `Hopf.FDRep k A` is the
dual space of `A`, written in coordinates, with the matrix coefficients as its legs.

## Main results

* `Hopf.FDRep.isDualCoend_modulesCoendLeg`: the model is a coend.
* `Hopf.FDRep.exists_dualEquiv`: every coend is identified with the dual space of `A`, the legs
  with the matrix coefficients.
* `Hopf.FDRep.pairing_apply_eq`, `mul_apply_eq`, `counit_apply_eq`: under such an identification
  the pairing is the monodromy form, the product `Hopf.coendMul` and the counit evaluation at `1`.
* `Hopf.FDRep.exists_unitHom_iff`: the morphisms `𝟙 ⟶ F` are the ad-invariant forms.
* `Hopf.FDRep.forall_pairing_eq_zero_iff`, `twist_apply_eq`, `isTwoSidedIntegral_iff`: the
  annihilator of the pairing, the endomorphism of a central element acting on the first factor of
  `X ⊗ X∨`, and the two-sided integrals, on the dual space.
-/

namespace Hopf

universe u v

open CategoryTheory MonoidalCategory TensorProduct HopfAlgebra TensorCat
open scoped Coalgebra

namespace FDRep

attribute [local instance] rigidCategory

variable {k : Type u} {A : Type v} [Field k] [Ring A] [HopfAlgebra k A]

section Duals

variable [hS : Fact (Function.Bijective (antipode k (A := A)))]

/-- The evaluation of a left dual is `x ⊗ φ ↦ φ x`. -/
theorem evaluation_leftDual_tmul (L : FDRep k A) (x : L.V) (φ : Module.Dual k L.V) :
    (ε_ (ᘁL : FDRep k A) L).1 (x ⊗ₜ[k] φ) = φ x :=
  contractFlip_tmul x φ

/-- The mate of a morphism for the left duals is the transpose of its linear map. -/
theorem leftAdjointMate_val_apply {L M : FDRep k A} (f : L ⟶ M) (φ : Module.Dual k M.V) :
    (ᘁf).1 φ = φ ∘ₗ f.1 := by
  refine LinearMap.ext fun x => ?_
  exact congrArg (fun t : L ⊗ (ᘁM : FDRep k A) ⟶ 𝟙_ (FDRep k A) => t.1 (x ⊗ₜ[k] φ))
    (leftAdjointMate_comp_evaluation f)

/-- The identification of `Y∨ ⊗ X∨` with `(X ⊗ Y)∨` sends `ψ ⊗ φ` to `x ⊗ y ↦ φ x * ψ y`. -/
theorem leftDualTensorIso_inv_tmul_apply (X Y : FDRep k A) (ψ : Module.Dual k Y.V)
    (φ : Module.Dual k X.V) (x : X.V) (y : Y.V) :
    (show Module.Dual k (X ⊗ Y).V from (leftDualTensorIso X Y).inv.1 (ψ ⊗ₜ[k] φ))
      (x ⊗ₜ[k] y) = φ x * ψ y := by
  have h := congrArg
    (fun t : (X ⊗ Y) ⊗ ((ᘁY : FDRep k A) ⊗ (ᘁX : FDRep k A)) ⟶ 𝟙_ (FDRep k A) =>
      t.1 ((x ⊗ₜ[k] y) ⊗ₜ[k] (ψ ⊗ₜ[k] φ)))
    (areMates_leftDualTensorIso_inv X Y)
  refine h.trans ?_
  rw [id_whiskerRight, Category.id_comp, ExactPairing.tensor_evaluation]
  dsimp only [monoidalComp, MonoidalCoherence.iso]
  exact mul_comm (ψ y) (φ x)

/-- The action on the left dual of `L`, on the dual space of `L`. -/
noncomputable abbrev inverseDualAction (L : FDRep k A) :
    A →ₐ[k] Module.End k (Module.Dual k L.V) :=
  (ᘁL : FDRep k A).ρ

/-- An antipode `S a` acts on the left dual by the transpose of `a`. -/
theorem inverseDualAction_antipode (L : FDRep k A) (a : A) (φ : Module.Dual k L.V) (x : L.V) :
    inverseDualAction L (antipode k a) φ x = φ (L.ρ a x) := by
  change φ (L.ρ ((antipodeEquiv (k := k) (A := A)).symm (antipodeEquiv (k := k) a)) x) = _
  rw [LinearEquiv.symm_apply_apply]

end Duals

/-! ### The model -/

variable [Module.Finite k A]

variable (k A) in
/-- The action on the dual space of `A` for which the matrix coefficients are homomorphisms on
`X ⊗ X∨`: `(h • f) x = ∑ f (S⁻¹ h₂ * x * h₁)`. -/
noncomputable def inverseBiTranslationRep :
    A ⊗[k] A →ₐ[k] Module.End k (Module.Dual k A) :=
  Algebra.TensorProduct.lift (dualMulRightRep k A)
    (leftDualRep (T := (antipodeEquiv (k := k) (A := A)).symm.toLinearMap)
      (fun x => antipodeEquiv.symm_apply_apply x) (fun x => antipodeEquiv.apply_symm_apply x)
      (Algebra.lmul k A))
    fun a b => LinearMap.ext fun f => LinearMap.ext fun x => by
      change f (((antipodeEquiv (k := k) (A := A)).symm b) * (x * a)) =
        f (((antipodeEquiv (k := k) (A := A)).symm b) * x * a)
      rw [mul_assoc]

/-- The value of the action of a pure tensor on a linear form. -/
theorem inverseBiTranslationRep_tmul_apply (a b : A) (f : Module.Dual k A) (x : A) :
    inverseBiTranslationRep k A (a ⊗ₜ[k] b) f x =
      f ((antipodeEquiv (k := k) (A := A)).symm b * x * a) := by
  change f ((antipodeEquiv (k := k) (A := A)).symm b * (x * a)) = _
  rw [mul_assoc]

variable (k A) in
/-- The coordinates of a linear form in the basis `Module.finBasis k A`. -/
noncomputable def dualCoordEquiv : Module.Dual k A ≃ₗ[k] (Fin (Module.finrank k A) → k) :=
  ((Module.finBasis k A).constr k).symm

variable (k A) in
/-- The coend of the modules: the dual space of `A`, in coordinates. -/
noncomputable def modulesCoend : FDRep k A where
  V := Fin (Module.finrank k A) → k
  ρ := ((dualCoordEquiv k A).conjAlgEquiv k).toAlgHom.comp
    ((inverseBiTranslationRep k A).comp (Bialgebra.comulAlgHom k A))

variable (k A) in
/-- The left regular module, in coordinates. -/
noncomputable def regularModule : FDRep k A where
  V := Fin (Module.finrank k A) → k
  ρ := ((Module.finBasis k A).equivFun.conjAlgEquiv k).toAlgHom.comp (Algebra.lmul k A)

/-- The matrix coefficients turn the action on `V ⊗ V∨` into the action on the dual space. -/
theorem matrixCoeff_extTensorRep (L : FDRep k A) (t : A ⊗[k] A) :
    matrixCoeff L.ρ ∘ₗ extTensorRep L.ρ (inverseDualAction L) t =
      inverseBiTranslationRep k A t ∘ₗ matrixCoeff L.ρ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    refine TensorProduct.ext' fun l φ => LinearMap.ext fun x => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, inverseBiTranslationRep_tmul_apply,
      matrixCoeff_tmul_apply, map_mul, map_mul]
    rfl
  | add x y hx hy => simp only [map_add, LinearMap.comp_add, LinearMap.add_comp, hx, hy]

/-- The leg at a module `L`: the matrix coefficients of `L`, in coordinates. -/
noncomputable def modulesCoendLeg (L : FDRep k A) :
    L ⊗ (ᘁL : FDRep k A) ⟶ modulesCoend k A :=
  ⟨(dualCoordEquiv k A).toLinearMap ∘ₗ matrixCoeff L.ρ, fun h => by
    refine LinearMap.ext fun z => ?_
    have e := LinearMap.congr_fun (matrixCoeff_extTensorRep L (Coalgebra.comul (R := k) h)) z
    refine (congrArg (dualCoordEquiv k A) e).trans ?_
    change _ = dualCoordEquiv k A (inverseBiTranslationRep k A (Coalgebra.comul (R := k) h)
      ((dualCoordEquiv k A).symm (dualCoordEquiv k A (matrixCoeff L.ρ z))))
    rw [LinearEquiv.symm_apply_apply]
    rfl⟩

/-- Every vector of the coend is a matrix coefficient of the regular module. -/
theorem matrixCoeff_regularModule (f : Module.Dual k A) :
    matrixCoeff (regularModule k A).ρ ((Module.finBasis k A).equivFun 1 ⊗ₜ[k]
      (f ∘ₗ (Module.finBasis k A).equivFun.symm.toLinearMap)) = f := by
  refine LinearMap.ext fun x => ?_
  change f ((Module.finBasis k A).equivFun.symm ((Module.finBasis k A).equivFun
    (x * (Module.finBasis k A).equivFun.symm ((Module.finBasis k A).equivFun 1)))) = f x
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, mul_one]

/-- The leg at the regular module is surjective. -/
theorem modulesCoendLeg_regularModule_surjective :
    Function.Surjective (modulesCoendLeg (regularModule k A)).1 := fun v =>
  ⟨(Module.finBasis k A).equivFun 1 ⊗ₜ[k] (((dualCoordEquiv k A).symm v) ∘ₗ
      (Module.finBasis k A).equivFun.symm.toLinearMap),
    (congrArg (dualCoordEquiv k A) (matrixCoeff_regularModule _)).trans
      ((dualCoordEquiv k A).apply_symm_apply v)⟩

omit [Module.Finite k A] in
/-- A linear map whose composite with a surjective homomorphism is a homomorphism is one. -/
theorem isRepHom_of_comp_surjective {L M N : FDRep k A} (p : L ⟶ M)
    (hp : Function.Surjective p.1) (q : L ⟶ N) {h : M.V →ₗ[k] N.V} (hh : h ∘ₗ p.1 = q.1) :
    IsRepHom M.ρ N.ρ h := fun a => LinearMap.ext fun m => by
  obtain ⟨l, rfl⟩ := hp m
  have e : ∀ y, h (p.1 y) = q.1 y := LinearMap.congr_fun hh
  rw [LinearMap.comp_apply, LinearMap.comp_apply, ← p.2.apply a l, e, e]
  exact q.2.apply a l

/-- The matrix coefficients are dinatural for the transpose. -/
theorem isDinaturalDual_modulesCoendLeg :
    IsDinaturalDual (𝟭 (FDRep k A)) (modulesCoendLeg (k := k) (A := A)) := by
  intro L M f
  refine hom_ext (TensorProduct.ext' fun l φ => ?_)
  change dualCoordEquiv k A (matrixCoeff M.ρ (f.1 l ⊗ₜ[k] φ)) =
    dualCoordEquiv k A (matrixCoeff L.ρ (l ⊗ₜ[k] (ᘁf).1 φ))
  refine congrArg (dualCoordEquiv k A) (LinearMap.ext fun x => ?_)
  exact ((congrArg (show Module.Dual k M.V from φ) (f.2.apply x l)).symm.trans
    (LinearMap.congr_fun (leftAdjointMate_val_apply f φ) (L.ρ x l)).symm)

/-- The action of `A` on a vector, as a morphism from the regular module. -/
noncomputable def regularOrbitHom (L : FDRep k A) (l : L.V) : regularModule k A ⟶ L :=
  ⟨L.ρ.toLinearMap.flip l ∘ₗ (Module.finBasis k A).equivFun.symm.toLinearMap,
    fun a => LinearMap.ext fun x => by
      change L.ρ ((Module.finBasis k A).equivFun.symm ((Module.finBasis k A).equivFun
          (a * (Module.finBasis k A).equivFun.symm x))) l =
        L.ρ a (L.ρ ((Module.finBasis k A).equivFun.symm x) l)
      rw [LinearEquiv.symm_apply_apply, map_mul]
      rfl⟩

/-- The dual space of `A` with the matrix coefficients is the coend `∫ X ⊗ X∨`. -/
theorem isDualCoend_modulesCoendLeg :
    IsDualCoend (𝟭 (FDRep k A)) (modulesCoend k A) modulesCoendLeg := by
  refine ⟨isDinaturalDual_modulesCoendLeg, fun Z g hg => ?_⟩
  let b := Module.finBasis k A
  let d : (modulesCoend k A).V →ₗ[k] Z.V :=
    (g (regularModule k A)).1 ∘ₗ TensorProduct.mk k _ _ (b.equivFun 1) ∘ₗ
      b.equivFun.symm.toLinearMap.dualMap ∘ₗ (dualCoordEquiv k A).symm.toLinearMap
  have key : ∀ L, d ∘ₗ (modulesCoendLeg L).1 = (g L).1 := fun L => by
    refine TensorProduct.ext' fun l φ => ?_
    have h := LinearMap.congr_fun (congrArg Subtype.val (hg (regularOrbitHom L l)))
      (b.equivFun (1 : A) ⊗ₜ[k] φ)
    have e : (regularOrbitHom L l).1 (b.equivFun 1) = l := by
      change L.ρ (b.equivFun.symm (b.equivFun 1)) l = l
      rw [LinearEquiv.symm_apply_apply, map_one]
      rfl
    refine Eq.trans ?_ (Eq.trans h.symm (congrArg (fun w => (g L).1 (w ⊗ₜ[k] φ)) e))
    refine congrArg (fun w => (g (regularModule k A)).1 (b.equivFun 1 ⊗ₜ[k] w)) ?_
    refine Eq.trans ?_ (leftAdjointMate_val_apply (regularOrbitHom L l) φ).symm
    refine congrArg (fun f => f ∘ₗ b.equivFun.symm.toLinearMap)
      ((dualCoordEquiv k A).symm_apply_apply _)
  refine ⟨⟨d, isRepHom_of_comp_surjective _ modulesCoendLeg_regularModule_surjective
    (g (regularModule k A)) (key _)⟩, fun L => hom_ext (key L), fun h hh => hom_ext ?_⟩
  refine LinearMap.ext fun v => ?_
  obtain ⟨l, rfl⟩ := modulesCoendLeg_regularModule_surjective v
  exact (LinearMap.congr_fun (congrArg Subtype.val (hh (regularModule k A))) l).trans
    (LinearMap.congr_fun (key _) l).symm

/-- Every coend of `X ⊗ X∨` is identified with the dual space of `A`, its legs with the matrix
coefficients. -/
theorem exists_dualEquiv {F : FDRep k A} {i : ∀ L : FDRep k A, L ⊗ (ᘁL : FDRep k A) ⟶ F}
    (hF : IsDualCoend (𝟭 (FDRep k A)) F i) :
    ∃ e : F.V ≃ₗ[k] Module.Dual k A, ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z := by
  obtain ⟨h, hh, -⟩ := hF.2 modulesCoendLeg isDinaturalDual_modulesCoendLeg
  obtain ⟨h', hh', -⟩ := isDualCoend_modulesCoendLeg.2 i hF.1
  have e1 : h ≫ h' = 𝟙 F :=
    (hF.2 i hF.1).unique (fun L => by rw [← Category.assoc, hh, hh'])
      fun L => Category.comp_id _
  have e2 : h' ≫ h = 𝟙 _ :=
    (isDualCoend_modulesCoendLeg.2 _ isDinaturalDual_modulesCoendLeg).unique
      (fun L => by rw [← Category.assoc, hh', hh]) fun L => Category.comp_id _
  let e : F.V ≃ₗ[k] (modulesCoend k A).V :=
    LinearEquiv.ofLinearMap h.1 h'.1 (congrArg Subtype.val e2) (congrArg Subtype.val e1)
  exact ⟨e.trans (dualCoordEquiv k A).symm, fun L z => (congrArg (dualCoordEquiv k A).symm
    (LinearMap.congr_fun (congrArg Subtype.val (hh L)) z)).trans
      ((dualCoordEquiv k A).symm_apply_apply _)⟩

variable {F : FDRep k A} {i : ∀ L : FDRep k A, L ⊗ (ᘁL : FDRep k A) ⟶ F}
  {e : F.V ≃ₗ[k] Module.Dual k A}

/-- Every vector of an identified coend is in the image of the leg at the regular module. -/
theorem exists_leg_eq (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z) (a : F.V) :
    (i (regularModule k A)).1 ((Module.finBasis k A).equivFun 1 ⊗ₜ[k]
      (e a ∘ₗ (Module.finBasis k A).equivFun.symm.toLinearMap)) = a :=
  e.injective ((he _ _).trans (matrixCoeff_regularModule (e a)))

/-- The action on an identified coend. -/
theorem dualEquiv_ρ (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z) (h : A) (a : F.V) :
    e (F.ρ h a) = inverseBiTranslationRep k A (Coalgebra.comul (R := k) h) (e a) := by
  obtain ⟨z, rfl⟩ : ∃ z, (i (regularModule k A)).1 z = a := ⟨_, exists_leg_eq he a⟩
  rw [← (i (regularModule k A)).2.apply h z, he, he]
  exact LinearMap.congr_fun (matrixCoeff_extTensorRep _ _) z

/-- The morphisms from the unit object to an identified coend are the ad-invariant forms. -/
theorem exists_unitHom_iff (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z)
    (f : Module.Dual k A) :
    (∃ σ : 𝟙_ (FDRep k A) ⟶ F, e (σ.1 (1 : k)) = f) ↔ IsAdInvariant k f := by
  have key : ∀ (h x : A), inverseBiTranslationRep k A
      (Coalgebra.comul (R := k) (antipode k h)) f x = f (adjoint k h x) := by
    intro h x
    rw [comul_antipode_eq_sum _ _ _ (ℛ k h).eq.symm, map_sum, LinearMap.sum_apply,
      LinearMap.sum_apply, adjoint_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inverseBiTranslationRep_tmul_apply,
      show ∀ a : A, (antipodeEquiv (k := k) (A := A)).symm (antipode k a) = a from
        fun a => (antipodeEquiv (k := k) (A := A)).symm_apply_apply a]
  constructor
  · rintro ⟨σ, rfl⟩ h x
    rw [← key, ← dualEquiv_ρ he, ← σ.2.apply (antipode k h) (1 : k)]
    change e (σ.1 (Coalgebra.counit (R := k) (antipode k h) • (1 : k))) x = _
    rw [map_smul, map_smul, counit_antipode, LinearMap.smul_apply, smul_eq_mul]
  · intro hf
    refine ⟨⟨LinearMap.toSpanSingleton k F.V (e.symm f), fun h => ?_⟩, ?_⟩
    · refine LinearMap.ext_ring (e.injective ?_)
      obtain ⟨h, rfl⟩ := antipode_bijective k A |>.2 h
      refine LinearMap.ext fun x => ?_
      change e (LinearMap.toSpanSingleton k F.V (e.symm f)
        (Coalgebra.counit (R := k) (antipode k h) • (1 : k))) x =
          e (F.ρ (antipode k h) ((1 : k) • e.symm f)) x
      rw [one_smul, dualEquiv_ρ he, e.apply_symm_apply, key, hf, counit_antipode]
      simp [mul_comm]
    · change e ((1 : k) • e.symm f) = f
      rw [one_smul, e.apply_symm_apply]

/-! ### The structure maps -/

variable {R : A ⊗[k] A} (hR : IsUniversalRMatrix k R)

/-- The tangle of the pairing contracts the double braiding with matrix coefficients. -/
theorem coendPairingTangle_tmul (X Y : FDRep k A) (x : X.V) (φ : Module.Dual k X.V) (y : Y.V)
    (ψ : Module.Dual k Y.V) :
    letI := braidedCategory hR
    (coendPairingTangle X Y).1 ((x ⊗ₜ[k] φ) ⊗ₜ[k] (y ⊗ₜ[k] ψ)) =
      LinearMap.mul' k k (TensorProduct.map (matrixCoeff X.ρ (x ⊗ₜ[k] φ) ∘ₗ (antipodeEquiv (k := k) (A := A)).symm.toLinearMap)
        (matrixCoeff Y.ρ (y ⊗ₜ[k] ψ)) (TensorProduct.comm k A A R * R)) := by
  let _ := braidedCategory hR
  have hb : ((β_ (ᘁX : FDRep k A) Y).hom ≫ (β_ Y (ᘁX : FDRep k A)).hom).1 =
      extTensorRep (inverseDualAction X) Y.ρ (TensorProduct.comm k A A R * R) :=
    braidMap_comp_braidMap R R _ _
  change LinearMap.mul' k k (TensorProduct.map (contractFlip k X.V) (contractFlip k Y.V)
    ((TensorProduct.assoc k X.V (Module.Dual k X.V) (Y.V ⊗[k] Module.Dual k Y.V)).symm
      (x ⊗ₜ[k] TensorProduct.assoc k (Module.Dual k X.V) Y.V (Module.Dual k Y.V)
        (((β_ (ᘁX : FDRep k A) Y).hom ≫ (β_ Y (ᘁX : FDRep k A)).hom).1 (φ ⊗ₜ[k] y) ⊗ₜ[k] ψ)))) = _
  rw [hb]
  generalize TensorProduct.comm k A A R * R = Z
  let Ψ : Module.Dual k X.V ⊗[k] Y.V →ₗ[k] k :=
    LinearMap.mul' k k ∘ₗ TensorProduct.map (contractFlip k X.V) (contractFlip k Y.V) ∘ₗ
      (TensorProduct.assoc k X.V (Module.Dual k X.V) (Y.V ⊗[k] Module.Dual k Y.V)).symm.toLinearMap ∘ₗ
      TensorProduct.mk k X.V _ x ∘ₗ
      (TensorProduct.assoc k (Module.Dual k X.V) Y.V (Module.Dual k Y.V)).toLinearMap ∘ₗ
      (TensorProduct.mk k _ (Module.Dual k Y.V)).flip ψ
  let Θ : A ⊗[k] A →ₗ[k] k :=
    Ψ ∘ₗ LinearMap.applyₗ (φ ⊗ₜ[k] y) ∘ₗ (extTensorRep (inverseDualAction X) Y.ρ).toLinearMap
  have h : Θ = LinearMap.mul' k k ∘ₗ TensorProduct.map
      (matrixCoeff X.ρ (x ⊗ₜ[k] φ) ∘ₗ (antipodeEquiv (k := k) (A := A)).symm.toLinearMap)
      (matrixCoeff Y.ρ (y ⊗ₜ[k] ψ)) := TensorProduct.ext' fun a b => rfl
  exact LinearMap.congr_fun h Z

/-- The braid of the product, followed by matrix coefficients, is `Hopf.coendMul`. -/
theorem dualCoendBraidLM_tmul (L M : FDRep k A) (l : L.V) (φ : Module.Dual k L.V) (y : M.V)
    (ψ : Module.Dual k M.V) :
    letI := braidedCategory hR
    matrixCoeff (L ⊗ M).ρ ((dualCoendBraidLM L M).1 ((l ⊗ₜ[k] φ) ⊗ₜ[k] (y ⊗ₜ[k] ψ))) =
      coendMul R (matrixCoeff L.ρ (l ⊗ₜ[k] φ)) (matrixCoeff M.ρ (y ⊗ₜ[k] ψ)) := by
  let _ := braidedCategory hR
  let J : Module.Dual k M.V ⊗[k] Module.Dual k L.V →ₗ[k] Module.Dual k (L.V ⊗[k] M.V) :=
    (leftDualTensorIso L M).inv.1
  let P : A ⊗[k] A → (L.V ⊗[k] M.V) ⊗[k] Module.Dual k (L.V ⊗[k] M.V) := fun Z =>
    TensorProduct.map LinearMap.id J
      ((TensorProduct.assoc k L.V M.V (Module.Dual k M.V ⊗[k] Module.Dual k L.V)).symm
        (l ⊗ₜ[k] TensorProduct.assoc k M.V (Module.Dual k M.V) (Module.Dual k L.V)
          (TensorProduct.comm k (Module.Dual k L.V) (M.V ⊗[k] Module.Dual k M.V)
            (extTensorRep (inverseDualAction L) (tensorRep M.ρ (inverseDualAction M)) Z
              (φ ⊗ₜ[k] (y ⊗ₜ[k] ψ))))))
  let Q : A ⊗[k] A → A → k := fun Z x =>
    LinearMap.mul' k k (TensorProduct.map (matrixCoeff M.ρ (y ⊗ₜ[k] ψ))
      (matrixCoeff L.ρ (l ⊗ₜ[k] φ)) (TensorProduct.comm k A A
        (TensorProduct.map (LinearMap.mul' k A) (TensorProduct.lift (adjoint k))
          (TensorProduct.tensorTensorTensorComm k A A A A (Z ⊗ₜ[k] Coalgebra.comul x)))))
  have key : ∀ Z x,
      matrixCoeff (tensorRep L.ρ M.ρ) (P (TensorProduct.map (antipode k) (antipode k) Z)) x = Q Z x := by
    intro Z x
    induction Z using TensorProduct.induction_on with
    | zero => simp [P, Q]
    | tmul a c =>
      simp only [P, Q, TensorProduct.map_tmul, extTensorRep_tmul,
        tensorRep_eq_extTensorRep]
      rw [comul_antipode_eq_sum _ _ _ (ℛ k c).eq.symm]
      simp only [map_sum, LinearMap.sum_apply, extTensorRep_tmul, TensorProduct.map_tmul,
        TensorProduct.tmul_sum, TensorProduct.comm_tmul,
        TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, LinearMap.id_apply,
        matrixCoeff_tmul_apply, ← (ℛ k x).eq, LinearMap.mul'_apply,
        TensorProduct.tensorTensorTensorComm_tmul, TensorProduct.lift.tmul, adjoint_eq_sum,
        tensorRep_eq_extTensorRep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
      refine (leftDualTensorIso_inv_tmul_apply L M _ _ _ _).trans ?_
      simp only [inverseDualAction_antipode, map_mul, Module.End.mul_apply]
      exact mul_comm _ _
    | add Z W hZ hW =>
      simp only [P, Q, map_add, LinearMap.add_apply, TensorProduct.tmul_add,
        TensorProduct.add_tmul] at hZ hW ⊢
      rw [hZ, hW]
  refine LinearMap.ext fun x => ?_
  refine Eq.trans ?_ (key R x)
  rw [hR.map_antipode]
  rfl

variable {hR}

/-- Under an identification of the coend, a pairing is the monodromy form
`(f, g) ↦ (f ∘ S⁻¹ ⊗ g) (R₂₁ R₁₂)`. -/
theorem pairing_apply_eq (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z)
    {ω : F ⊗ F ⟶ 𝟙_ (FDRep k A)}
    (hω : letI := braidedCategory hR
      IsPairingOfCoend (𝟭 (FDRep k A)) F i ω) (a b : F.V) :
    ω.1 (a ⊗ₜ[k] b) = LinearMap.mul' k k
      (TensorProduct.map (e a ∘ₗ (antipodeEquiv (k := k) (A := A)).symm.toLinearMap) (e b) (TensorProduct.comm k A A R * R)) := by
  let _ := braidedCategory hR
  have key : ∀ X Y (z : (X ⊗ (ᘁX : FDRep k A)).V) (z' : (Y ⊗ (ᘁY : FDRep k A)).V),
      ω.1 ((i X).1 z ⊗ₜ[k] (i Y).1 z') = (coendPairingTangle X Y).1 (z ⊗ₜ[k] z') :=
    fun X Y z z' => LinearMap.congr_fun (congrArg Subtype.val (hω.2 X Y)) (z ⊗ₜ[k] z')
  conv_lhs => rw [← exists_leg_eq he a, ← exists_leg_eq he b, key]
  refine (coendPairingTangle_tmul hR _ _ _ _ _ _).trans ?_
  rw [matrixCoeff_regularModule, matrixCoeff_regularModule]

/-- Under an identification of the coend, a product is `Hopf.coendMul`. -/
theorem mul_apply_eq (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z) {m : F ⊗ F ⟶ F}
    (hm : letI := braidedCategory hR
      ∀ L M : FDRep k A, (i L ⊗ₘ i M) ≫ m = dualCoendBraidLM L M ≫ i (L ⊗ M)) (a b : F.V) :
    e (m.1 (a ⊗ₜ[k] b)) = coendMul R (e a) (e b) := by
  let _ := braidedCategory hR
  have key : ∀ L M (z : (L ⊗ (ᘁL : FDRep k A)).V) (z' : (M ⊗ (ᘁM : FDRep k A)).V),
      m.1 ((i L).1 z ⊗ₜ[k] (i M).1 z') = (i (L ⊗ M)).1 ((dualCoendBraidLM L M).1 (z ⊗ₜ[k] z')) :=
    fun L M z z' => LinearMap.congr_fun (congrArg Subtype.val (hm L M)) (z ⊗ₜ[k] z')
  conv_lhs => rw [← exists_leg_eq he a, ← exists_leg_eq he b, key, he]
  refine (dualCoendBraidLM_tmul hR _ _ _ _ _ _).trans ?_
  rw [matrixCoeff_regularModule, matrixCoeff_regularModule]

/-- Under an identification of the coend, a counit is evaluation at `1`. -/
theorem counit_apply_eq (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z)
    {c : F ⟶ 𝟙_ (FDRep k A)} (hc : IsCoendCounit (𝟭 (FDRep k A)) F i c) (a : F.V) :
    c.1 a = e a 1 := by
  conv_lhs => rw [← exists_leg_eq he a]
  refine (LinearMap.congr_fun (congrArg Subtype.val (hc.2 (regularModule k A))) _).trans ?_
  refine (evaluation_leftDual_tmul _ _ _).trans ?_
  change e a ((Module.finBasis k A).equivFun.symm ((Module.finBasis k A).equivFun 1)) = _
  rw [LinearEquiv.symm_apply_apply]

/-- Over an identified coend there are a product and a counit. -/
theorem exists_mul_counit (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z)
    (hF : IsDualCoend (𝟭 (FDRep k A)) F i) :
    letI := braidedCategory hR
    ∃ (m : F ⊗ F ⟶ F) (c : F ⟶ 𝟙_ (FDRep k A)),
      IsDualCoendMul (𝟭 (FDRep k A)) hF m ∧ IsCoendCounit (𝟭 (FDRep k A)) F i c := by
  let _ := braidedCategory hR
  let W := regularModule k A
  let M : F.V ⊗[k] F.V →ₗ[k] F.V := TensorProduct.lift <| LinearMap.mk₂ k
    (fun a b => e.symm (coendMul R (e a) (e b)))
    (fun a a' b => by simp [coendMul, TensorProduct.map_add_right, LinearMap.add_comp,
      LinearMap.comp_add])
    (fun c a b => by simp [coendMul, TensorProduct.map_smul_right, LinearMap.smul_comp,
      LinearMap.comp_smul])
    (fun a b b' => by simp [coendMul, TensorProduct.map_add_left, LinearMap.add_comp,
      LinearMap.comp_add])
    (fun c a b => by simp [coendMul, TensorProduct.map_smul_left, LinearMap.smul_comp,
      LinearMap.comp_smul])
  have hM : ∀ L L', M ∘ₗ (i L ⊗ₘ i L').1 = (dualCoendBraidLM L L' ≫ i (L ⊗ L')).1 := by
    intro L L'
    refine TensorProduct.ext_fourfold' fun l φ y ψ => e.injective ?_
    change e (e.symm (coendMul R (e ((i L).1 (l ⊗ₜ[k] φ))) (e ((i L').1 (y ⊗ₜ[k] ψ))))) =
      e ((i (L ⊗ L')).1 ((dualCoendBraidLM L L').1 ((l ⊗ₜ[k] φ) ⊗ₜ[k] (y ⊗ₜ[k] ψ))))
    rw [e.apply_symm_apply, he, he, he]
    exact (dualCoendBraidLM_tmul hR _ _ _ _ _ _).symm
  have hsurj : Function.Surjective (i W).1 := fun a => ⟨_, exists_leg_eq he a⟩
  let m : F ⊗ F ⟶ F := ⟨M, isRepHom_of_comp_surjective (i W ⊗ₘ i W)
    (TensorProduct.map_surjective hsurj hsurj) _ (hM W W)⟩
  let C : F.V →ₗ[k] k := LinearMap.applyₗ (1 : A) ∘ₗ e.toLinearMap
  have hC : ∀ L, C ∘ₗ (i L).1 = (ε_ (ᘁL : FDRep k A) L).1 := by
    intro L
    refine TensorProduct.ext' fun l φ => ?_
    change e ((i L).1 (l ⊗ₜ[k] φ)) 1 = _
    rw [he]
    change (show Module.Dual k L.V from φ) (L.ρ 1 l) = _
    rw [map_one]
    exact (evaluation_leftDual_tmul L l φ).symm
  let c : F ⟶ 𝟙_ (FDRep k A) := ⟨C, isRepHom_of_comp_surjective
    (N := 𝟙_ (FDRep k A)) (i W) hsurj (ε_ (ᘁW : FDRep k A) W) (hC W)⟩
  refine ⟨m, c, (isDualCoendMul_iff_LM m).mpr fun L L' => ?_, hF, fun L => ?_⟩
  · exact hom_ext (hM L L')
  · exact hom_ext (hC L)

/-- Over an identified coend there is a pairing. -/
theorem exists_pairing (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z)
    (hF : IsDualCoend (𝟭 (FDRep k A)) F i) :
    letI := braidedCategory hR
    ∃ ω : F ⊗ F ⟶ 𝟙_ (FDRep k A), IsPairingOfCoend (𝟭 (FDRep k A)) F i ω := by
  let _ := braidedCategory hR
  let Z := TensorProduct.comm k A A R * R
  let W := regularModule k A
  let Φ : F.V ⊗[k] F.V →ₗ[k] k := TensorProduct.lift <| LinearMap.mk₂ k
    (fun a b => LinearMap.mul' k k (TensorProduct.map (e a ∘ₗ (antipodeEquiv (k := k) (A := A)).symm.toLinearMap) (e b) Z))
    (fun a a' b => by simp [TensorProduct.map_add_left, LinearMap.add_comp])
    (fun c a b => by simp [TensorProduct.map_smul_left, LinearMap.smul_comp])
    (fun a b b' => by simp [TensorProduct.map_add_right])
    (fun c a b => by simp [TensorProduct.map_smul_right])
  have hΦ : ∀ X Y, Φ ∘ₗ (i X ⊗ₘ i Y).1 = (coendPairingTangle X Y).1 := by
    intro X Y
    refine TensorProduct.ext_fourfold' fun l φ y ψ => ?_
    change LinearMap.mul' k k (TensorProduct.map (e ((i X).1 (l ⊗ₜ[k] φ)) ∘ₗ (antipodeEquiv (k := k) (A := A)).symm.toLinearMap)
      (e ((i Y).1 (y ⊗ₜ[k] ψ))) Z) = _
    rw [he, he]
    exact (coendPairingTangle_tmul hR _ _ _ _ _ _).symm
  have hsurj : Function.Surjective (i W).1 := fun a => ⟨_, exists_leg_eq he a⟩
  exact ⟨⟨Φ, isRepHom_of_comp_surjective (N := 𝟙_ (FDRep k A)) (i W ⊗ₘ i W)
    (TensorProduct.map_surjective hsurj hsurj) (coendPairingTangle W W) (hΦ W W)⟩, hF, fun X Y => hom_ext (hΦ X Y)⟩

omit [Module.Finite k A] in
/-- The vectors that a morphism `F ⊗ F ⟶ 𝟙` kills in the first variable form a submodule, the
annihilator: every morphism into `F` with such values factors through it. -/
theorem exists_isPairingAnnihilator (ω : F ⊗ F ⟶ 𝟙_ (FDRep k A)) :
    ∃ (K : FDRep k A) (incl : K ⟶ F), IsPairingAnnihilator ω incl ∧
      (∀ a : F.V, (∀ b, ω.1 (a ⊗ₜ[k] b) = 0) → ∃ y, incl.1 y = a) ∧
      ∀ (L : FDRep k A) (j : L ⟶ F), (∀ y b, ω.1 (j.1 y ⊗ₜ[k] b) = 0) →
        ∃ l : L ⟶ K, l ≫ incl = j := by
  let U : Submodule k F.V :=
    LinearMap.ker ((TensorProduct.mk k F.V F.V).compr₂ ω.1)
  have hU : ∀ a, a ∈ U ↔ ∀ b, ω.1 (a ⊗ₜ[k] b) = 0 := fun a => by
    simp [U, LinearMap.ext_iff]
  have hst : F.IsStable U := fun h a ha => by
    rw [hU] at ha ⊢
    intro b
    have key := congrArg (fun t => ω.1 (extTensorRep F.ρ F.ρ t (a ⊗ₜ[k] b)))
      (sum_comul_mul_one_tmul_antipode (k := k) h)
    simp only [map_sum, map_mul, LinearMap.sum_apply, Module.End.mul_apply, extTensorRep_tmul,
      map_one, TensorProduct.map_tmul, Module.End.one_apply] at key
    rw [← key]
    refine Finset.sum_eq_zero fun j _ => ?_
    refine (ω.2.apply _ _).trans ?_
    rw [ha, map_zero]
  have hlift : ∀ (L : FDRep k A) (j : L ⟶ F), (∀ y b, ω.1 (j.1 y ⊗ₜ[k] b) = 0) →
      ∃ l : L ⟶ sub F U hst, l ≫ subInclusion F U hst = j := fun L j hj =>
    ⟨subLift j U hst fun y => (hU _).mpr (hj y), subLift_comp_subInclusion _ _ _ _⟩
  refine ⟨sub F U hst, subInclusion F U hst, ⟨⟨fun g g' hg => ?_⟩, ?_, fun K' j _ hj =>
    hlift K' j fun y b => LinearMap.congr_fun (congrArg Subtype.val hj) (y ⊗ₜ[k] b)⟩,
    fun a ha => ⟨⟨a, (hU a).mpr ha⟩, rfl⟩, hlift⟩
  · exact hom_ext (LinearMap.ext fun x =>
      Subtype.ext (LinearMap.congr_fun (congrArg Subtype.val hg) x))
  · exact hom_ext (TensorProduct.ext' fun y b => (hU _).mp y.2 b)

omit [Module.Finite k A] in
/-- A morphism factors through the inclusion of an annihilator exactly when the pairing kills its
values in the first variable. -/
theorem exists_comp_incl_eq_iff {ω : F ⊗ F ⟶ 𝟙_ (FDRep k A)} {K L : FDRep k A} {incl : K ⟶ F}
    (hK : IsPairingAnnihilator ω incl) (j : L ⟶ F) :
    (∃ l : L ⟶ K, l ≫ incl = j) ↔ ∀ y b, ω.1 (j.1 y ⊗ₜ[k] b) = 0 := by
  refine ⟨fun ⟨l, hl⟩ y b => hl ▸
    LinearMap.congr_fun (congrArg Subtype.val hK.2.1) (l.1 y ⊗ₜ[k] b), fun hj => ?_⟩
  obtain ⟨K₀, incl₀, hK₀, -, h₀⟩ := exists_isPairingAnnihilator ω
  obtain ⟨l, hl⟩ := hK.2.2 incl₀ hK₀.1 hK₀.2.1
  obtain ⟨l', hl'⟩ := h₀ L j hj
  exact ⟨l' ≫ l, by rw [Category.assoc, hl, hl']⟩

omit [Module.Finite k A] in
/-- A vector that the pairing kills in the first variable is in the image of the inclusion of
an annihilator. -/
theorem exists_incl_eq {ω : F ⊗ F ⟶ 𝟙_ (FDRep k A)} {K : FDRep k A} {incl : K ⟶ F}
    (hK : IsPairingAnnihilator ω incl) {a : F.V} (ha : ∀ b, ω.1 (a ⊗ₜ[k] b) = 0) :
    ∃ y, incl.1 y = a := by
  obtain ⟨K₀, incl₀, hK₀, h₀, -⟩ := exists_isPairingAnnihilator ω
  obtain ⟨l, hl⟩ := hK.2.2 incl₀ hK₀.1 hK₀.2.1
  obtain ⟨y, hy⟩ := h₀ a ha
  exact ⟨l.1 y, (LinearMap.congr_fun (congrArg Subtype.val hl) y).trans hy⟩

/-- Under an identification of the coend, the pairing kills `a` in the first variable exactly
when the form of `a` contracts the monodromy `R₁₂ R₂₁` to `0`. -/
theorem forall_pairing_eq_zero_iff (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z)
    {ω : F ⊗ F ⟶ 𝟙_ (FDRep k A)}
    (hω : letI := braidedCategory hR
      IsPairingOfCoend (𝟭 (FDRep k A)) F i ω) (a : F.V) :
    (∀ b, ω.1 (a ⊗ₜ[k] b) = 0) ↔
      TensorProduct.lid k A ((e a).rTensor A (R * TensorProduct.comm k A A R)) = 0 := by
  have key : ∀ (f g : Module.Dual k A) (Z : A ⊗[k] A),
      LinearMap.mul' k k (TensorProduct.map (f ∘ₗ (antipodeEquiv (k := k) (A := A)).symm.toLinearMap)
        g (TensorProduct.map (antipode k) (antipode k) Z)) =
      g (antipode k (TensorProduct.lid k A (f.rTensor A Z))) := by
    intro f g Z
    induction Z using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.comp_apply]
      rw [show (antipodeEquiv (k := k) (A := A)).symm.toLinearMap (antipode k x) = x from
        (antipodeEquiv (k := k) (A := A)).symm_apply_apply x]
      simp
    | add Z W hZ hW => simp only [map_add, hZ, hW]
  have hM : TensorProduct.map (antipode k) (antipode k) (R * TensorProduct.comm k A A R) =
      TensorProduct.comm k A A R * R := by
    rw [map_antipode_mul, hR.map_antipode,
      show TensorProduct.map (antipode k) (antipode k) (TensorProduct.comm k A A R) =
        TensorProduct.comm k A A R from by rw [TensorProduct.map_comm, hR.map_antipode]]
  rw [← map_eq_zero_iff (antipode k (A := A)) (antipode_bijective k A).1,
    ← Module.forall_dual_apply_eq_zero_iff k, e.surjective.forall]
  refine forall_congr' fun b => ?_
  rw [pairing_apply_eq he hω, ← hM, key]

omit [Module.Finite k A] in
/-- On matrix coefficients, the action of a central element on the first factor is
`f ↦ f (ν ·)`. -/
theorem matrixCoeff_rTensor {ν : A} (hν : ∀ x : A, ν * x = x * ν)
    (W : FDRep k A) (z : W.V ⊗[k] Module.Dual k W.V) :
    matrixCoeff W.ρ ((W.ρ ν).rTensor _ z) = matrixCoeff W.ρ z ∘ₗ LinearMap.mulLeft k ν := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul l φ =>
    refine LinearMap.ext fun x => ?_
    change φ (W.ρ x (W.ρ ν l)) = φ (W.ρ (ν * x) l)
    rw [hν, map_mul]
    rfl
  | add z z' hz hz' => rw [map_add, map_add, map_add, hz, hz', LinearMap.add_comp]

/-- Under an identification of the coend, the endomorphism `ν ⊗ 1` of a central element is
`f ↦ f (ν ·)`. -/
theorem twist_apply_eq {ν : A} (hν : ∀ x : A, ν * x = x * ν)
    (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z) {N : F.V →ₗ[k] F.V}
    (hN : ∀ X, N ∘ₗ (i X).1 = (i X).1 ∘ₗ (X.ρ ν).rTensor _) (a : F.V) :
    e (N a) = e a ∘ₗ LinearMap.mulLeft k ν := by
  obtain ⟨z, rfl⟩ : ∃ z, (i (regularModule k A)).1 z = a := ⟨_, exists_leg_eq he a⟩
  refine (congrArg e (LinearMap.congr_fun (hN _) z)).trans ?_
  rw [LinearMap.comp_apply, he, he]
  exact matrixCoeff_rTensor hν _ z

/-- Over an identified coend the endomorphism `ν ⊗ 1` of a central element exists. -/
theorem exists_twist {ν : A} (hν : ∀ x : A, ν * x = x * ν)
    (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z) :
    ∃ N : F ⟶ F, ∀ X, (i X ≫ N).1 = (i X).1 ∘ₗ (X.ρ ν).rTensor _ := by
  let N₀ : F.V →ₗ[k] F.V :=
    e.symm.toLinearMap ∘ₗ (LinearMap.mulLeft k ν).dualMap ∘ₗ e.toLinearMap
  have hN₀ : ∀ X : FDRep k A, N₀ ∘ₗ (i X).1 = (i X).1 ∘ₗ (X.ρ ν).rTensor _ := fun X => by
    refine LinearMap.ext fun z => e.injective ?_
    change e (e.symm (e ((i X).1 z) ∘ₗ LinearMap.mulLeft k ν)) =
      e ((i X).1 ((X.ρ ν).rTensor _ z))
    rw [e.apply_symm_apply, he, he]
    exact (matrixCoeff_rTensor hν X z).symm
  let t : regularModule k A ⟶ regularModule k A :=
    ⟨_, isRepHom_of_central (regularModule k A).ρ hν⟩
  exact ⟨⟨N₀, isRepHom_of_comp_surjective (i (regularModule k A))
    (fun a => ⟨_, exists_leg_eq he a⟩) (t ▷ _ ≫ i (regularModule k A)) (hN₀ _)⟩, hN₀⟩

/-- Under an identification of the coend, the two-sided integrals are the forms with
`f σ = f(1) σ = σ f`. -/
theorem isTwoSidedIntegral_iff (he : ∀ L z, e ((i L).1 z) = matrixCoeff L.ρ z)
    {hF : IsDualCoend (𝟭 (FDRep k A)) F i} {m : F ⊗ F ⟶ F}
    (hm : letI := braidedCategory hR
      IsDualCoendMul (𝟭 (FDRep k A)) hF m)
    {c : F ⟶ 𝟙_ (FDRep k A)} (hc : IsCoendCounit (𝟭 (FDRep k A)) F i c)
    (σ : 𝟙_ (FDRep k A) ⟶ F) :
    IsTwoSidedIntegral m c σ ↔ ∀ f : Module.Dual k A,
      coendMul R f (e (σ.1 (1 : k))) = f 1 • e (σ.1 (1 : k)) ∧
        coendMul R (e (σ.1 (1 : k))) f = f 1 • e (σ.1 (1 : k)) := by
  have hm' := fun L M => (hm L M).1
  have hσ : ∀ a, e (σ.1 (c.1 a)) = e a 1 • e (σ.1 (1 : k)) := fun a => by
    rw [← map_smul, ← map_smul, counit_apply_eq he hc, smul_eq_mul, mul_one]
  constructor
  · intro h f
    obtain ⟨a, rfl⟩ := e.surjective f
    constructor
    · rw [← mul_apply_eq he hm', ← hσ]
      exact congrArg e (LinearMap.congr_fun (congrArg Subtype.val h.2) a)
    · rw [← mul_apply_eq he hm', ← hσ]
      exact congrArg e (LinearMap.congr_fun (congrArg Subtype.val h.1) a)
  · intro h
    constructor <;> refine hom_ext (LinearMap.ext fun a => e.injective ?_)
    · exact (mul_apply_eq he hm' _ _).trans ((h (e a)).2.trans (hσ a).symm)
    · exact (mul_apply_eq he hm' _ _).trans ((h (e a)).1.trans (hσ a).symm)

end FDRep

end Hopf
