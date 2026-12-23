import Canon.Lemmas.Algebra.Homology.ExtEquivalence
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage
import Canon.Lemmas.LanglandsStatement.Whittaker.AffineSpaceCrystalsWeyl
import Canon.Lemmas.LanglandsStatement.Whittaker.ProjectionBijective
import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction

/-!
# Inverse images of modules over the operators along a projection of affine spaces

Through the coordinates the inverse image of modules over the differential operators of
`k[x₁, …, xₙ]` along `𝔸^(n+1) → 𝔸^n` is the pullback of D-modules: a derivation acts on a base
change by the chain rule.  So in characteristic zero the derived inverse image is bijective on
maps out of the functions, into every complex.

## Main results

* `DerivedGeometry.SmoothCrystals.inducedAction_derivation`: the chain rule;
* `DerivedGeometry.nonempty_inverseImage_projection_iso`: the comparison with the pullback;
* `DerivedGeometry.homBijective_inverseImage_projection`: the bijectivity.
-/

noncomputable section

open CategoryTheory TensorProduct Limits

universe w u

namespace DerivedGeometry

namespace SmoothCrystals

/-- A derivation acts on a base change by the chain rule. -/
theorem inducedAction_derivation {k R S : Type*} [CommRing k] [CommRing R] [CommRing S]
    [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S]
    [∀ n, Module.Finite R (PrincipalParts k R n)]
    [∀ n, Module.Projective R (PrincipalParts k R n)] (M : Type*) [AddCommGroup M] [Module R M]
    [Module (differentialOperators k R) M]
    (hM : ∀ (r : R) (m : M), (mulOperator r : differentialOperators k R) • m = r • m)
    (P : differentialOperators k S)
    (hP : ∀ s t, (P : Module.End k S) (s * t) =
      (P : Module.End k S) s * t + s * (P : Module.End k S) t)
    {ι : Type*} [Fintype ι] (c : ι → S) (Q : ι → operators k R R)
    (hQ : ∀ r, (P : Module.End k S) (algebraMap R S r) =
      ∑ j, c j * algebraMap R S ((Q j).1 r))
    (s : S) (m : M) :
    inducedAction M hM P (s ⊗ₜ[R] m) = (P : Module.End k S) s ⊗ₜ[R] m +
      ∑ j, (s * c j) ⊗ₜ[R] (toDifferentialOperator k R (Q j) • m) := by
  rw [inducedAction_tmul, show postcompose k R S P (s ⊗ₜ[R] oneOperator k R) =
    (P : Module.End k S) s ⊗ₜ[R] oneOperator k R + ∑ j, (s * c j) ⊗ₜ[R] Q j from
      transfer_ext fun r => by
        simp only [contract_postcompose, map_add, map_sum, LinearMap.add_apply,
          LinearMap.sum_apply, contractOn_tmul]
        simp only [oneOperator, Module.End.one_apply, Algebra.smul_def, hP, mul_comm _ s,
          hQ, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring]
  simp only [map_add, map_sum, LinearMap.lTensor_tmul, actionMap_apply]
  rw [show toDifferentialOperator k R (oneOperator k R) = 1 from rfl, one_smul]

end SmoothCrystals

open SmoothCrystals

attribute [local instance] functionsModule

variable (k : Type u) [Field k] (n : ℕ)

/-- The functions on `𝔸^(n+1)` over those on `𝔸^n`, along the projection. -/
abbrev projectionAlgebra :
    Algebra (MvPolynomial (Fin n) k) (MvPolynomial (Fin (n + 1)) k) :=
  (MvPolynomial.aeval (R := k) (AffineDModule.projection (k := k) (n := n))).toRingHom.toAlgebra

attribute [local instance] projectionAlgebra

/-- The projection is over the ground field. -/
theorem isScalarTower_projectionAlgebra :
    IsScalarTower k (MvPolynomial (Fin n) k) (MvPolynomial (Fin (n + 1)) k) :=
  IsScalarTower.of_algebraMap_eq fun a =>
    ((MvPolynomial.aeval (R := k) (AffineDModule.projection (k := k) (n := n))).commutes a).symm

attribute [local instance] isScalarTower_projectionAlgebra

variable [CharZero k]

/-- Modules over the operators, as D-modules on affine space. -/
abbrev weylRestriction :
    ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin n) k)) ⥤
      ModuleCat.{u} (WeylAlgebra k (Fin n)) :=
  ModuleCat.restrictScalars (polynomialWeylEquiv k n).toRingEquiv.toRingHom

variable {k n}

/-- The coordinates send polynomials to their multiplications. -/
theorem polynomialWeylEquiv_ofPolynomial (p : MvPolynomial (Fin n) k) :
    polynomialWeylEquiv k n (WeylAlgebra.ofPolynomial p) = mulOperator p :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext
    (f := (polynomialWeylEquiv k n).toAlgHom.comp WeylAlgebra.ofPolynomial) (g := mulOperator)
    fun i => (congrArg (polynomialWeylEquiv k n) (WeylAlgebra.ofPolynomial_X i)).trans
      ((polynomialCoordinates k n).differentialFrame.weylHom_X _ _ i)) p

/-- The functions of a module over the operators. -/
def functionsWeylRestriction
    (M : ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin n) k))) :
    M ≃ₗ[MvPolynomial (Fin n) k] AffineDModule.functions ((weylRestriction k n).obj M) where
  toFun m := m
  invFun m := m
  map_add' _ _ := rfl
  map_smul' p m := congrArg (· • (m : M)) (polynomialWeylEquiv_ofPolynomial p).symm
  left_inv _ := rfl
  right_inv _ := rfl

omit [CharZero k] in
/-- The chain rule along the projection. -/
theorem pderiv_aeval_projection (i : Fin (n + 1)) (r : MvPolynomial (Fin n) k) :
    MvPolynomial.pderiv i (MvPolynomial.aeval AffineDModule.projection r) =
      ∑ j, MvPolynomial.pderiv i (AffineDModule.projection (k := k) j) *
        MvPolynomial.aeval AffineDModule.projection (MvPolynomial.pderiv j r) := by
  classical
  induction r using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p l hp =>
    simp only [map_mul, MvPolynomial.aeval_X, Derivation.leibniz, smul_eq_mul, hp, map_add,
      MvPolynomial.pderiv_X, Pi.single_apply, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · rw [Finset.sum_eq_single l]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    · exact Finset.sum_congr rfl fun j _ => by ring

section

variable [∀ m, Module.Finite (MvPolynomial (Fin n) k)
    (PrincipalParts k (MvPolynomial (Fin n) k) m)]
  [∀ m, Module.Projective (MvPolynomial (Fin n) k)
    (PrincipalParts k (MvPolynomial (Fin n) k) m)]

/-- The sections of the inverse image are those of the pullback. -/
def inverseImageProjectionSections
    (M : ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin n) k))) :
    (inverseImage k (MvPolynomial (Fin n) k) (MvPolynomial (Fin (n + 1)) k)).obj M ≃+
      AffineDModule.pullback (AffineDModule.projection (k := k))
        ((weylRestriction k n).obj M) :=
  { toFun := fun x => AffineDModule.pullbackPoint
      (LinearMap.lTensor _ (functionsWeylRestriction M).toLinearMap (toTensor M x))
    invFun := fun x => LinearMap.lTensor (MvPolynomial (Fin (n + 1)) k)
      (functionsWeylRestriction M).symm.toLinearMap
      (show MvPolynomial (Fin (n + 1)) k ⊗[MvPolynomial (Fin n) k]
        AffineDModule.functions ((weylRestriction k n).obj M) from x)
    left_inv := fun x => (LinearEquiv.lTensor (MvPolynomial (Fin (n + 1)) k)
      (functionsWeylRestriction M)).symm_apply_apply (toTensor M x)
    right_inv := fun _ => (LinearEquiv.lTensor (MvPolynomial (Fin (n + 1)) k)
      (functionsWeylRestriction M)).apply_symm_apply _
    map_add' := fun x y => (congrArg _ (map_add (toTensor M) x y)).trans (map_add _ _ _) }

/-- The identification of the sections respects the action of the Weyl algebra. -/
theorem inverseImageProjectionSections_smul
    (M : ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin n) k)))
    (a : WeylAlgebra k (Fin (n + 1)))
    (x : (weylRestriction k (n + 1)).obj ((inverseImage k (MvPolynomial (Fin n) k)
      (MvPolynomial (Fin (n + 1)) k)).obj M)) :
    inverseImageProjectionSections M (a • x) = a • inverseImageProjectionSections M x := by
  refine ExponentialPullback.map_smul_of_generators
    (M := (weylRestriction k (n + 1)).obj ((inverseImage k (MvPolynomial (Fin n) k)
      (MvPolynomial (Fin (n + 1)) k)).obj M))
    (inverseImageProjectionSections M).toAddMonoidHom (fun p x => ?_) (fun i x => ?_) a x
  · refine Eq.trans ?_ (AffineDModule.ofPolynomial_smul_pullbackPoint p _).symm
    refine congrArg AffineDModule.pullbackPoint ?_
    refine Eq.trans (congrArg (LinearMap.lTensor _ (functionsWeylRestriction M).toLinearMap)
      ((congrArg (fun P => toTensor M (P • x)) (polynomialWeylEquiv_ofPolynomial p)).trans
        ((toTensor_smul M _ x).trans
          (inducedAction_mulOperator M (mulOperator_smul M) p _)))) ?_
    exact ((TensorProduct.AlgebraTensorModule.lTensor (MvPolynomial (Fin (n + 1)) k)
      (MvPolynomial (Fin (n + 1)) k)) (functionsWeylRestriction M).toLinearMap).map_smul p _
  · refine Eq.trans ?_ (AffineDModule.D_smul_pullbackPoint i _).symm
    refine congrArg AffineDModule.pullbackPoint ?_
    refine Eq.trans (congrArg (LinearMap.lTensor _ (functionsWeylRestriction M).toLinearMap)
      ((congrArg (fun P => toTensor M (P • x))
        (((polynomialCoordinates k (n + 1)).differentialFrame.weylHom_D
          (polynomialCoordinates k (n + 1)).coord _ i :
            polynomialWeylEquiv k (n + 1) (WeylAlgebra.D i) =
              (polynomialCoordinates k (n + 1)).derivOperator i))).trans
        (toTensor_smul M _ x))) ?_
    show LinearMap.lTensor _ (functionsWeylRestriction M).toLinearMap
        (inducedAction M (mulOperator_smul M) ((polynomialCoordinates k (n + 1)).derivOperator i)
          (toTensor M x)) =
      AffineDModule.pullbackDel (AffineDModule.projection (k := k))
        ((weylRestriction k n).obj M) i
        (LinearMap.lTensor _ (functionsWeylRestriction M).toLinearMap (toTensor M x))
    generalize toTensor M x = y
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero]; exact (map_zero _).symm
    | add y z hy hz => simp only [map_add, hy, hz]; exact (map_add _ _ _).symm
    | tmul s m =>
      rw [inducedAction_derivation M (mulOperator_smul M)
        ((polynomialCoordinates k (n + 1)).derivOperator i)
        (fun s t => (((polynomialCoordinates k (n + 1)).deriv i).leibniz s t).trans
          ((add_comm _ _).trans (congrArg (· + _) (mul_comm _ _))))
        (fun j => MvPolynomial.pderiv i (AffineDModule.projection (k := k) j))
        (fun j => ⟨_, (mem_operators k _ _).2
          ((polynomialCoordinates k n).derivOperator j).2⟩)
        (fun r => by
          show (polynomialCoordinates k (n + 1)).deriv i
            (MvPolynomial.aeval AffineDModule.projection r) = _
          rw [polynomialCoordinates_deriv, pderiv_aeval_projection]
          refine Finset.sum_congr rfl fun j _ => congrArg (HMul.hMul _) (congrArg _ ?_)
          exact (DFunLike.congr_fun (polynomialCoordinates_deriv k n j) r).symm) s m,
        map_add, map_sum]
      refine Eq.trans ?_ (AffineDModule.pullbackDel_tmul (AffineDModule.projection (k := k))
        ((weylRestriction k n).obj M) i s (functionsWeylRestriction M m)).symm
      refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun j _ => ?_)
      · exact congrArg (· ⊗ₜ[MvPolynomial (Fin n) k] functionsWeylRestriction M m)
          (DFunLike.congr_fun (polynomialCoordinates_deriv k (n + 1) i) s)
      · exact congrArg (fun P : differentialOperators k (MvPolynomial (Fin n) k) =>
          (s * MvPolynomial.pderiv i (AffineDModule.projection (k := k) j))
            ⊗ₜ[MvPolynomial (Fin n) k] functionsWeylRestriction M (P • m))
          ((polynomialCoordinates k n).differentialFrame.weylHom_D
            (polynomialCoordinates k n).coord _ j).symm
/-- The inverse image along the projection is the pullback of D-modules. -/
theorem nonempty_inverseImage_projection_iso :
    Nonempty (inverseImage k (MvPolynomial (Fin n) k) (MvPolynomial (Fin (n + 1)) k) ⋙
        weylRestriction k (n + 1) ≅
      weylRestriction k n ⋙ AffineDModule.projectionPullback k n) := by
  refine ⟨NatIso.ofComponents (fun M =>
    (show ((weylRestriction k (n + 1)).obj ((inverseImage k (MvPolynomial (Fin n) k)
        (MvPolynomial (Fin (n + 1)) k)).obj M) : ModuleCat.{u} (WeylAlgebra k (Fin (n + 1)))) ≃ₗ[
          WeylAlgebra k (Fin (n + 1))]
        (AffineDModule.pullback (AffineDModule.projection (k := k))
          ((weylRestriction k n).obj M) : ModuleCat.{u} (WeylAlgebra k (Fin (n + 1)))) from
      { inverseImageProjectionSections M with
        map_smul' := inverseImageProjectionSections_smul M }).toModuleIso) fun {M N} u => ?_⟩
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  show AffineDModule.pullbackPoint (LinearMap.lTensor _ _ (LinearMap.lTensor _ _ (toTensor M x)))
    = AffineDModule.pullbackPoint (AffineDModule.pullbackMap _
      (LinearMap.lTensor _ _ (toTensor M x)))
  generalize toTensor M x = y
  induction y using TensorProduct.induction_on with
  | zero => simp only [map_zero]; exact (map_zero _).symm
  | add y z hy hz => simp only [map_add, hy, hz]; exact (map_add _ _ _).symm
  | tmul s m => rfl

variable [PreservesFiniteLimits
    (inverseImage k (MvPolynomial (Fin n) k) (MvPolynomial (Fin (n + 1)) k))]
  [PreservesFiniteColimits
    (inverseImage k (MvPolynomial (Fin n) k) (MvPolynomial (Fin (n + 1)) k))]
  [HasDerivedCategory.{w} (ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin n) k)))]
  [HasDerivedCategory.{w}
    (ModuleCat.{u} (differentialOperators k (MvPolynomial (Fin (n + 1)) k)))]

/-- **The derived inverse image along a projection is bijective on maps out of the functions.** -/
theorem homBijective_inverseImage_projection :
    (inverseImage k (MvPolynomial (Fin n) k)
        (MvPolynomial (Fin (n + 1)) k)).mapDerivedCategory.homBijective
      ((DerivedCategory.singleFunctor _ 0).obj
        (functionsAsOperatorModule k (MvPolynomial (Fin n) k))) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (WeylAlgebra k (Fin n)))
  let := HasDerivedCategory.standard (ModuleCat.{u} (WeylAlgebra k (Fin (n + 1))))
  let Ψ := inverseImage k (MvPolynomial (Fin n) k) (MvPolynomial (Fin (n + 1)) k)
  let W := weylRestriction k n
  let W' := weylRestriction k (n + 1)
  let p := AffineDModule.projectionPullback k n
  obtain ⟨i⟩ := nonempty_inverseImage_projection_iso (k := k) (n := n)
  obtain ⟨j⟩ := nonempty_functionsAsOperatorModule_iso k n
  let X := (DerivedCategory.singleFunctor _ 0).obj
    (functionsAsOperatorModule k (MvPolynomial (Fin n) k))
  let eX : W.mapDerivedCategory.obj X ≅ (DerivedCategory.singleFunctor _ 0).obj
      (AffineDModule.structureSheaf k (Fin n)) :=
    (W.mapDerivedCategorySingleFunctor 0).app _ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
      (W.mapIso j ≪≫ ((ModuleCat.restrictScalarsComp'App _ _ (RingHom.id _)
        (RingHom.ext fun a => ((polynomialWeylEquiv k n).symm_apply_apply a).symm) _).symm ≪≫
          ModuleCat.restrictScalarsId'App _ rfl _))
  let e : Ψ.mapDerivedCategory ⋙ W'.mapDerivedCategory ≅
      W.mapDerivedCategory ⋙ p.mapDerivedCategory :=
    (Functor.mapDerivedComp Ψ W').symm ≪≫ NatIso.mapDerived i ≪≫ Functor.mapDerivedComp W p
  intro Y
  have hp : Function.Bijective (p.mapDerivedCategory.map :
      (W.mapDerivedCategory.obj X ⟶ W.mapDerivedCategory.obj Y) → _) :=
    p.mapDerivedCategory.homBijective.prop_of_iso eX.symm
      AffineDModule.homBijective_structureSheaf _
  have h : Function.Bijective fun f : X ⟶ Y =>
      W'.mapDerivedCategory.map (Ψ.mapDerivedCategory.map f) := by
    have hc : Function.Bijective fun f : X ⟶ Y =>
        (e.app X).hom ≫ p.mapDerivedCategory.map (W.mapDerivedCategory.map f) ≫ (e.app Y).inv :=
      ((Iso.homCongr (e.app X).symm (e.app Y).symm).bijective).comp
        (hp.comp (Functor.FullyFaithful.ofFullyFaithful W.mapDerivedCategory).homEquiv.bijective)
    convert hc using 2 with f
    exact ((Iso.eq_comp_inv (e.app Y)).2 (e.hom.naturality f)).trans (Category.assoc _ _ _)
  exact (Function.Bijective.of_comp_iff'
    (Functor.FullyFaithful.ofFullyFaithful W'.mapDerivedCategory).homEquiv.bijective _).1 h

end

end DerivedGeometry

end
