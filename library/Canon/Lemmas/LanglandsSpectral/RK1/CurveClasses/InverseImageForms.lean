import Canon.Lemmas.DerivedGeometry.SmoothCrystals.InverseImage
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.Projective
import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.FunctionsResolution

/-!
# Inverse images of the de Rham resolution of the functions

Along a map of algebras with one coordinate each, the inverse image of the functions is the
functions, and the resolution of the functions of the target maps to the inverse image of that of
the source by the chain rule.  The inverse image of the augmentation stays a quasi-isomorphism, as
the resolution splits over functions, and the map of a form goes to the map of its pullback.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Schnell, Algebraic D-modules (lecture notes), Definition 14.2, Example 14.3; Etingof,
Introduction to algebraic D-modules.

## Main definitions

* `LanglandsSpectral.CurveClasses.functionsPullback`: the inverse image of the functions.
* `LanglandsSpectral.CurveClasses.chainRule`: the map of resolutions.

## Main results

* `chainRule_comp_augmentation`, `chainRule_comp_formMap`
* `quasiIso_map_augmentationAt`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.SmoothCrystals ComplexShape
open scoped TensorProduct

namespace LanglandsSpectral.CurveClasses

attribute [local instance] functionsModule

variable {k R S : Type u} [Field k] [CharZero k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth k R]

/-- An elementary tensor in an inverse image. -/
def pullTmul (M : ModuleCat.{u} (differentialOperators k R)) (s : S) (m : M) :
    (inverseImage k R S).obj M :=
  s ⊗ₜ[R] m

omit [CharZero k] in
/-- The inverse image of a map on elementary tensors. -/
theorem map_pullTmul {M N : ModuleCat.{u} (differentialOperators k R)} (φ : M ⟶ N) (s : S)
    (m : M) : ((inverseImage k R S).map φ).hom (pullTmul M s m) = pullTmul N s (φ.hom m) :=
  rfl

section Rid

variable (M : ModuleCat.{u} (differentialOperators k R)) (φ : M →+ R)
  (hφ : ∀ (Q : differentialOperators k R) (x : M), φ (Q • x) = (Q : Module.End k R) (φ x))

/-- Multiplication from the inverse image of a module that maps to the functions. -/
def pullEval : S ⊗[R] M →+ S :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun s => AddMonoidHom.mk' (fun x => s * algebraMap R S (φ x))
        fun x x' => by rw [map_add, map_add, mul_add])
      fun s s' => AddMonoidHom.ext fun x => add_mul _ _ _)
    fun a s x => by
      change (a • s) * algebraMap R S (φ x) =
        s * algebraMap R S (φ ((mulOperator a : differentialOperators k R) • x))
      rw [hφ, Algebra.smul_def]
      change _ = s * algebraMap R S (a * φ x)
      rw [map_mul]
      ring

omit [CharZero k] [Algebra k S] [IsScalarTower k R S] [Algebra.Smooth k R] in
/-- Multiplication on elementary tensors. -/
theorem pullEval_tmul (s : S) (x : M) :
    pullEval M φ hφ (s ⊗ₜ[R] x) = s * algebraMap R S (φ x) :=
  rfl

omit [CharZero k] in
/-- Multiplication is linear over the operators. -/
theorem pullEval_smul (P : differentialOperators k S) (x : S ⊗[R] M) :
    pullEval M φ hφ (inducedAction M (mulOperator_smul M) P x) =
      (P : Module.End k S) (pullEval M φ hφ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s r =>
    have hw : ∀ w : S ⊗[R] operators k R R,
        pullEval M φ hφ (LinearMap.lTensor S (actionMap M (mulOperator_smul M) r) w) =
          contract k R S w (φ r) := by
      intro w
      induction w using TensorProduct.induction_on with
      | zero => simp
      | add w w' hw hw' => simp only [map_add, LinearMap.add_apply, hw, hw']
      | tmul t Q =>
        rw [LinearMap.lTensor_tmul, contractOn_tmul, actionMap_apply, pullEval_tmul, hφ,
          Algebra.smul_def, mul_comm]
        rfl
    rw [inducedAction_tmul, hw, contract_postcompose, contractOn_tmul, pullEval_tmul]
    refine congrArg _ ?_
    change (1 : Module.End k R) (φ r) • s = _
    rw [Module.End.one_apply, Algebra.smul_def, mul_comm]

/-- Multiplication as a map over the operators. -/
def pullEvalHom : (inverseImage k R S).obj M ⟶ functionsObj k S :=
  ModuleCat.ofHom (X := (inverseImage k R S).obj M) (Y := S)
    { toFun := fun x => pullEval M φ hφ (toTensor M x)
      map_add' := fun x y => (congrArg _ (map_add (toTensor M) x y)).trans (map_add _ _ _)
      map_smul' := fun P x => (congrArg _ (toTensor_smul M P x)).trans
        (pullEval_smul M φ hφ P (toTensor M x)) }

omit [CharZero k] in
/-- The map on elementary tensors. -/
theorem pullEvalHom_pullTmul (s : S) (x : M) :
    (pullEvalHom M φ hφ).hom (pullTmul M s x) = s * algebraMap R S (φ x) :=
  rfl

omit [CharZero k] in
/-- Multiplication is bijective when the module is the functions. -/
theorem bijective_pullEvalHom (hb : Function.Bijective φ) :
    Function.Bijective (pullEvalHom (S := S) M φ hφ).hom := by
  obtain ⟨x₁, hx₁⟩ := hb.2 1
  refine Function.bijective_iff_has_inverse.2 ⟨fun s => pullTmul M s x₁, fun x => ?_, fun s => ?_⟩
  · change (pullEval M φ hφ (toTensor M x)) ⊗ₜ[R] x₁ = toTensor M x
    induction (toTensor M x : S ⊗[R] M) using TensorProduct.induction_on with
    | zero => rw [map_zero, TensorProduct.zero_tmul]
    | add x y hx hy => rw [map_add, TensorProduct.add_tmul, hx, hy]
    | tmul s r =>
      rw [pullEval_tmul, show s * algebraMap R S (φ r) = φ r • s by
        rw [Algebra.smul_def, mul_comm], TensorProduct.smul_tmul]
      refine congrArg (fun y : M => s ⊗ₜ[R] y) (hb.1 ?_)
      change φ ((mulOperator (φ r) : differentialOperators k R) • x₁) = φ r
      rw [hφ, hx₁]
      exact mul_one _
  · change s * algebraMap R S (φ x₁) = s
    rw [hx₁, map_one, mul_one]

end Rid

omit [CharZero k] in
/-- **The inverse image of a resolution of the functions is short exact**: it splits over
functions. -/
theorem shortExact_map_inverseImage {T : ShortComplex (ModuleCat.{u} (differentialOperators k R))}
    (hT : T.ShortExact) (φ : T.X₃ →+ R)
    (hφ : ∀ (Q : differentialOperators k R) (x : T.X₃), φ (Q • x) = (Q : Module.End k R) (φ x))
    (hb : Function.Injective φ) (x₁ : T.X₂) (hx₁ : φ (T.g.hom x₁) = 1) :
    (T.map (inverseImage k R S)).ShortExact := by
  let σ : T.X₃ →ₗ[R] T.X₂ :=
    { toFun := fun x => φ x • x₁
      map_add' := fun x y => by rw [map_add, add_smul]
      map_smul' := fun r x => by
        change φ ((mulOperator r : differentialOperators k R) • x) • x₁ = r • φ x • x₁
        rw [hφ, ← mul_smul]
        rfl }
  have hσ : ∀ x, T.g.hom (σ x) = x := fun x => hb (by
    change φ (T.g.hom ((mulOperator (φ x) : differentialOperators k R) • x₁)) = φ x
    rw [map_smul, hφ, hx₁]
    exact mul_one _)
  have hf : Function.Injective T.f.hom := (ModuleCat.mono_iff_injective _).1 hT.mono_f
  have hex : ∀ x, ∃! y, T.f.hom y = x - σ (T.g.hom x) := fun x => by
    have h₀ : T.g.hom (x - σ (T.g.hom x)) = 0 := by rw [map_sub, hσ, sub_self]
    obtain ⟨y, hy⟩ := (ShortComplex.moduleCat_exact_iff T).1 hT.exact _ h₀
    exact ⟨y, hy, fun z hz => hf (hz.trans hy.symm)⟩
  choose ρ hρ hρu using hex
  let ρ' : T.X₂ →ₗ[R] T.X₁ :=
    { toFun := ρ
      map_add' := fun x y => (hρu _ _ (by
        change T.f.hom (ρ x + ρ y) = _
        rw [map_add, hρ, hρ, map_add, map_add]
        abel)).symm
      map_smul' := fun r x => (hρu _ _ (by
        change functionsMap T.f (r • ρ x) = r • x - σ (functionsMap T.g (r • x))
        rw [map_smul, map_smul, map_smul, ← smul_sub]
        exact congrArg (r • ·) (hρ x))).symm }
  have e₁ : ρ' ∘ₗ functionsMap T.f = LinearMap.id := LinearMap.ext fun y => (hρu _ y (by
    have h₀ : T.g.hom (T.f.hom y) = 0 :=
      congr((($(T.zero)).hom : T.X₁ → T.X₃) y)
    change T.f.hom y = T.f.hom y - σ (T.g.hom (T.f.hom y))
    rw [h₀, map_zero, sub_zero])).symm
  have e₂ : functionsMap T.f ∘ₗ ρ' + σ ∘ₗ functionsMap T.g = LinearMap.id :=
    LinearMap.ext fun x => by
      change T.f.hom (ρ x) + σ (T.g.hom x) = x
      rw [hρ, sub_add_cancel]
  have e₃ : functionsMap T.g ∘ₗ σ = LinearMap.id := LinearMap.ext hσ
  have h₁ : ∀ x : S ⊗[R] T.X₂, LinearMap.lTensor S (functionsMap T.g) x = 0 →
      LinearMap.lTensor S (functionsMap T.f) (LinearMap.lTensor S ρ' x) = x := fun x hx => by
    have := LinearMap.congr_fun (congrArg (LinearMap.lTensor S) e₂) x
    rwa [LinearMap.lTensor_add, LinearMap.add_apply, LinearMap.lTensor_comp_apply,
      LinearMap.lTensor_comp_apply, hx, map_zero, add_zero, LinearMap.lTensor_id,
      LinearMap.id_apply] at this
  have h₂ : Function.Injective (LinearMap.lTensor S (functionsMap T.f)) :=
    Function.LeftInverse.injective (g := LinearMap.lTensor S ρ') fun y => by
      rw [← LinearMap.lTensor_comp_apply, e₁, LinearMap.lTensor_id, LinearMap.id_apply]
  have h₃ : Function.Surjective (LinearMap.lTensor S (functionsMap T.g)) :=
    Function.RightInverse.surjective (g := LinearMap.lTensor S σ) fun y => by
      rw [← LinearMap.lTensor_comp_apply, e₃, LinearMap.lTensor_id, LinearMap.id_apply]
  exact ShortComplex.ShortExact.mk'
    ((ShortComplex.moduleCat_exact_iff _).2 fun x hx => ⟨_, h₁ x hx⟩)
    ((ModuleCat.mono_iff_injective _).2 h₂) ((ModuleCat.epi_iff_surjective _).2 h₃)

variable (k R S) in
/-- **The inverse image of the functions is the functions.** -/
def functionsPullback : (inverseImage k R S).obj (functionsObj k R) ≅ functionsObj k S :=
  (LinearEquiv.ofBijective (pullEvalHom (functionsObj k R) (AddMonoidHom.id R) fun _ _ => rfl).hom
    (bijective_pullEvalHom (functionsObj k R) _ _ Function.bijective_id)).toModuleIso

omit [CharZero k] in
/-- The inverse image of the functions on elementary tensors. -/
theorem functionsPullback_pullTmul (s : S) (r : R) :
    (functionsPullback k R S).hom.hom (pullTmul (functionsObj k R) s r) =
      s * algebraMap R S r :=
  rfl

variable (c : CoordinateSystem k R (Fin 1)) (c' : CoordinateSystem k S (Fin 1))

/-- The derivative of the coordinate of the source along the coordinate of the target. -/
def coordinateSlope : S :=
  c'.deriv 0 (algebraMap R S (c.coord 0))

omit [CharZero k] [Algebra.Smooth k R] in
/-- **The chain rule.** -/
theorem deriv_algebraMap (r : R) :
    c'.deriv 0 (algebraMap R S r) = coordinateSlope c c' * algebraMap R S (c.deriv 0 r) := by
  let d : Derivation k R S := (c'.deriv 0).compAlgebraMap R
  let e : Derivation k R S :=
    coordinateSlope c c' • (Algebra.linearMap R S).compDer (c.deriv 0)
  have h : d = e := c.derivation_ext fun j => by
    obtain rfl := Subsingleton.elim j 0
    change c'.deriv 0 (algebraMap R S (c.coord 0)) =
      coordinateSlope c c' * algebraMap R S (c.deriv 0 (c.coord 0))
    rw [c.deriv_coord, if_pos rfl, map_one, mul_one, coordinateSlope]
  exact Derivation.congr_fun h r

/-- The map from the operators of the target to the inverse image of those of the source given
by a function. -/
abbrev operatorsPullback (a : S) :
    operatorsObj k S ⟶ (inverseImage k R S).obj (operatorsObj k R) :=
  Semipurity.toTrivial (N := (inverseImage k R S).obj (operatorsObj k R))
    (pullTmul (operatorsObj k R) a (1 : differentialOperators k R))

omit [CharZero k] in
/-- The value at the identity operator. -/
theorem operatorsPullback_apply_one (a : S) :
    (operatorsPullback (k := k) (R := R) a).hom (1 : differentialOperators k S) =
      pullTmul (operatorsObj k R) a (1 : differentialOperators k R) :=
  one_smul (differentialOperators k S) _

include c c' in
/-- The coordinate derivation on an elementary tensor with coefficient one. -/
theorem op_smul_pullTmul (M : ModuleCat.{u} (differentialOperators k R)) (x : M) :
    c'.differentialFrame.op 0 • pullTmul M (1 : S) x =
      pullTmul M (coordinateSlope c c') (c.differentialFrame.op 0 • x) := by
  change inducedAction M (mulOperator_smul M) (c'.differentialFrame.op 0) ((1 : S) ⊗ₜ[R] x) =
    coordinateSlope c c' ⊗ₜ[R] (c.differentialFrame.op 0 • x)
  let Q : operators k R R := ⟨(c.deriv 0 : R →ₗ[k] R),
    (mem_operators k R R).2 ⟨1, Derivation.isDifferentialOperatorLE_one _⟩⟩
  rw [inducedAction_tmul, show postcompose k R S (c'.differentialFrame.op 0)
      ((1 : S) ⊗ₜ[R] oneOperator k R) = coordinateSlope c c' ⊗ₜ[R] Q from
    transfer_ext fun r => by
      rw [contract_postcompose, contractOn_tmul, contractOn_tmul]
      change c'.deriv 0 ((1 : Module.End k R) r • (1 : S)) = c.deriv 0 r • coordinateSlope c c'
      rw [Module.End.one_apply, Algebra.smul_def, mul_one, Algebra.smul_def,
        deriv_algebraMap c c', mul_comm], LinearMap.lTensor_tmul, actionMap_apply]
  rfl

omit [CharZero k] in
/-- The composite of a map given by a function with the inverse image of a map to the functions. -/
theorem operatorsPullback_comp (a : S) (r : R) :
    operatorsPullback (k := k) (R := R) a ≫ (inverseImage k R S).map (evalAt r) ≫
      (functionsPullback k R S).hom = evalAt (a * algebraMap R S r) := by
  refine operators_hom_ext ?_
  rw [evalAt_apply_one]
  change (functionsPullback k R S).hom.hom (((inverseImage k R S).map (evalAt r)).hom
    ((operatorsPullback a).hom (1 : differentialOperators k S))) = _
  rw [operatorsPullback_apply_one, map_pullTmul, evalAt_apply_one]
  exact functionsPullback_pullTmul a r

/-- The chain rule as a square of maps of free modules. -/
theorem operatorsPullback_mulDeriv :
    operatorsPullback (coordinateSlope c c') ≫ (inverseImage k R S).map (mulDeriv c) =
      mulDeriv c' ≫ operatorsPullback (1 : S) := by
  refine operators_hom_ext ?_
  rw [mulDeriv_comp_apply_one, operatorsPullback_apply_one, op_smul_pullTmul c c']
  change ((inverseImage k R S).map (mulDeriv c)).hom
    ((operatorsPullback (coordinateSlope c c')).hom (1 : differentialOperators k S)) = _
  rw [operatorsPullback_apply_one, map_pullTmul, Semipurity.rightMul_apply, one_mul]
  exact congrArg (pullTmul (operatorsObj k R) (coordinateSlope c c'))
    (mul_one (c.differentialFrame.op 0)).symm

/-- A conjugate map read through a functor. -/
theorem map_conj_comp {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {X Y M N : C}
    {A A' B B' : D} (q : A' ⟶ A) (a : A ⟶ G.obj M) (i : X ≅ M) (φ : M ⟶ N) (j : Y ≅ N)
    (b : G.obj N ⟶ B) (r : B ⟶ B') :
    (q ≫ a ≫ G.map i.inv) ≫ G.map (i.hom ≫ φ ≫ j.inv) ≫ G.map j.hom ≫ b ≫ r =
      q ≫ (a ≫ G.map φ ≫ b) ≫ r := by
  simp only [Category.assoc, G.map_comp]
  rw [← G.map_comp_assoc i.inv i.hom, Iso.inv_hom_id, G.map_id, Category.id_comp,
    ← G.map_comp_assoc j.inv j.hom, Iso.inv_hom_id, G.map_id, Category.id_comp]

/-- A map into a conjugate read through a functor. -/
theorem map_conj_self {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {X Y M N : C}
    {B : D} (i : X ⟶ M) (φ : M ⟶ N) (j : Y ≅ N) (b : B ≅ G.obj N) :
    (G.map (i ≫ φ ≫ j.inv) ≫ G.map j.hom ≫ b.inv) ≫ b.hom = G.map i ≫ G.map φ := by
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← G.map_comp]

variable {m n : ℤ} (h : (up ℤ).Rel m n)

/-- The inverse image of complexes. -/
abbrev pullComplexes (k R S : Type u) [Field k] [CommRing R] [CommRing S] [Algebra k R]
    [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Algebra.Smooth k R] :
    CochainComplex (ModuleCat.{u} (differentialOperators k R)) ℤ ⥤
      CochainComplex (ModuleCat.{u} (differentialOperators k S)) ℤ :=
  (inverseImage k R S).mapHomologicalComplex (up ℤ)

/-- The inverse image of the functions in a degree. -/
def functionsAtPullback (j : ℤ) :
    (pullComplexes k R S).obj (functionsAt k R j) ≅ functionsAt k S j :=
  (HomologicalComplex.singleMapHomologicalComplex (inverseImage k R S) (up ℤ) j).app _ ≪≫
    (HomologicalComplex.single _ (up ℤ) j).mapIso (functionsPullback k R S)

omit [CharZero k] in
/-- The inverse image of the functions in their degree. -/
theorem functionsAtPullback_f (j : ℤ) :
    (functionsAtPullback (k := k) (R := R) (S := S) j).hom.f j =
      (inverseImage k R S).map (HomologicalComplex.singleObjXSelf (up ℤ) j _).hom ≫
        (functionsPullback k R S).hom ≫ (HomologicalComplex.singleObjXSelf (up ℤ) j _).inv := by
  simp only [functionsAtPullback, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    HomologicalComplex.comp_f, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.single_map_f_self]
  exact (Category.assoc _ _ _).trans
    (congrArg (CategoryStruct.comp _) (Iso.inv_hom_id_assoc _ _))

include c c' in
/-- The chain rule commutes with the differentials of the resolutions. -/
theorem operatorsPullback_comp_map_d (hne : m ≠ n) :
    (operatorsPullback (coordinateSlope c c') ≫
        (inverseImage k R S).map (HomologicalComplex.doubleXIso₀ (mulDeriv c) h).inv) ≫
      (inverseImage k R S).map ((resolutionAt c h).d m n) =
    mulDeriv c' ≫ operatorsPullback (1 : S) ≫
      (inverseImage k R S).map (HomologicalComplex.doubleXIso₁ (mulDeriv c) h hne).inv := by
  rw [Category.assoc, ← Functor.map_comp, HomologicalComplex.double_d _ _ hne,
    Iso.inv_hom_id_assoc, Functor.map_comp, ← Category.assoc,
    operatorsPullback_mulDeriv c c', Category.assoc]

/-- The chain rule ends in degree `n`. -/
theorem operatorsPullback_comp_map_d_top (hne : m ≠ n) (j : ℤ) :
    (operatorsPullback (1 : S) ≫
      (inverseImage k R S).map (HomologicalComplex.doubleXIso₁ (mulDeriv c) h hne).inv) ≫
        (inverseImage k R S).map ((resolutionAt c h).d n j) = 0 := by
  rw [HomologicalComplex.double_d_eq_zero₀ (mulDeriv c) h n j hne.symm, Functor.map_zero,
    comp_zero]

/-- **The chain rule, as a map of resolutions.** -/
def chainRule : resolutionAt c' h ⟶ (pullComplexes k R S).obj (resolutionAt c h) :=
  HomologicalComplex.mkHomFromDouble _ (fun e => by simp [e] at h)
    (operatorsPullback (coordinateSlope c c') ≫
      (inverseImage k R S).map (HomologicalComplex.doubleXIso₀ (mulDeriv c) h).inv)
    (operatorsPullback (1 : S) ≫ (inverseImage k R S).map
      (HomologicalComplex.doubleXIso₁ (mulDeriv c) h (fun e => by simp [e] at h)).inv)
    (operatorsPullback_comp_map_d c c' h (fun e => by simp [e] at h))
    (fun j _ => operatorsPullback_comp_map_d_top c h (fun e => by simp [e] at h) j)

/-- The chain rule carries the augmentation to the augmentation. -/
theorem chainRule_comp_augmentation :
    chainRule c c' h ≫ (pullComplexes k R S).map (augmentationAt c h) ≫
      (functionsAtPullback n).hom = augmentationAt c' h := by
  have hmn : m ≠ n := fun e => by simp [e] at h
  refine HomologicalComplex.from_double_hom_ext
    ((HomologicalComplex.isZero_single_obj_X (up ℤ) n _ m hmn).eq_of_tgt _ _) ?_
  have e₁ := operatorsPullback_comp (k := k) (R := R) (S := S) (1 : S) (1 : R)
  rw [map_one, mul_one] at e₁
  refine (congrArg₂ (· ≫ ·) (HomologicalComplex.mkHomFromDouble_f₁ h hmn _ _ _ _)
    (congrArg₂ (fun a b => (inverseImage k R S).map a ≫ b)
      (HomologicalComplex.mkHomFromDouble_f₁ h hmn _ _ _ _) (functionsAtPullback_f n))).trans ?_
  refine Eq.trans ?_ (HomologicalComplex.mkHomFromDouble_f₁ h hmn _ _ _ _).symm
  exact (map_conj_comp (inverseImage k R S) _ _ _ _ _ _ _).trans
    (congrArg (fun q => _ ≫ q ≫ _) e₁)

/-- The chain rule carries the map of a form to the map of its pullback. -/
theorem chainRule_comp_formMap (ω : R) :
    chainRule c c' rel_neg_one_zero ≫ (pullComplexes k R S).map (formMap c ω) ≫
      (functionsAtPullback (-1)).hom =
        formMap c' (coordinateSlope c c' * algebraMap R S ω) := by
  refine HomologicalComplex.from_double_hom_ext ?_
    ((HomologicalComplex.isZero_single_obj_X (up ℤ) (-1) _ 0 (by decide)).eq_of_tgt _ _)
  refine (congrArg₂ (· ≫ ·) (HomologicalComplex.mkHomFromDouble_f₀ rel_neg_one_zero (by decide)
      _ _ _ _)
    (congrArg₂ (fun a b => (inverseImage k R S).map a ≫ b) (formMap_f c ω)
      (functionsAtPullback_f (-1)))).trans ?_
  refine Eq.trans ?_ (formMap_f c' _).symm
  exact (map_conj_comp (inverseImage k R S) _ _ _ _ _ _ _).trans
    (congrArg (fun q => _ ≫ q ≫ _) (operatorsPullback_comp _ ω))

/-- The inverse image of the augmentation in its degree. -/
theorem map_augmentationAt_f (hne : m ≠ n) :
    ((pullComplexes k R S).map (augmentationAt c h) ≫
      (HomologicalComplex.singleMapHomologicalComplex (inverseImage k R S) (up ℤ) n).hom.app _).f
        n ≫
        (HomologicalComplex.singleObjXSelf (up ℤ) n _).hom =
      (inverseImage k R S).map (HomologicalComplex.doubleXIso₁ (mulDeriv c) h hne).hom ≫
        (inverseImage k R S).map (evalAt (1 : R)) := by
  refine (congrArg (· ≫ (HomologicalComplex.singleObjXSelf (up ℤ) n _).hom) (congrArg₂ (· ≫ ·)
    (congrArg (inverseImage k R S).map (HomologicalComplex.mkHomFromDouble_f₁ h hne _ _ _ _))
    (HomologicalComplex.singleMapHomologicalComplex_hom_app_self (inverseImage k R S) (up ℤ) n
      (functionsObj k R)))).trans ?_
  exact map_conj_self (inverseImage k R S) _ _ _ _

/-- **The inverse image of the augmentation is a quasi-isomorphism.** -/
theorem quasiIso_map_augmentationAt :
    QuasiIso ((pullComplexes k R S).map (augmentationAt c h)) := by
  have hne : m ≠ n := fun e => by simp [e] at h
  let G := inverseImage k R S
  let i₀ := HomologicalComplex.doubleXIso₀ (mulDeriv c) h
  let i₁ := HomologicalComplex.doubleXIso₁ (mulDeriv c) h hne
  have hS := shortExact_map_inverseImage (S := S) (shortExact_evalAt_one c) (AddMonoidHom.id R)
    (fun _ _ => rfl) Function.injective_id (1 : differentialOperators k R)
      (evalAt_apply_one (k := k) (1 : R))
  have := HomologicalComplex.isZero_double_X (mulDeriv c) h
  have hd : G.map ((resolutionAt c h).d m n) =
      G.map i₀.hom ≫ G.map (mulDeriv c) ≫ G.map i₁.inv := by
    rw [HomologicalComplex.double_d _ _ hne, G.map_comp, G.map_comp]
  have hw₀ : G.map (mulDeriv c) ≫ G.map (evalAt (1 : R)) = 0 :=
    (G.map_comp _ _).symm.trans ((congrArg G.map (operators_hom_ext
      ((mulDeriv_comp_apply_one c _).trans ((congrArg _ (evalAt_apply_one 1)).trans
        (op_smul_one c))))).trans (G.map_zero _ _))
  have hw : G.map ((resolutionAt c h).d m n) ≫ G.map i₁.hom ≫ G.map (evalAt (1 : R)) = 0 := by
    rw [hd, Category.assoc, Category.assoc, ← G.map_comp_assoc i₁.inv, Iso.inv_hom_id, G.map_id,
      Category.id_comp, hw₀, comp_zero]
  suffices QuasiIso ((pullComplexes k R S).map (augmentationAt c h) ≫
      (HomologicalComplex.singleMapHomologicalComplex G (up ℤ) n).hom.app _) from
    quasiIso_of_comp_right _ ((HomologicalComplex.singleMapHomologicalComplex G (up ℤ) n).hom.app _)
  refine quasiIso_of_shortExact (K := (pullComplexes k R S).obj (resolutionAt c h)) h
    (fun j h₀ h₁ => G.map_isZero (this j h₀ h₁)) _
    ((congrArg (CategoryStruct.comp _) (map_augmentationAt_f c h hne)).trans hw) ?_
  refine ShortComplex.shortExact_of_iso ?_ hS
  refine ShortComplex.isoMk (G.mapIso i₀).symm (G.mapIso i₁).symm (Iso.refl _) ?_ ?_
  · exact (congrArg (CategoryStruct.comp _) hd).trans ((G.mapIso i₀).inv_hom_id_assoc _)
  · exact ((congrArg (CategoryStruct.comp _) (map_augmentationAt_f c h hne)).trans
      ((G.mapIso i₁).inv_hom_id_assoc _)).trans (Category.comp_id _).symm

end LanglandsSpectral.CurveClasses

end
