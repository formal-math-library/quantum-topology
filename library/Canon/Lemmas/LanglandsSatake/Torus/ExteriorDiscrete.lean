import Canon.ClassicalLanglands.DiscreteDModule
import Canon.ClassicalLanglands.DModule.ExternalProduct
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# External products of D-modules on disjoint unions of rational points

Let `Z`, `Y`, `Y'` be sets and let `p`, `q` be maps from the disjoint union of the rational points
indexed by `Z` to those indexed by `Y` and by `Y'`, given on indices by `f` and `g`.  For families
of vector spaces `F` on `Y` and `G` on `Y'` the family `z ↦ F (f z) ⊗ G (g z)` is the external
product of their D-modules along `p` and `q`: the pairing which multiplies values point by point
is universal.  For `Z = Y × Y'` and the projections this is `M ⊠ N`.

## Main results

* `LanglandsSatake.pointwisePairing`: the pairing by pointwise tensor products of values.
* `LanglandsSatake.isExternalProduct_pointwisePairing`: it is universal.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry ClassicalLanglands MonoidalCategory
open scoped TensorProduct

namespace LanglandsSatake

variable {k : Type u} [Field k] {Y Y' Z : Type u}

attribute [local instance] sectionsAlgebra

/-- The value of a function at a point of the disjoint union. -/
def pointValue {U : (discretePoints k Y).left.Opens} {y : Y} (h : component k y ≤ U) :
    Γ((discretePoints k Y).left, U) →+* k :=
  (RingEquiv.ofBijective _ (algebraMap_component_bijective k y)).symm.toRingHom.comp
    (restrictSections _ h).toRingHom

/-- The value at a point is the restriction to it, a constant. -/
theorem algebraMap_pointValue {U : (discretePoints k Y).left.Opens} {y : Y}
    (h : component k y ≤ U) (a : Γ((discretePoints k Y).left, U)) :
    algebraMap k _ (pointValue h a) = restrictSections _ h a :=
  (RingEquiv.ofBijective _ (algebraMap_component_bijective k y)).apply_symm_apply _

/-- The value at a point of a constant. -/
theorem pointValue_algebraMap {U : (discretePoints k Y).left.Opens} {y : Y}
    (h : component k y ≤ U) (c : k) : pointValue h (algebraMap k _ c) = c :=
  (algebraMap_component_bijective k y).1
    ((algebraMap_pointValue h _).trans (AlgHom.commutes _ c))

/-- Multiplication by a function acts at a point by its value. -/
theorem operatorValue_mulOn {U : (discretePoints k Y).left.Opens} {y : Y}
    (h : component k y ≤ U) (a : Γ((discretePoints k Y).left, U)) :
    operatorValue k y (restrictOperators _ h (mulOn _ U a)) = pointValue h a := by
  refine (algebraMap_component_bijective k y).1 (((Equiv.ofBijective _
    (algebraMap_component_bijective k y)).apply_symm_apply _).trans ?_)
  rw [algebraMap_pointValue]
  exact mul_one _

/-- A vector field kills constants. -/
theorem vectorField_algebraMap {U : (discretePoints k Y).left.Opens}
    {v : differentialOperatorsOn (discretePoints k Y) U} (hv : IsVectorField v)
    (V : {V : (discretePoints k Y).left.Opens // V ≤ U}) (c : k) :
    v.1 V (algebraMap k _ c) = 0 := by
  have h := hv V 1 1
  rw [mul_one, one_mul] at h
  rw [Algebra.algebraMap_eq_smul_one, map_smul, left_eq_add.1 h, smul_zero]

/-- A vector field acts by zero at every point. -/
theorem operatorValue_vectorField {U : (discretePoints k Y).left.Opens} {y : Y}
    (h : component k y ≤ U) {v : differentialOperatorsOn (discretePoints k Y) U}
    (hv : IsVectorField v) : operatorValue k y (restrictOperators _ h v) = 0 := by
  refine (algebraMap_component_bijective k y).1 (((Equiv.ofBijective _
    (algebraMap_component_bijective k y)).apply_symm_apply _).trans ?_)
  rw [map_zero, ← map_one (algebraMap k _)]
  exact vectorField_algebraMap hv ⟨component k y, h⟩ 1

/-- The derivative of a function vanishes at every point. -/
theorem pointValue_vectorField {U : (discretePoints k Y).left.Opens} {y : Y}
    (h : component k y ≤ U) {v : differentialOperatorsOn (discretePoints k Y) U}
    (hv : IsVectorField v) (a : Γ((discretePoints k Y).left, U)) :
    pointValue h (v.1 ⟨U, le_rfl⟩ a) = 0 := by
  refine (algebraMap_component_bijective k y).1 ((algebraMap_pointValue h _).trans ?_)
  rw [v.2.1 ⟨U, le_rfl⟩ ⟨component k y, h⟩ h, ← algebraMap_pointValue h a, map_zero]
  exact vectorField_algebraMap hv ⟨component k y, h⟩ _

/-- On one point a function acts by its value. -/
theorem functionSMul_component
    (M : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y))) {y : Y}
    (a : Γ((discretePoints k Y).left, component k y)) (m : DSections M (component k y)) :
    functionSMul M a m =
      (show DSections M (component k y) from
        pointValue le_rfl a • (show (fibre k y).obj M from m)) := by
  refine (smul_eq_operatorValue_smul k M (mulOn _ _ a) m).trans ?_
  rw [← operatorValue_mulOn le_rfl a]
  rfl

/-- Restriction commutes with multiplication by functions. -/
theorem restrictDSection_functionSMul_discrete
    (M : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y)))
    {U U' : (discretePoints k Y).left.Opens} (h : U' ≤ U)
    (a : Γ((discretePoints k Y).left, U)) (m : DSections M U) :
    restrictDSection M h (functionSMul M a m) =
      functionSMul M (restrictSections _ h a) (restrictDSection M h m) := by
  refine (M.val.map_smul (homOfLE h).op (mulOn _ U a) m).trans ?_
  exact congrArg (fun P => operatorSMul M P (restrictDSection M h m)) (Subtype.ext (funext fun V =>
    congrArg (Algebra.lsmul k k _) (restrictSections_restrictSections _ h V.2 a).symm))

variable (F : Y → ModuleCat.{u} k) (G : Y' → ModuleCat.{u} k)

/-- Functions act on the sections of a family by their values. -/
theorem functionSMul_ofFamily_apply {U : (discretePoints k Y).left.Opens}
    (a : Γ((discretePoints k Y).left, U)) (s : DSections (ofFamily k F) U) (y : PointsIn k U) :
    functionSMul (ofFamily k F) a s y = pointValue y.2 a • s y :=
  congrArg (fun c : k => c • s y) (operatorValue_mulOn y.2 a)

/-- Vector fields act by zero on the sections of a family. -/
theorem operatorSMul_vectorField {U : (discretePoints k Y).left.Opens}
    {v : differentialOperatorsOn (discretePoints k Y) U} (hv : IsVectorField v)
    (s : DSections (ofFamily k F) U) : operatorSMul (ofFamily k F) v s = 0 :=
  funext fun y => (congrArg (fun c : k => c • s y) (operatorValue_vectorField y.2 hv)).trans
    (zero_smul k _)

/-- Derivatives of functions act by zero on the sections of a family. -/
theorem functionSMul_vectorField {U : (discretePoints k Y).left.Opens}
    {v : differentialOperatorsOn (discretePoints k Y) U} (hv : IsVectorField v)
    (a : Γ((discretePoints k Y).left, U)) (s : DSections (ofFamily k F) U) :
    functionSMul (ofFamily k F) (v.1 ⟨U, le_rfl⟩ a) s = 0 :=
  funext fun y => (functionSMul_ofFamily_apply F _ s y).trans
    ((congrArg (fun c : k => c • s y) (pointValue_vectorField y.2 hv a)).trans (zero_smul k _))

/-- The section on one point with a given value. -/
def discretePointSection (y : Y) (v : F y) : DSections (ofFamily k F) (component k y) :=
  (fibreOfFamily k F y).inv.hom v

/-- A section on one point is that of its value. -/
theorem discretePointSection_apply_self (y : Y) (s : DSections (ofFamily k F) (component k y)) :
    discretePointSection F y (s ⟨y, le_rfl⟩) = s :=
  LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (fibreOfFamily k F y).hom_inv_id) s

/-- The restriction of a section to a point is that of its value there. -/
theorem restrictDSection_component {U : (discretePoints k Y).left.Opens} {y : Y}
    (h : component k y ≤ U) (s : DSections (ofFamily k F) U) :
    restrictDSection (ofFamily k F) h s = discretePointSection F y (s ⟨y, h⟩) :=
  (discretePointSection_apply_self F y _).symm

/-- Scalars pass through sections on a point as constant functions. -/
theorem discretePointSection_smul (y : Y) (c : k) (v : F y) :
    discretePointSection F y (c • v) = functionSMul (ofFamily k F) (algebraMap k _ c) (discretePointSection F y v) := by
  rw [functionSMul_component, pointValue_algebraMap]
  exact map_smul (fibreOfFamily k F y).inv.hom c v

variable {F G} {f : Z → Y} {g : Z → Y'} {p : discretePoints k Z ⟶ discretePoints k Y}
  {q : discretePoints k Z ⟶ discretePoints k Y'}

/-- A point lies over an open set exactly when its image lies in it. -/
theorem component_le_preimage_iff (hp : ∀ z, pointInclusion k z ≫ p.left = pointInclusion k (f z))
    {U : (discretePoints k Y).left.Opens} {z : Z} :
    component k z ≤ p.left ⁻¹ᵁ U ↔ component k (f z) ≤ U := by
  have he : p.left (pointInclusion k z default) = pointInclusion k (f z) default := by
    rw [← Scheme.Hom.comp_apply, hp]
  have hz : pointInclusion k z default ∈ component k z := (mem_component k).2 ⟨_, rfl⟩
  have hy : pointInclusion k (f z) default ∈ component k (f z) := (mem_component k).2 ⟨_, rfl⟩
  constructor
  · intro h
    exact component_le_of_mem k hy (he ▸ h hz : pointInclusion k (f z) default ∈ U)
  · intro h
    exact component_le_of_mem k hz (show p.left (pointInclusion k z default) ∈ U from he ▸ h hy)

/-- The value at a point of the inverse image of a function is the value at the image point. -/
theorem pointValue_app (hp : ∀ z, pointInclusion k z ≫ p.left = pointInclusion k (f z))
    {U : (discretePoints k Y).left.Opens} {W : (discretePoints k Z).left.Opens}
    (hW : W ≤ p.left ⁻¹ᵁ U) {z : Z} (h : component k z ≤ W)
    (hy : component k (f z) ≤ U) (a : Γ((discretePoints k Y).left, U)) :
    pointValue h (restrictSections _ hW ((p.left.app U).hom a)) = pointValue hy a := by
  refine (algebraMap_component_bijective k z).1 ((algebraMap_pointValue h _).trans ?_)
  rw [restrictSections_restrictSections]
  have hz : component k z ≤ p.left ⁻¹ᵁ component k (f z) :=
    (component_le_preimage_iff hp).2 le_rfl
  have h1 : restrictSections _ (h.trans hW) ((p.left.app U).hom a) =
      (p.left.appLE (component k (f z)) (component k z) hz).hom (restrictSections _ hy a) :=
    congrArg (fun φ : Γ((discretePoints k Y).left, U) ⟶ Γ((discretePoints k Z).left, component k z) =>
      φ.hom a) (p.left.map_appLE hz (homOfLE hy).op).symm
  rw [h1, ← algebraMap_pointValue hy a]
  refine congrArg (fun φ : CommRingCat.of k ⟶ Γ((discretePoints k Z).left, component k z) =>
    φ.hom (pointValue hy a)) (show ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (discretePoints k Y).hom.appLE ⊤ (component k (f z))
        (le_top.trans_eq (discretePoints k Y).hom.preimage_top.symm)) ≫
      p.left.appLE _ _ hz = (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (discretePoints k Z).hom.appLE ⊤ (component k z)
        (le_top.trans_eq (discretePoints k Z).hom.preimage_top.symm) from ?_)
  rw [Category.assoc, Scheme.Hom.appLE_comp_appLE]
  congr 1
  exact congrArg (fun ψ : (discretePoints k Z).left ⟶ Spec (CommRingCat.of k) =>
    ψ.appLE ⊤ (component k z) (le_top.trans_eq ψ.preimage_top.symm)) (Over.w p)

variable (F G) (hp : ∀ z, pointInclusion k z ≫ p.left = pointInclusion k (f z))
  (hq : ∀ z, pointInclusion k z ≫ q.left = pointInclusion k (g z))

/-- **The pointwise pairing**: on a point `z` the product of sections `s` and `t` is
`s (f z) ⊗ t (g z)`. -/
def pointwisePairing :
    DModulePairing p q (ofFamily k F) (ofFamily k G)
      (ofFamily k fun z => F (f z) ⊗ G (g z)) where
  app U V := AddMonoidHom.mk'
    (fun s => AddMonoidHom.mk'
      (fun t z => s ⟨f z.1, (component_le_preimage_iff hp).1 (z.2.trans inf_le_left)⟩ ⊗ₜ[k]
        t ⟨g z.1, (component_le_preimage_iff hq).1 (z.2.trans inf_le_right)⟩)
      fun t t' => funext fun _ => TensorProduct.tmul_add _ _ _)
    fun s s' => AddMonoidHom.ext fun t => funext fun _ => TensorProduct.add_tmul _ _ _
  app_restrict _ _ _ _ := rfl
  app_smul_left U V a s t := funext fun z => by
    refine Eq.trans ?_ (functionSMul_ofFamily_apply (fun z => F (f z) ⊗ G (g z)) _ _ z).symm
    refine (congrArg (fun x : F (f z.1) => x ⊗ₜ[k] t ⟨g z.1, _⟩)
      (functionSMul_ofFamily_apply F a s ⟨f z.1, _⟩)).trans ?_
    rw [pointValue_app hp inf_le_left z.2
      ((component_le_preimage_iff hp).1 (z.2.trans inf_le_left))]
    exact (TensorProduct.smul_tmul' _ _ _).symm
  app_smul_right U V b s t := funext fun z => by
    refine Eq.trans ?_ (functionSMul_ofFamily_apply (fun z => F (f z) ⊗ G (g z)) _ _ z).symm
    refine (congrArg (fun x : G (g z.1) => s ⟨f z.1, _⟩ ⊗ₜ[k] x)
      (functionSMul_ofFamily_apply G b t ⟨g z.1, _⟩)).trans ?_
    rw [pointValue_app hq inf_le_right z.2
      ((component_le_preimage_iff hq).1 (z.2.trans inf_le_right))]
    exact TensorProduct.tmul_smul _ _ _
  app_derivative U V s t r r' a s' b t' _ _ := fun W h v hv =>
    (operatorSMul_vectorField (fun z => F (f z) ⊗ G (g z)) hv _).trans
      (Finset.sum_eq_zero fun i _ =>
        functionSMul_vectorField (fun z => F (f z) ⊗ G (g z)) hv _ _).symm

/-- The value of the pointwise pairing at a point. -/
theorem pointwisePairing_app_apply (U : (discretePoints k Y).left.Opens)
    (V : (discretePoints k Y').left.Opens) (s : DSections (ofFamily k F) U)
    (t : DSections (ofFamily k G) V) (z : PointsIn k (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V)) :
    (pointwisePairing F G hp hq).app U V s t z =
      s ⟨f z.1, (component_le_preimage_iff hp).1 (z.2.trans inf_le_left)⟩ ⊗ₜ[k]
        t ⟨g z.1, (component_le_preimage_iff hq).1 (z.2.trans inf_le_right)⟩ :=
  rfl

section Universal

variable {F G hp hq}
variable {E : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Z))}
  (ψ : DModulePairing p q (ofFamily k F) (ofFamily k G) E)

/-- The point `z` lies over the points `f z` and `g z`. -/
theorem component_le_inf (hp : ∀ z, pointInclusion k z ≫ p.left = pointInclusion k (f z))
    (hq : ∀ z, pointInclusion k z ≫ q.left = pointInclusion k (g z)) (z : Z) :
    component k z ≤ p.left ⁻¹ᵁ component k (f z) ⊓ q.left ⁻¹ᵁ component k (g z) :=
  le_inf ((component_le_preimage_iff hp).2 le_rfl) ((component_le_preimage_iff hq).2 le_rfl)

/-- The bilinear map on values at a point given by a pairing. -/
def pairingValue (hp : ∀ z, pointInclusion k z ≫ p.left = pointInclusion k (f z))
    (hq : ∀ z, pointInclusion k z ≫ q.left = pointInclusion k (g z)) (z : Z) :
    F (f z) →ₗ[k] G (g z) →ₗ[k] (fibre k z).obj E :=
  LinearMap.mk₂ k
    (fun v w => restrictDSection E (component_le_inf hp hq z)
      (ψ.app _ _ (discretePointSection F _ v) (discretePointSection G _ w)))
    (fun v v' w => (congrArg (restrictDSection E _)
      ((congrArg (fun x => ψ.app _ _ x _) (map_add (fibreOfFamily k F (f z)).inv.hom v v')).trans
        (DFunLike.congr_fun (map_add (ψ.app _ _) _ _) _))).trans (map_add _ _ _))
    (fun c v w => by
      rw [discretePointSection_smul, ψ.app_smul_left, restrictDSection_functionSMul_discrete,
        functionSMul_component, restrictSections_restrictSections,
        pointValue_app hp _ le_rfl le_rfl, pointValue_algebraMap])
    (fun v w w' => (congrArg (restrictDSection E _)
      ((congrArg (fun x => ψ.app _ _ _ x) (map_add (fibreOfFamily k G (g z)).inv.hom w w')).trans
        (map_add (ψ.app _ _ _) _ _))).trans (map_add _ _ _))
    (fun c v w => by
      rw [discretePointSection_smul, ψ.app_smul_right, restrictDSection_functionSMul_discrete,
        functionSMul_component, restrictSections_restrictSections,
        pointValue_app hq _ le_rfl le_rfl, pointValue_algebraMap])

/-- The value of a pairing on two sections at a point. -/
theorem pairingValue_apply (U : (discretePoints k Y).left.Opens)
    (V : (discretePoints k Y').left.Opens) (s : DSections (ofFamily k F) U)
    (t : DSections (ofFamily k G) V) (z : PointsIn k (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V))
    (hp : ∀ z, pointInclusion k z ≫ p.left = pointInclusion k (f z))
    (hq : ∀ z, pointInclusion k z ≫ q.left = pointInclusion k (g z)) :
    pairingValue ψ hp hq z.1 (s ⟨f z.1, (component_le_preimage_iff hp).1 (z.2.trans inf_le_left)⟩)
        (t ⟨g z.1, (component_le_preimage_iff hq).1 (z.2.trans inf_le_right)⟩) =
      restrictDSection E z.2 (ψ.app U V s t) := by
  change restrictDSection E _ (ψ.app _ _ (discretePointSection F _ _) (discretePointSection G _ _)) = _
  rw [← restrictDSection_component, ← restrictDSection_component, ψ.app_restrict]
  change (E.val.presheaf.map _ ≫ E.val.presheaf.map _).hom _ = _
  rw [← Functor.map_comp]
  rfl

/-- The linear map out of the tensor product given by a pairing at a point. -/
def factorMap (hp : ∀ z, pointInclusion k z ≫ p.left = pointInclusion k (f z))
    (hq : ∀ z, pointInclusion k z ≫ q.left = pointInclusion k (g z)) :
    (fun z => F (f z) ⊗ G (g z)) ⟶ (fibres k Z).obj E :=
  fun z => ModuleCat.MonoidalCategory.tensorLift (M₁ := F (f z)) (M₂ := G (g z)) (M₃ := (fibre k z).obj E)
    (fun v w => pairingValue ψ hp hq z v w)
    (fun v v' w => LinearMap.congr_fun (map_add (pairingValue ψ hp hq z) v v') w)
    (fun c v w => LinearMap.congr_fun (map_smul (pairingValue ψ hp hq z) c v) w)
    (fun v w w' => map_add (pairingValue ψ hp hq z v) w w')
    (fun c v w => map_smul (pairingValue ψ hp hq z v) c w)

end Universal

/-- **The pointwise pairing is the external product**: every pairing factors through it by
exactly one map of D-modules. -/
theorem isExternalProduct_pointwisePairing :
    (pointwisePairing F G hp hq).IsExternalProduct := by
  intro E ψ
  have hi : IsIso (toFamily k E) := isIso_toFamily k E
  let φ := factorMap ψ hp hq
  let a := (ofFamilyFunctor k Z).map φ ≫ @inv _ _ _ _ (toFamily k E) hi
  have ha : a ≫ toFamily k E = (ofFamilyFunctor k Z).map φ :=
    (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (IsIso.inv_hom_id (toFamily k E))).trans (Category.comp_id _))
  refine ⟨a, fun U V s t => ?_, fun b hb => ?_⟩
  · refine (toFamily_app_bijective k E _).1 (funext fun z => ?_)
    refine (congrFun (congrArg (fun χ : _ ⟶ ofFamily k ((fibres k Z).obj E) =>
      (χ.val.app (op (p.left ⁻¹ᵁ U ⊓ q.left ⁻¹ᵁ V))).hom
        ((pointwisePairing F G hp hq).app U V s t)) ha) z).trans ?_
    exact pairingValue_apply ψ U V s t z hp hq
  · refine (cancel_mono (toFamily k E)).1 (Eq.trans ?_ ha.symm)
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun W =>
      ModuleCat.hom_ext (LinearMap.ext fun x => funext fun z => ?_))
    refine (PresheafOfModules.naturality_apply b.val (homOfLE z.2).op x).symm.trans ?_
    change (b.val.app (op (component k z.1))).hom
      (restrictDSection (ofFamily k fun z => F (f z) ⊗ G (g z)) z.2 x) = (φ z.1).hom (x z)
    rw [restrictDSection_component]
    have key : (fibreOfFamily k (fun z => F (f z) ⊗ G (g z)) z.1).inv ≫ (fibre k z.1).map b =
        φ z.1 :=
      ModuleCat.MonoidalCategory.tensor_ext fun v w => by
        have hs : discretePointSection (fun z => F (f z) ⊗ G (g z)) z.1 (v ⊗ₜ[k] w) =
            restrictDSection _ (component_le_inf hp hq z.1)
              ((pointwisePairing F G hp hq).app _ _ (discretePointSection F _ v) (discretePointSection G _ w)) := by
          rw [restrictDSection_component]
          rfl
        change (b.val.app (op (component k z.1))).hom
          (discretePointSection (fun z => F (f z) ⊗ G (g z)) z.1 (v ⊗ₜ[k] w)) = _
        rw [hs]
        exact (PresheafOfModules.naturality_apply b.val (homOfLE (component_le_inf hp hq z.1)).op
          _).trans (congrArg _ (hb _ _ _ _))
    exact congrArg (fun m => m.hom (x z)) key

end LanglandsSatake

end
