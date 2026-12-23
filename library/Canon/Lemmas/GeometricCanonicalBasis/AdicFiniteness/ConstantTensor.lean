import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.FlatTensor
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.FunctionRing
import Canon.Lemmas.GeometricCanonicalBasis.ExtensionOfScalars
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Extension of scalars from a ring of integers to `ℚ̄_ℓ`

Let `O` be the ring of integers of a finite extension of `ℚ_ℓ` and let `U` be a quasi-compact
object of the pro-étale site of a scheme. Every function on `U` with values in `ℚ̄_ℓ` is a
combination, with constant coefficients, of functions with values in `O`. So the extension of
scalars of a module over the functions with values in `O` is its tensor product with `ℚ̄_ℓ`
over `O`.

## Main definitions

* `constantModule`: the sections of a presheaf of modules, as modules over the constants.
* `extendScalars`: extension of scalars for presheaves of modules.
* `constantTensor`: the map from the tensor products of the sections with `ℚ̄_ℓ`.

## Main results

* `bijective_constantTensorApp`: the sections of the extension of scalars.
* `injective_extendScalars_map`: extension of scalars is exact.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry TensorProduct

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] (O : Subring (PadicAlgCl ℓ)) {X : Scheme.{u}}

attribute [local instance] isRightAdjoint_pushforward

section Presheaf

variable (X) in
/-- The inclusion of the functions with values in a subring, as a map to the direct image along the
identity. -/
def subringMap : subringPresheaf O X ⋙ forget₂ CommRingCat RingCat ⟶
    (𝟭 X.ProEt).op ⋙ coefficientPresheaf ℓ X ⋙ forget₂ CommRingCat RingCat :=
  (subringSheafι O X).hom

variable (X) in
/-- Extension of scalars for presheaves of modules. -/
abbrev extendScalars :
    PresheafOfModules.{u + 1} (subringPresheaf O X ⋙ forget₂ CommRingCat RingCat) ⥤
      PresheafOfModules.{u + 1} (coefficientPresheaf ℓ X ⋙ forget₂ CommRingCat RingCat) :=
  PresheafOfModules.pullback.{u + 1} (subringMap O X)

variable (M : PresheafOfModules.{u + 1} (subringPresheaf O X ⋙ forget₂ CommRingCat RingCat))

/-- The sections of a presheaf of modules, as modules over the constants. -/
def constantModule : X.ProEtᵒᵖ ⥤ ModuleCat.{u + 1} O where
  obj U := (ModuleCat.restrictScalars (constantSubring O U)).obj (M.obj U)
  map {U V} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (constantSubring O U)).obj (M.obj U))
    (Y := (ModuleCat.restrictScalars (constantSubring O V)).obj (M.obj V))
    { toFun := M.map f
      map_add' := map_add _
      map_smul' c m := M.map_smul f (constantSubring O U c) m }
  map_id U := by
    ext m
    exact ConcreteCategory.congr_hom (M.map_id U) m
  map_comp f g := by
    ext m
    exact ConcreteCategory.congr_hom (M.map_comp f g) m

variable {M}

/-- The section of the extension of scalars given by a constant and a section. -/
def constantTmul {U : X.ProEtᵒᵖ} (b : PadicAlgCl ℓ) (m : M.obj U) :
    ((extendScalars O X).obj M).obj U :=
  (show (coefficientPresheaf ℓ X).obj U from constantSection ℓ U b) •
    (show ((extendScalars O X).obj M).obj U from
      pullbackSection (subringMap O X) (U := U.unop) (M := M) m)

/-- A scalar of the subring moves from the section to the constant. -/
theorem constantTmul_smul {U : X.ProEtᵒᵖ} (r : O) (b : PadicAlgCl ℓ) (m : M.obj U) :
    constantTmul O b ((show (subringPresheaf O X).obj U from constantSubring O U r) • m) =
      constantTmul O (r * b) m := by
  let N := (extendScalars O X).obj M
  let s : N.obj U := pullbackSection (subringMap O X) (U := U.unop) (M := M) m
  have h := (((PresheafOfModules.pullbackPushforwardAdjunction (subringMap O X)).unit.app M).app
    U).hom.map_smul (show (subringPresheaf O X).obj U from constantSubring O U r) m
  refine (congrArg (fun t ↦ (show (coefficientPresheaf ℓ X).obj U from constantSection ℓ U b) •
    (show N.obj U from t)) h).trans ((smul_smul _ _ s).trans
      (congrArg (fun c : (coefficientPresheaf ℓ X).obj U ↦ c • s) ?_))
  exact (map_mul (constantSection ℓ U) b r.1).symm.trans (congrArg _ (mul_comm b r.1))

variable (M) in
/-- The map from the tensor product of the sections with `ℚ̄_ℓ` to the sections of the extension of
scalars. -/
def constantTensorApp (U : X.ProEtᵒᵖ) :
    PadicAlgCl ℓ ⊗[O] (constantModule O M).obj U →+ ((extendScalars O X).obj M).obj U :=
  TensorProduct.liftAddHom
    { toFun b :=
        { toFun m := constantTmul O b (show M.obj U from m)
          map_zero' := (congrArg _ (map_zero _)).trans (smul_zero _)
          map_add' m n := (congrArg _ (map_add _ _ _)).trans (smul_add _ _ _) }
      map_zero' := by
        ext m
        exact (congrArg (· • _) (map_zero (constantSection ℓ U))).trans (zero_smul _ _)
      map_add' a b := by
        ext m
        exact (congrArg (· • _) (map_add (constantSection ℓ U) a b)).trans (add_smul _ _ _) }
    fun r b m ↦ (constantTmul_smul O r b (show M.obj U from m)).symm

variable (M) in
/-- The maps `constantTensorApp` are natural in the object of the site. -/
def constantTensor : constantModule O M ⋙ tensorGroup (PadicAlgCl ℓ) ⟶
    ((extendScalars O X).obj M).presheaf where
  app U := AddCommGrpCat.ofHom (constantTensorApp O M U)
  naturality U V f := by
    ext x
    change constantTensorApp O M V (((constantModule O M).map f).hom.lTensor _ x) =
      ((extendScalars O X).obj M).map f (constantTensorApp O M U x)
    induction x using TensorProduct.induction_on with
    | zero =>
      rw [map_zero, map_zero, map_zero, map_zero]
      rfl
    | add x y hx hy =>
      rw [map_add, map_add, map_add, map_add, hx, hy]
      rfl
    | tmul b m =>
      refine Eq.trans ?_ (((extendScalars O X).obj M).map_smul f _ _).symm
      exact congrArg (fun s ↦ (show (coefficientPresheaf ℓ X).obj V from constantSection ℓ V b) •
        (show ((extendScalars O X).obj M).obj V from s)) (PresheafOfModules.naturality_apply
          ((PresheafOfModules.pullbackPushforwardAdjunction (subringMap O X)).unit.app M) f m)

variable {O} in
/-- The maps `constantTensorApp` are natural in the presheaf of modules. -/
theorem constantTensorApp_naturality {N : PresheafOfModules.{u + 1}
    (subringPresheaf O X ⋙ forget₂ CommRingCat RingCat)} (f : M ⟶ N) (U : X.ProEtᵒᵖ)
    {g : (constantModule O M).obj U →ₗ[O] (constantModule O N).obj U}
    (hg : ∀ m : M.obj U, g m = f.app U m) (x : PadicAlgCl ℓ ⊗[O] (constantModule O M).obj U) :
    constantTensorApp O N U (g.lTensor _ x) =
      ((extendScalars O X).map f).app U (constantTensorApp O M U x) := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul b m =>
    refine Eq.trans ?_ ((((extendScalars O X).map f).app U).hom.map_smul _ _).symm
    have h := (PresheafOfModules.pullbackPushforwardAdjunction (subringMap O X)).unit.naturality f
    have h' := ConcreteCategory.congr_hom (congrArg (fun g ↦ g.app U) h) (show M.obj U from m)
    refine congrArg (fun s ↦ (show (coefficientPresheaf ℓ X).obj U from constantSection ℓ U b) •
      (show ((extendScalars O X).obj N).obj U from s)) (Eq.trans ?_ h')
    exact congrArg _ (hg m)

end Presheaf

section Integers

/-- The functions with values in `ℚ̄_ℓ`, as an algebra over the constants. -/
local instance (U : X.ProEtᵒᵖ) : Algebra (PadicAlgCl ℓ) ((coefficientPresheaf ℓ X).obj U) :=
  (constantSection ℓ U).toAlgebra

/-- The functions with values in a subring, as an algebra over the constants. -/
local instance (U : X.ProEtᵒᵖ) : Algebra O (subringSections O X U) :=
  (constantSubring O U).toAlgebra

local instance (U : X.ProEtᵒᵖ) :
    IsScalarTower O (subringSections O X U) ((coefficientPresheaf ℓ X).obj U) :=
  .of_algebraMap_eq fun _ ↦ rfl

variable (E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)) [FiniteDimensional ℚ_[ℓ] E]

/-- On a quasi-compact scheme the ring of functions with values in `ℚ̄_ℓ` is the tensor product of
`ℚ̄_ℓ` and the ring of functions with values in the ring of integers. -/
theorem isPushout_subringSections (U : X.ProEtᵒᵖ) [CompactSpace U.unop.left] :
    Algebra.IsPushout (integerRing ℓ E) (PadicAlgCl ℓ) (subringSections (integerRing ℓ E) X U)
      ((coefficientPresheaf ℓ X).obj U) := by
  let ev (y : U.unop.left) : (coefficientPresheaf ℓ X).obj U →+* PadicAlgCl ℓ :=
    { toFun s := s.down.1 y
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun s ↦ ?_⟩
  · obtain ⟨n, b, t, hb, rfl⟩ := exists_linearIndependent_sum_tmul x
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    suffices t i = 0 by rw [this, tmul_zero]
    refine Subtype.ext (ULift.ext _ _ (Subtype.ext (ContinuousMap.ext fun y ↦ ?_)))
    have h := congrArg (ev y) hx
    rw [map_sum, map_sum, map_zero] at h
    exact congrArg Subtype.val (Fintype.linearIndependent_iff.1 hb
      (fun i ↦ ⟨(t i).1.down.1 y, (t i).2 y⟩)
        ((Finset.sum_congr rfl fun i _ ↦ mul_comm _ _).trans h) i)
  · obtain ⟨n, a, g, hg, h⟩ := exists_eq_sum_of_mem_adicFunctions E s.down.2
    refine ⟨∑ i, a i ⊗ₜ ⟨⟨g i, fun _ ↦ ⟨E, inferInstance, .of_forall fun t ↦ (hg i t).1⟩⟩, hg i⟩,
      ULift.ext _ _ (Subtype.ext (ContinuousMap.ext fun y ↦ ?_))⟩
    refine Eq.trans ?_ (h y).symm
    rw [map_sum]
    exact map_sum (ev y) _ _

variable {E}

/-- The sections of the extension of scalars over a quasi-compact scheme. -/
theorem bijective_constantTensorApp (M : PresheafOfModules.{u + 1}
    (subringPresheaf (integerRing ℓ E) X ⋙ forget₂ CommRingCat RingCat)) (U : X.ProEtᵒᵖ)
    [CompactSpace U.unop.left] :
    Function.Bijective (constantTensorApp (integerRing ℓ E) M U) := by
  have := isPushout_subringSections E U
  let : Module (subringSections (integerRing ℓ E) X U) (M.obj U) := (M.obj U).isModule
  let : Module (integerRing ℓ E) (M.obj U) :=
    Module.compHom _ (constantSubring (integerRing ℓ E) U)
  have : IsScalarTower (integerRing ℓ E) (subringSections (integerRing ℓ E) X U) (M.obj U) :=
    ⟨fun r a m ↦ mul_smul (constantSubring (integerRing ℓ E) U r) a m⟩
  let e := Algebra.IsPushout.cancelBaseChange (integerRing ℓ E) (PadicAlgCl ℓ)
    (subringSections (integerRing ℓ E) X U) ((coefficientPresheaf ℓ X).obj U) (M.obj U)
  have := isIso_tensorToPushforward (subringMap (integerRing ℓ E) X) M
  let T := ((tensorToPushforward (subringMap (integerRing ℓ E) X)).app M).app U
  have hT : Function.Bijective T := (ConcreteCategory.isIso_iff_bijective _).1
    (inferInstanceAs (IsIso ((PresheafOfModules.evaluation _ U).map
      ((tensorToPushforward (subringMap (integerRing ℓ E) X)).app M))))
  have h (x : PadicAlgCl ℓ ⊗[integerRing ℓ E] (constantModule (integerRing ℓ E) M).obj U) :
      constantTensorApp (integerRing ℓ E) M U x = T (e.symm x) := by
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans ((congrArg T (map_zero e.symm)).trans (map_zero T.hom)).symm
    | add x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans
        ((congrArg T (map_add e.symm x y)).trans (map_add T.hom _ _)).symm)
    | tmul b m =>
      exact (congrArg T (Algebra.IsPushout.cancelBaseChange_symm_tmul (integerRing ℓ E)
        (PadicAlgCl ℓ) (subringSections (integerRing ℓ E) X U) ((coefficientPresheaf ℓ X).obj U)
          (M.obj U) b m)).symm
  exact Eq.mpr (congrArg Function.Bijective (funext h)) (hT.comp e.symm.bijective)

/-- Extension of scalars is exact on the sections over quasi-compact schemes. -/
theorem injective_extendScalars_map {M N : PresheafOfModules.{u + 1}
    (subringPresheaf (integerRing ℓ E) X ⋙ forget₂ CommRingCat RingCat)} (f : M ⟶ N)
    {U : X.ProEtᵒᵖ} [CompactSpace U.unop.left] (hf : Function.Injective (f.app U)) :
    Function.Injective (((extendScalars (integerRing ℓ E) X).map f).app U) := by
  let g := ((ModuleCat.restrictScalars (constantSubring (integerRing ℓ E) U)).map (f.app U)).hom
  refine .of_comp_right ?_ (bijective_constantTensorApp M U).2
  have h := funext (constantTensorApp_naturality f U (g := g) fun _ ↦ rfl)
  exact (congrArg Function.Injective h).mp ((bijective_constantTensorApp N U).1.comp
    (Module.Flat.lTensor_preserves_injective_linearMap g hf))

end Integers

end ComparisonTheorems.GeometricCanonicalBasis
