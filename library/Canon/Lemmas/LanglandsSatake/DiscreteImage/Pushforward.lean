import Canon.ClassicalLanglands.DModule.DirectImage
import Canon.Lemmas.LanglandsSatake.DiscreteImage.Cyclic
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.CategoryTheory.Pi.Basic

/-!
# The underived direct image along a map of discrete sets of rational points

For a map `f : ∐_A Spec k ⟶ ∐_B Spec k` the module `f_*(D_{B←A} ⊗ M)` is the pushforward of `M`;
its fibre at `b` is the product of the fibres of `M` at the points over `b`, and it is exact.

## Main results

* `LanglandsSatake.DiscreteImage.tensorPushforwardIso`
* `LanglandsSatake.DiscreteImage.pushforwardFibreIso`
* `LanglandsSatake.DiscreteImage.epi_map_discretePushforward`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake.DiscreteImage

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] {A B : Type u} (f : discretePoints k A ⟶ discretePoints k B)

/-- The operators of the target as operators of the source on the preimages. -/
def discretePullOperators : differentialOperatorSheaf (discretePoints k B) ⟶
    ((Opens.map f.left.base).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology (discretePoints k B).left)
      (Opens.grothendieckTopology (discretePoints k A).left)).obj
      (differentialOperatorSheaf (discretePoints k A)) :=
  operatorsToPushforward f ≫ ((Opens.map f.left.base).sheafPushforwardContinuous RingCat.{u}
    (Opens.grothendieckTopology (discretePoints k B).left)
    (Opens.grothendieckTopology (discretePoints k A).left)).map (discreteGermsIso f).inv

/-- Pulling a constant operator back gives the constant. -/
theorem discretePullOperators_algebraMap (V : (discretePoints k B).left.Opens) (c : k) :
    (discretePullOperators f).hom.app (op V)
        (algebraMap k (differentialOperatorsOn (discretePoints k B) V) c) =
      algebraMap k (differentialOperatorsOn (discretePoints k A) (f.left ⁻¹ᵁ V)) c := by
  have h : discreteGerms f (f.left ⁻¹ᵁ V)
      (algebraMap k (differentialOperatorsOn (discretePoints k A) (f.left ⁻¹ᵁ V)) c) =
      toGerms (f := f.left.base) (P := (differentialOperatorSheaf (discretePoints k B)).obj)
        (V := V) (U := f.left ⁻¹ᵁ V) le_rfl
        (algebraMap k (differentialOperatorsOn (discretePoints k B) V) c) :=
    Subtype.ext (funext fun x => by
      change constantGerm _ (scalarsOn k _ (algebraMap k _ c) (pointOf x)) = _
      change constantGerm _ (operatorValue k _ (restrictOperators _ _ (algebraMap k _ c))) = _
      rw [AlgHom.commutes, operatorValue_algebraMap]
      exact (germHom_algebraMap (V := V) (f.left.base x.1) x.2 c).symm)
  change (discreteGermsIso f).inv.hom.app (op (f.left ⁻¹ᵁ V)) (toGerms le_rfl _) = _
  rw [← h]
  exact (RingEquiv.ofBijective (discreteGerms f (f.left ⁻¹ᵁ V))
    (discreteGerms_bijective f (f.left ⁻¹ᵁ V))).symm_apply_apply _

/-- The pushforward of modules over the operators of the source. -/
def discretePushforward : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k A)) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k B)) :=
  SheafOfModules.pushforward.{u} (discretePullOperators f)

instance : (discretePushforward f).Additive where
  map_add := rfl

/-- The pushforward of the modules over `f⁻¹D_B` is the pushforward of `D_A`-modules. -/
def germPushforwardIso :
    toDiscreteGermModules f ⋙ pushforwardModules f ≅ discretePushforward f :=
  Iso.refl _

/-- The points over `b` are the points of its preimage. -/
def fibrePointsEquiv (b : B) :
    {a : A // pointMap f a = b} ≃ PointsIn k (f.left ⁻¹ᵁ component k b) where
  toFun a := ⟨a.1, (component_le_preimage f a.1).trans (le_of_eq (by rw [a.2]))⟩
  invFun a := ⟨a.1, (component_le_component_iff k).1 (component_pointMap_le f a.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The products of the members of a family over the fibres of a map of index sets. -/
def fibreProduct (g : A → B) : (A → ModuleCat.{u} k) ⥤ (B → ModuleCat.{u} k) where
  obj F b := ModuleCat.of k (∀ a : {a : A // g a = b}, F a.1)
  map φ _ := ModuleCat.ofHom (LinearMap.piMap fun a => (φ a.1).hom)

/-- The restriction of a section of the pushforward to one point over `b`. -/
def pushforwardFibreMap (M : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k A)))
    (b : B) (a : {a : A // pointMap f a = b}) :
    (fibre k b).obj ((discretePushforward f).obj M) →ₗ[k] (fibre k a.1).obj M where
  toFun m := M.val.map (homOfLE (fibrePointsEquiv f b a).2).op m
  map_add' m n := map_add (M.val.map (homOfLE (fibrePointsEquiv f b a).2).op).hom m n
  map_smul' c m := by
    refine (M.val.map_smul (homOfLE (fibrePointsEquiv f b a).2).op
      ((discretePullOperators f).hom.app (op (component k b))
        (algebraMap k (differentialOperatorsOn (discretePoints k B) (component k b)) c)) m).trans
      ?_
    refine congrArg (fun P : (differentialOperatorSheaf (discretePoints k A)).obj.obj
      (op (component k a.1)) => (show M.val.obj (op (component k a.1)) from
        P • (show M.val.obj (op (component k a.1)) from
          M.val.map (homOfLE (fibrePointsEquiv f b a).2).op m))) ?_
    rw [discretePullOperators_algebraMap]
    exact (restrictOperators _ (fibrePointsEquiv f b a).2).commutes c

/-- The restrictions of a section of the pushforward to the points over `b`. -/
def pushforwardFibreEquiv (M : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k A)))
    (b : B) : (fibre k b).obj ((discretePushforward f).obj M) ≃ₗ[k]
      ∀ a : {a : A // pointMap f a = b}, (fibre k a.1).obj M :=
  LinearEquiv.ofBijective (LinearMap.pi (pushforwardFibreMap f M b)) <| by
    have h := toFamily_app_bijective k M (f.left ⁻¹ᵁ component k b)
    refine ⟨fun m n he => h.1 (funext fun a => ?_), fun y => ?_⟩
    · exact congrFun he ((fibrePointsEquiv f b).symm a)
    · obtain ⟨m, hm⟩ := h.2 fun a => y ((fibrePointsEquiv f b).symm a)
      exact ⟨m, funext fun a => congrFun hm (fibrePointsEquiv f b a)⟩

/-- **The fibres of the pushforward are the products of the fibres over the point.** -/
def pushforwardFibreIso :
    discretePushforward f ⋙ fibres k B ≅ fibres k A ⋙ fibreProduct (pointMap f) :=
  NatIso.ofComponents (fun M => Pi.isoMk fun b => (pushforwardFibreEquiv f M b).toModuleIso)
    fun g => funext fun b => ModuleCat.hom_ext (LinearMap.ext fun m => funext fun a =>
      (PresheafOfModules.naturality_apply g.val (homOfLE (fibrePointsEquiv f b a).2).op m).symm)

/-- Products of surjections over the fibres are surjective. -/
theorem fibreProduct_map_surjective (g : A → B) {F G : A → ModuleCat.{u} k} (φ : F ⟶ G)
    (h : ∀ a, Function.Surjective (φ a).hom) (b : B) :
    Function.Surjective ((fibreProduct g).map φ b).hom :=
  fun y => ⟨fun a => (h a.1 (y a)).choose, funext fun a => (h a.1 (y a)).choose_spec⟩

/-- The fibres of an epimorphism are surjective. -/
theorem fibres_map_surjective {Y : Type u}
    {M N : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k Y))} (g : M ⟶ N)
    [Epi g] (y : Y) : Function.Surjective ((fibres k Y).map g y).hom := by
  let e := (fibresEquivalence k Y).trans (piEquivalenceFunctorDiscrete Y (ModuleCat.{u} k))
  have h : Epi ((e.functor.map g).app ⟨y⟩) := inferInstance
  exact (ModuleCat.epi_iff_surjective _).1 h

/-- **The pushforward keeps epimorphisms.** -/
theorem epi_map_discretePushforward
    {M N : SheafOfModules.{u} (differentialOperatorSheaf (discretePoints k A))} (g : M ⟶ N)
    [Epi g] : Epi ((discretePushforward f).map g) := by
  refine (fibresEquivalence k B).functor.epi_of_epi_map ⟨fun {W} u v huv => funext fun b => ?_⟩
  have hb : Function.Surjective ((fibres k B).map ((discretePushforward f).map g) b).hom := by
    have hn : (fibres k B).map ((discretePushforward f).map g) b =
        (pushforwardFibreIso f).hom.app M b ≫
          (fibreProduct (pointMap f)).map ((fibres k A).map g) b ≫
            (pushforwardFibreIso f).inv.app N b :=
      congrFun (NatIso.naturality_2 (pushforwardFibreIso f) g).symm b
    have h₁ : Function.Surjective ((pushforwardFibreIso f).hom.app M b).hom :=
      (pushforwardFibreEquiv f M b).surjective
    have h₂ : Function.Surjective ((pushforwardFibreIso f).inv.app N b).hom :=
      (pushforwardFibreEquiv f N b).symm.surjective
    rw [hn, ModuleCat.hom_comp, ModuleCat.hom_comp, LinearMap.coe_comp, LinearMap.coe_comp]
    exact (h₂.comp (fibreProduct_map_surjective _ _ (fibres_map_surjective g) b)).comp h₁
  have := (ModuleCat.epi_iff_surjective _).2 hb
  exact (cancel_epi ((fibres k B).map ((discretePushforward f).map g) b)).1 (congrFun huv b)

/-- The pushforward keeps finite limits. -/
instance preservesFiniteLimits_discretePushforward :
    PreservesFiniteLimits (discretePushforward f) :=
  have : (PresheafOfModules.pushforward.{u} (discretePullOperators f).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top _)
  have : PreservesLimitsOfSize.{0, 0} (discretePushforward f) :=
    (SheafOfModules.pullbackPushforwardAdjunction (discretePullOperators f)).rightAdjoint_preservesLimits
  PreservesLimitsOfSize.preservesFiniteLimits _

/-- The pushforward is exact. -/
instance preservesFiniteColimits_discretePushforward :
    PreservesFiniteColimits (discretePushforward f) := by
  have : (discretePushforward f).PreservesEpimorphisms :=
    ⟨fun g _ => epi_map_discretePushforward f g⟩
  have := Functor.preservesHomology_of_preservesEpis_and_kernels (discretePushforward f)
  exact (discretePushforward f).preservesFiniteColimits_of_preservesHomology

variable [CharZero k] [Smooth (discretePoints k A).hom] [Smooth (discretePoints k B).hom]

/-- **`f_*(D_{B←A} ⊗ M)` is the pushforward of `M`.** -/
def tensorPushforwardIso :
    (transferBimoduleLeft f).sheafTensorOnSheaves ⋙ pushforwardModules f ≅ discretePushforward f :=
  Functor.isoWhiskerRight (discreteSheafTensorIso f) _ ≪≫ germPushforwardIso f

end LanglandsSatake.DiscreteImage
