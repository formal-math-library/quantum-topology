/-
The compact objects of composites of central algebras.
-/
import Canon.Lemmas.SharedLemmasB.IndCompletions.Proofs.CompactRelativeProduct
import Canon.Lemmas.HigherFusion.GappedBoundary.AlgTwoCatC.CompactCentral

/-!
# Compact objects of composites of central algebras

* `HigherFusion.compactCentralComposite`: the compact objects of a composite of central algebras are
  the composite of the compact objects.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor SharedLemmasB
open HigherFusion.IsInvertibleBraidedCategory SharedLemmasB.IndCompletions

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace HigherFusion

variable {k : Type u} [Field k] {X Y Z : BrTensCat k}

section Actions

variable (hX : IsObj X) (hY : IsObj Y) (C : CentralAlg X Y) (hC : IsOne C)

include hX hC in
/-- The right action on a central algebra preserves compact objects. -/
theorem isCompactRightAction_rightAction :
    letI := C.rightAction
    IsCompactRightAction Y.carrier C.carrier :=
  letI := C.rightAction
  ⟨fun _ _ h h' => hC.1.2.2 _ _ h (hC.2 _ _ hX.2.1 h')⟩

include hY hC in
/-- The left action on a central algebra preserves compact objects. -/
theorem isCompactLeftAction_leftAction :
    letI := C.leftAction
    IsCompactLeftAction X.carrier C.carrier :=
  letI := C.leftAction
  ⟨fun _ _ h h' => hC.1.2.2 _ _ (hC.2 _ _ h hY.2.1) h'⟩

omit hC in
/-- The right action on a central algebra is cocontinuous in the object acted on. -/
theorem preservesColimits_actionRight_rightAction (y : Y.carrier) :
    letI := C.rightAction
    PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight C.carrier y) :=
  (C.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 (C.right.obj y).1).2.2

/-- The right action on a central algebra is cocontinuous in the acting object. -/
theorem preservesColimits_actionLeft_rightAction (c : C.carrier) :
    letI := C.rightAction
    PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft Y.carrier c) :=
  ((C.isCocontinuousBilinear.1 (𝟙_ X.carrier)).comp k
    (C.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 c)).2.2

/-- The left action on a central algebra is cocontinuous in the object acted on. -/
theorem preservesColimits_actionLeft_leftAction (x : X.carrier) :
    letI := C.leftAction
    PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft C.carrier x) :=
  (C.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.1 (C.left.obj x).1).2.2

/-- The left action on a central algebra is cocontinuous in the acting object. -/
theorem preservesColimits_actionRight_leftAction (c : C.carrier) :
    letI := C.leftAction
    PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionRight X.carrier c) :=
  ((C.isCocontinuousBilinear.2 (𝟙_ Y.carrier)).comp k
    (C.toTensCat.isPrTensor.isCocontinuousBilinear_curriedTensor.2 c)).2.2

end Actions

/-- The two equations of a monoidal natural transformation, for given monoidal structures. -/
theorem isMonoidal_of {C D : Type*} {_ : Category C} {_ : MonoidalCategory C} {_ : Category D}
    {_ : MonoidalCategory D} {F G : C ⥤ D} {τ : F ⟶ G} {_ : F.LaxMonoidal} {_ : G.LaxMonoidal}
    (h : ε F ≫ τ.app (𝟙_ C) = ε G)
    (h' : ∀ c d : C, μ F c d ≫ τ.app (c ⊗ d) = (τ.app c ⊗ₘ τ.app d) ≫ μ G c d) :
    NatTrans.IsMonoidal τ :=
  ⟨h, h'⟩

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction

/-- The compact objects of a composite of central algebras are the composite of the compact
objects. -/
noncomputable def compactCentralComposite (hX : IsObj X) (hY : IsObj Y) (hZ : IsObj Z)
    {C : CentralAlg X Y} {D : CentralAlg Y Z} {E : CentralAlg X Z} (hC : IsOne C) (hD : IsOne D)
    (hE : IsOne E) (c : CentralAlg.Composite C D E) :
    CentralAlgC.Composite (compactCentral hX hY C hC) (compactCentral hY hZ D hD)
      (compactCentral hX hZ E hE) :=
  haveI : IsLocallyFinitelyPresentable.{u} X.carrier := hX.1
  haveI : IsLocallyFinitelyPresentable.{u} Y.carrier := hY.1
  haveI : IsLocallyFinitelyPresentable.{u} Z.carrier := hZ.1
  haveI : IsLocallyFinitelyPresentable.{u} C.carrier := hC.1.1
  haveI : IsLocallyFinitelyPresentable.{u} D.carrier := hD.1.1
  haveI : IsLocallyFinitelyPresentable.{u} E.carrier := hE.1.1
  haveI : (ObjectProperty.isFinitelyPresentable.{u} Y.carrier).IsMonoidal :=
    isMonoidal_isFinitelyPresentable hY
  haveI : (ObjectProperty.isFinitelyPresentable.{u} C.carrier).IsMonoidal :=
    isMonoidal_isFinitelyPresentable hC.1
  haveI : (ObjectProperty.isFinitelyPresentable.{u} D.carrier).IsMonoidal :=
    isMonoidal_isFinitelyPresentable hD.1
  haveI : (ObjectProperty.isFinitelyPresentable.{u} E.carrier).IsMonoidal :=
    isMonoidal_isFinitelyPresentable hE.1
  haveI := isCompactRightAction_rightAction hX C hC
  haveI := isCompactLeftAction_leftAction hZ D hD
  haveI := preservesColimits_actionRight_rightAction C
  haveI := preservesColimits_actionLeft_rightAction C
  haveI := preservesColimits_actionLeft_leftAction D
  haveI := preservesColimits_actionRight_leftAction D
  haveI := fun y : Y.carrier => (Y.isPrTensor.isCocontinuousBilinear_curriedTensor.1 y).2.2
  haveI := fun y : Y.carrier => (Y.isPrTensor.isCocontinuousBilinear_curriedTensor.2 y).2.2
  { balanced := compactBalanced c.balanced c.isRelativeDeligneKellyProduct.isCocontinuousBilinear
      ((isRelativeDeligneKellyProduct_iff_compact
        c.isRelativeDeligneKellyProduct.isCocontinuousBilinear).1
          c.isRelativeDeligneKellyProduct).choose
    isRelativeDeligneKellyProduct := ((isRelativeDeligneKellyProduct_iff_compact
        c.isRelativeDeligneKellyProduct.isCocontinuousBilinear).1
          c.isRelativeDeligneKellyProduct).choose_spec
    monoidal :=
      letI := c.monoidal
      let F := Functor.uncurry.obj c.balanced.functor
      Functor.CoreMonoidal.toMonoidal
        { εIso := ObjectProperty.isoMk _ (Functor.Monoidal.εIso F)
          μIso := fun p q => ObjectProperty.isoMk _
            (Functor.Monoidal.μIso F (p.1.obj, p.2.obj) (q.1.obj, q.2.obj))
          μIso_hom_natural_left := fun f q => by
            ext
            exact μ_natural_left F (Prod.mkHom f.1.hom f.2.hom) (q.1.obj, q.2.obj)
          μIso_hom_natural_right := fun p f => by
            ext
            exact μ_natural_right F (p.1.obj, p.2.obj) (Prod.mkHom f.1.hom f.2.hom)
          associativity := fun p q r => by
            ext
            exact Functor.LaxMonoidal.associativity F (p.1.obj, p.2.obj) (q.1.obj, q.2.obj)
              (r.1.obj, r.2.obj)
          left_unitality := fun p => by
            ext
            exact Functor.LaxMonoidal.left_unitality F (p.1.obj, p.2.obj)
          right_unitality := fun p => by
            ext
            exact Functor.LaxMonoidal.right_unitality F (p.1.obj, p.2.obj) }
    balancing_tensor_left := fun c₁ c₂ a d₁ d₂ => by
      ext
      exact c.balancing_tensor_left c₁.obj c₂.obj a.obj d₁.obj d₂.obj
    balancing_tensor_right := fun c₁ c₂ a d₁ d₂ => by
      ext
      exact c.balancing_tensor_right c₁.obj c₂.obj a.obj d₁.obj d₂.obj
    centralIso := NatIso.ofComponents
      (fun p => ObjectProperty.isoMk _ (c.centralIso.app (p.1.obj, p.2.obj)))
      fun f => by
        ext
        exact c.centralIso.hom.naturality (Prod.mkHom f.1.hom f.2.hom)
    centralIso_isMonoidal := isMonoidal_of
      (by ext; exact c.centralIso_isMonoidal.unit) fun p q => by
        ext
        exact c.centralIso_isMonoidal.tensor (p.1.obj, p.2.obj) (q.1.obj, q.2.obj)
    centralIso_halfBraiding := fun p a d => by
      ext
      exact c.centralIso_halfBraiding (p.1.obj, p.2.obj) a.obj d.obj }

end HigherFusion
