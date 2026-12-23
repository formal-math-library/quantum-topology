import Canon.LanglandsStatement.RootedGlobalChain
import Canon.Lemmas.LanglandsTheory.Hecke.TransportAlong
import Canon.Lemmas.LanglandsSpectral.HK.RootedGlobalChainPush

/-!
# Chains on the curve over one operation, their cuts and their roots

Chains on the curve, with or without roots of a line at the cuts, are cofibred in groupoids over
operations with the module as output and algebras.  Over one operation every cut gives a point of
the stack of bundles, and of the gerbe of square roots when there are roots.  Along a map of
operations a cut of the target has a lift, and transport keeps the roots there.

## Main definitions

* `LanglandsTheory.Hecke.curveFibre`, `LanglandsTheory.Hecke.rootedCurveFibre`: the chains over an
  operation, with the transports `curveTransport`, `rootedCurveTransport`.
* `LanglandsTheory.Hecke.forgetCurveRoots`: forgetting roots.
* `LanglandsTheory.Hecke.cutFunctor`: the bundle at a cut.
* `LanglandsTheory.Hecke.rootHom`, `LanglandsTheory.Hecke.transportRoot`: the maps of roots.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]
  (G : Over (Spec (CommRingCat.of k))) [GrpObj G]

/-- The operation and the algebra of a chain on the curve. -/
abbrev curveBase : GlobalChain.{u, u + 1} X G ⥤ ModuleOperation.{u + 1} × CommAlgCat.{u} k :=
  GlobalChain.toOperation.prod' GlobalChain.toAlgebra

variable {X G}

/-- A chain has images over all maps of operations and algebras. -/
theorem curveBase_exists_lift (a : GlobalChain.{u, u + 1} X G)
    {d : ModuleOperation.{u + 1} × CommAlgCat.{u} k} (f : (curveBase X G).obj a ⟶ d) :
    ∃ (b : GlobalChain.{u, u + 1} X G) (φ : a ⟶ b), (curveBase X G).IsHomLift f φ :=
  ⟨LanglandsSpectral.GlobalChain.push a f.1 f.2, LanglandsSpectral.GlobalChain.toPush a f.1 f.2,
    IsHomLift.of_fac' _ _ _ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- Every morphism of chains is cocartesian. -/
theorem curveBase_existsUnique_factor {a b c : GlobalChain.{u, u + 1} X G} (φ : a ⟶ b)
    (g : a ⟶ c) (w : (curveBase X G).obj b ⟶ (curveBase X G).obj c)
    (h : (curveBase X G).map φ ≫ w = (curveBase X G).map g) :
    ∃! χ : b ⟶ c, (curveBase X G).map χ = w ∧ φ ≫ χ = g := by
  obtain ⟨χ, ⟨h₁, h₂, h₃⟩, hu⟩ := LanglandsSpectral.GlobalChain.existsUnique_factor φ g w.1 w.2
    (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact ⟨χ, ⟨Prod.ext h₁ h₂, h₃⟩,
    fun χ' h' => hu χ' ⟨congrArg Prod.fst h'.1, congrArg Prod.snd h'.1, h'.2⟩⟩

variable (X G)

/-- The chains over an operation. -/
abbrev curveFibre (ρ : ModuleOperation.{u + 1}) : ClassicalPrestack k :=
  operationFibre (curveBase X G) curveBase_exists_lift curveBase_existsUnique_factor ρ

/-- Transport of chains along a map of operations. -/
abbrev curveTransport {ρ σ : ModuleOperation.{u + 1}} (f : ρ ⟶ σ) :
    (curveFibre X G ρ).toBasedCategory ⥤ᵇ (curveFibre X G σ).toBasedCategory :=
  operationTransport (curveBase X G) curveBase_exists_lift curveBase_existsUnique_factor f

variable {X G} (L : StackLine (bunStack X G))

/-- The operation and the algebra of a chain with roots on the curve. -/
abbrev rootedCurveBase :
    RootedGlobalChain.{u, u + 1} L ⥤ ModuleOperation.{u + 1} × CommAlgCat.{u} k :=
  RootedGlobalChain.toChain L ⋙ curveBase X G

/-- A chain with roots has images over all maps of operations and algebras. -/
theorem rootedCurveBase_exists_lift (a : RootedGlobalChain.{u, u + 1} L)
    {d : ModuleOperation.{u + 1} × CommAlgCat.{u} k} (f : (rootedCurveBase L).obj a ⟶ d) :
    ∃ (b : RootedGlobalChain.{u, u + 1} L) (φ : a ⟶ b), (rootedCurveBase L).IsHomLift f φ :=
  ⟨LanglandsSpectral.RootedGlobalChain.push a f.1 f.2,
    LanglandsSpectral.RootedGlobalChain.toPush a f.1 f.2,
    IsHomLift.of_fac' _ _ _ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

/-- Every morphism of chains with roots is cocartesian. -/
theorem rootedCurveBase_existsUnique_factor {a b c : RootedGlobalChain.{u, u + 1} L} (φ : a ⟶ b)
    (g : a ⟶ c) (w : (rootedCurveBase L).obj b ⟶ (rootedCurveBase L).obj c)
    (h : (rootedCurveBase L).map φ ≫ w = (rootedCurveBase L).map g) :
    ∃! χ : b ⟶ c, (rootedCurveBase L).map χ = w ∧ φ ≫ χ = g := by
  obtain ⟨χ, ⟨h₁, h₂, h₃⟩, hu⟩ := LanglandsSpectral.RootedGlobalChain.existsUnique_factor φ g w.1
    w.2 (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact ⟨χ, ⟨Prod.ext h₁ h₂, h₃⟩,
    fun χ' h' => hu χ' ⟨congrArg Prod.fst h'.1, congrArg Prod.snd h'.1, h'.2⟩⟩

/-- The chains with roots over an operation. -/
abbrev rootedCurveFibre (ρ : ModuleOperation.{u + 1}) : ClassicalPrestack k :=
  operationFibre (rootedCurveBase L) (rootedCurveBase_exists_lift L)
    (rootedCurveBase_existsUnique_factor L) ρ

/-- Transport of chains with roots along a map of operations. -/
abbrev rootedCurveTransport {ρ σ : ModuleOperation.{u + 1}} (f : ρ ⟶ σ) :
    (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ (rootedCurveFibre L σ).toBasedCategory :=
  operationTransport (rootedCurveBase L) (rootedCurveBase_exists_lift L)
    (rootedCurveBase_existsUnique_factor L) f

/-- Forgetting the roots over an operation. -/
abbrev forgetCurveRoots (ρ : ModuleOperation.{u + 1}) :
    (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ (curveFibre X G ρ).toBasedCategory :=
  fibreFunctor (RootedGlobalChain.toChain L) (𝟭 _) rfl (rootedCurveBase_exists_lift L)
    (rootedCurveBase_existsUnique_factor L) curveBase_exists_lift curveBase_existsUnique_factor ρ

variable {L}

/-- A cut lifted twice is lifted along the composite. -/
theorem lift_lift {ρ ρ' ρ'' : ModuleOperation.{w}} (f : ρ ⟶ ρ') (g : ρ' ⟶ ρ'')
    (c : GlobalCut ρ'') : (c.lift g).lift f = c.lift (f ≫ g) :=
  Subtype.ext (c.1.lift_comp f g).symm

/-- A cut lifted along an identity. -/
theorem lift_id {ρ : ModuleOperation.{w}} (c : GlobalCut ρ) : c.lift (𝟙 ρ) = c :=
  Subtype.ext c.1.lift_id

/-- A transport of a morphism along identifications, undone at the target. -/
theorem eqToHom_conj_comp_eqToHom {C : Type*} [Category C] {a a' b b' : C} (m : a' ⟶ b)
    (e e' : a = a') (h : b = b') (h' : b' = b) :
    (eqToHom e ≫ m ≫ eqToHom h) ≫ eqToHom h' = eqToHom e' ≫ m := by
  subst e h
  simp

section Cuts

variable {ρ : ModuleOperation.{u + 1}}

/-- The operation of a chain over an operation. -/
theorem operation_eq (a : (curveFibre X G ρ).obj) : a.1.operation = ρ := a.2

/-- The cut of a chain over an operation at a cut of the operation. -/
def cutAt (a : (curveFibre X G ρ).obj) (D : GlobalCut ρ) : GlobalCut a.1.operation :=
  D.lift (eqToHom (operation_eq a))

/-- The map of operations of a morphism over an operation. -/
theorem hom_operation {a b : (curveFibre X G ρ).obj} (φ : a ⟶ b) :
    GlobalChain.Hom.operation φ.1 = eqToHom ((operation_eq a).trans (operation_eq b).symm) :=
  fiber_map_fst (curveBase X G) φ

/-- Morphisms over an operation keep cuts. -/
theorem cutAt_lift {a b : (curveFibre X G ρ).obj} (φ : a ⟶ b) (D : GlobalCut ρ) :
    cutAt a D = (cutAt b D).lift (GlobalChain.Hom.operation φ.1) := by
  rw [cutAt, cutAt, lift_lift, hom_operation φ, eqToHom_trans]

/-- **The bundle at a cut** of the chains over an operation. -/
def cutFunctor (D : GlobalCut ρ) :
    (curveFibre X G ρ).toBasedCategory ⥤ᵇ (bunStack X G).toBasedCategory where
  obj a := a.1.cutBundle (cutAt a D).1 (cutAt a D).2
  map φ := GlobalChain.cutMap φ.1 (congrArg Subtype.val (cutAt_lift φ D)).le
  map_id a := GlobalChain.cutMap_id (cutAt a D) _
  map_comp φ ψ := GlobalChain.cutMap_comp φ.1 ψ.1 _ _ _
  w := rfl

/-- The map of the bundles at a cut of the operation. -/
theorem cutFunctor_map {a b : (curveFibre X G ρ).obj} (φ : a ⟶ b) (D : GlobalCut ρ) :
    (cutFunctor D).map φ = GlobalChain.cutMap φ.1 (congrArg Subtype.val (cutAt_lift φ D)).le :=
  rfl

/-- The map of the roots at a cut of a morphism over an operation. -/
def rootHom {a b : (rootedCurveFibre L ρ).obj} (φ : a ⟶ b) (D : GlobalCut ρ) :
    a.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj a) D) ⟶
      b.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj b) D) :=
  RootedGlobalChain.Hom.root φ.1 (cutAt_lift ((forgetCurveRoots L ρ).map φ) D)

/-- The map of roots is over the map of bundles. -/
theorem rootHom_point {a b : (rootedCurveFibre L ρ).obj} (φ : a ⟶ b) (D : GlobalCut ρ) :
    (rootHom φ D).point = (cutFunctor D).map ((forgetCurveRoots L ρ).map φ) :=
  (RootedGlobalChain.Hom.root_point φ.1 (cutAt_lift ((forgetCurveRoots L ρ).map φ) D)).trans
    (cutFunctor_map ((forgetCurveRoots L ρ).map φ) D).symm

/-- The map of roots of an identity. -/
theorem rootHom_id (a : (rootedCurveFibre L ρ).obj) (D : GlobalCut ρ) : rootHom (𝟙 a) D = 𝟙 _ :=
  rfl

/-- The map of roots of a composite. -/
theorem rootHom_comp {a b c : (rootedCurveFibre L ρ).obj} (φ : a ⟶ b) (ψ : b ⟶ c)
    (D : GlobalCut ρ) : rootHom (φ ≫ ψ) D = rootHom φ D ≫ rootHom ψ D :=
  RootedGlobalChain.Hom.comp_root φ.1 ψ.1 _ _ _

/-- Every cut of a chain over an operation is at a cut of the operation. -/
theorem exists_cutAt_eq (a : (curveFibre X G ρ).obj) (c : GlobalCut a.1.operation) :
    ∃ D, cutAt a D = c :=
  ⟨c.lift (eqToHom (operation_eq a).symm), by
    rw [cutAt, lift_lift, eqToHom_trans, eqToHom_refl, lift_id]⟩

/-- Morphisms of chains with roots over an operation agree when their chains and their maps of
roots at the cuts of the operation do. -/
theorem hom_ext_rootHom {a b : (rootedCurveFibre L ρ).obj} {φ ψ : a ⟶ b}
    (hc : (forgetCurveRoots L ρ).map φ = (forgetCurveRoots L ρ).map ψ)
    (hr : ∀ D, rootHom φ D = rootHom ψ D) : φ = ψ := by
  refine Subtype.ext (RootedGlobalChain.Hom.ext' (congrArg Subtype.val hc) fun {E c} h h' => ?_)
  obtain ⟨D, rfl⟩ := exists_cutAt_eq ((forgetCurveRoots L ρ).obj b) c
  obtain rfl : E = cutAt ((forgetCurveRoots L ρ).obj a) D :=
    h.trans (cutAt_lift ((forgetCurveRoots L ρ).map φ) D).symm
  exact congrArg SquareRootPoint.Hom.root (hr D)

/-- A morphism of chains over an operation lifts to one with roots by maps of roots over its maps
of bundles. -/
theorem exists_rootHom_eq {a b : (rootedCurveFibre L ρ).obj}
    (φ : (forgetCurveRoots L ρ).obj a ⟶ (forgetCurveRoots L ρ).obj b)
    (u : ∀ D, a.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj a) D) ⟶
      b.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj b) D))
    (hu : ∀ D, (u D).point = (cutFunctor D).map φ) :
    ∃ χ : a ⟶ b, (forgetCurveRoots L ρ).map χ = φ ∧ ∀ D, rootHom χ D = u D := by
  choose down hdown using exists_cutAt_eq ((forgetCurveRoots L ρ).obj b)
  have hv : ∀ {E : GlobalCut a.1.chain.operation} {c : GlobalCut b.1.chain.operation}
      (_ : E = c.lift (GlobalChain.Hom.operation φ.1)),
      ∃ v : a.1.rootPoint E ⟶ b.1.rootPoint c,
        ∀ (D : GlobalCut ρ) (e : cutAt ((forgetCurveRoots L ρ).obj a) D = E)
          (e' : cutAt ((forgetCurveRoots L ρ).obj b) D = c),
          v = RootedGlobalChain.castPoint e.symm ≫ u D ≫ RootedGlobalChain.castPoint e' := by
    intro E c h
    have he : cutAt ((forgetCurveRoots L ρ).obj a) (down c) = E :=
      (cutAt_lift φ (down c)).trans
        ((congrArg (GlobalCut.lift (GlobalChain.Hom.operation φ.1)) (hdown c)).trans h.symm)
    refine ⟨RootedGlobalChain.castPoint he.symm ≫ u (down c) ≫
      RootedGlobalChain.castPoint (hdown c), fun D e e' => ?_⟩
    have inj : down c = D := by
      have := congrArg (GlobalCut.lift (eqToHom (operation_eq ((forgetCurveRoots L ρ).obj b)).symm))
        ((hdown c).trans e'.symm)
      rwa [cutAt, cutAt, lift_lift, lift_lift, eqToHom_trans, eqToHom_refl, lift_id,
        lift_id] at this
    subst inj
    rfl
  choose v hv' using @hv
  refine ⟨⟨⟨φ.1, fun h => v h, fun {E c} h => ?_⟩, ?_⟩, rfl, fun D => ?_⟩
  · have he : cutAt ((forgetCurveRoots L ρ).obj a) (down c) = E :=
      (cutAt_lift φ (down c)).trans
        ((congrArg (GlobalCut.lift (GlobalChain.Hom.operation φ.1)) (hdown c)).trans h.symm)
    rw [hv' h (down c) he (hdown c)]
    revert h he
    generalize hc : hdown c = hc'
    clear hc
    revert hc'
    generalize down c = D
    rintro rfl h rfl
    change (𝟙 _ ≫ u D ≫ 𝟙 _).point = _
    rw [Category.id_comp, Category.comp_id, hu D]
    rfl
  · exact IsHomLift.of_fac' _ _ _ a.2 b.2 ((hom_operation φ).trans
      (by simp; rfl))
  · exact (hv' (cutAt_lift φ D) D rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))

end Cuts

section Transport

variable {ρ σ : ModuleOperation.{u + 1}} (f : ρ ⟶ σ) (c : GlobalCut σ)

/-- The lift of a cut of the target in a chain over the source. -/
theorem cutAt_transportHom (a : (curveFibre X G ρ).obj) :
    cutAt a (c.lift f) = (cutAt ((curveTransport X G f).obj a) c).lift
      (GlobalChain.Hom.operation
        (transportHom (curveBase X G) curveBase_exists_lift f a)) := by
  have h : GlobalChain.Hom.operation (transportHom (curveBase X G) curveBase_exists_lift f a) =
      eqToHom (operation_eq a) ≫ f ≫ eqToHom (operation_eq ((curveTransport X G f).obj a)).symm :=
    congrArg Prod.fst (map_transportHom (curveBase X G) curveBase_exists_lift f a)
  refine (lift_lift (eqToHom _) f c).trans (Eq.trans ?_ (lift_lift _ _ c).symm)
  refine congrArg (fun g => GlobalCut.lift g c) (Eq.trans ?_ (congrArg (· ≫ eqToHom _) h).symm)
  exact (eqToHom_conj_comp_eqToHom f _ _ _ _).symm

/-- The lift of a cut of the target in a chain with roots over the source. -/
theorem cutAt_rootedTransportHom (a : (rootedCurveFibre L ρ).obj) :
    cutAt ((forgetCurveRoots L ρ).obj a) (c.lift f) =
      (cutAt ((forgetCurveRoots L σ).obj ((rootedCurveTransport L f).obj a)) c).lift
        (RootedGlobalChain.Hom.chain
          (transportHom (rootedCurveBase L) (rootedCurveBase_exists_lift L) f a)).operation := by
  have h : (RootedGlobalChain.Hom.chain
        (transportHom (rootedCurveBase L) (rootedCurveBase_exists_lift L) f a)).operation =
      eqToHom a.2 ≫ f ≫ eqToHom ((rootedCurveTransport L f).obj a).2.symm :=
    congrArg Prod.fst (map_transportHom (rootedCurveBase L) (rootedCurveBase_exists_lift L) f a)
  refine (lift_lift (eqToHom _) f c).trans (Eq.trans ?_ (lift_lift _ _ c).symm)
  refine congrArg (fun g => GlobalCut.lift g c) (Eq.trans ?_ (congrArg (· ≫ eqToHom _) h).symm)
  exact (eqToHom_conj_comp_eqToHom f _ _ _ _).symm

/-- The map of the root at the lift of a cut to that of the transport at the cut. -/
def transportRoot (a : (rootedCurveFibre L ρ).obj) :
    a.1.rootPoint (cutAt ((forgetCurveRoots L ρ).obj a) (c.lift f)) ⟶
      ((rootedCurveTransport L f).obj a).1.rootPoint
        (cutAt ((forgetCurveRoots L σ).obj ((rootedCurveTransport L f).obj a)) c) :=
  RootedGlobalChain.Hom.root _ (cutAt_rootedTransportHom f c a)

/-- **The maps of roots to the transports are natural.** -/
theorem transportRoot_naturality {a b : (rootedCurveFibre L ρ).obj} (φ : a ⟶ b) :
    transportRoot f c a ≫ rootHom ((rootedCurveTransport L f).map φ) c =
      rootHom φ (c.lift f) ≫ transportRoot f c b := by
  let p := rootedCurveBase L
  let hl := rootedCurveBase_exists_lift L
  have n := (existsUnique_transportMap p hl (rootedCurveBase_existsUnique_factor L) f
    φ).choose_spec.1.2
  let l := transportHom p hl f a
  let m := ((rootedCurveTransport L f).map φ).1
  have h₁ := cutAt_rootedTransportHom f c a
  have h₂ := cutAt_lift ((forgetCurveRoots L σ).map ((rootedCurveTransport L f).map φ)) c
  have h : cutAt ((forgetCurveRoots L ρ).obj a) (c.lift f) =
      (cutAt ((forgetCurveRoots L σ).obj ((rootedCurveTransport L f).obj b)) c).lift
        (RootedGlobalChain.Hom.comp l m).chain.operation :=
    h₁.trans ((congrArg (GlobalCut.lift l.chain.operation) h₂).trans (lift_lift _ _ _))
  refine (RootedGlobalChain.Hom.comp_root l m h h₁ h₂).symm.trans ?_
  refine (LanglandsSpectral.RootedGlobalChain.root_congr n h ?_).trans ?_
  · exact (cutAt_lift ((forgetCurveRoots L ρ).map φ) (c.lift f)).trans
      ((congrArg (GlobalCut.lift _) (cutAt_rootedTransportHom f c b)).trans (lift_lift _ _ _))
  · exact RootedGlobalChain.Hom.comp_root φ.1 (transportHom p hl f b) _
      (cutAt_lift ((forgetCurveRoots L ρ).map φ) (c.lift f)) (cutAt_rootedTransportHom f c b)

end Transport

end LanglandsTheory.Hecke

end
