import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.LeftFibration
import Canon.Lemmas.LanglandsTheory.Hecke.CurveFibres

/-!
# Chains on the curve with a root at a cut of a part

For a map of operations with one cut in the target, the chains with roots over the source map to
the chains over it with a chain with roots over the target and an isomorphism from the transport.
The root there is that at the lift of the cut, and only the other roots are forgotten.

## Main definitions

* `LanglandsTheory.Hecke.toRootedTarget`: the morphism to the 2-fibre product.
* `LanglandsTheory.Hecke.targetCut`: the bundle at the lift of a cut and that at the cut.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry

namespace LanglandsTheory.Hecke

section General

variable {k : Type u} [CommRing k] {Z : ClassicalPrestack k}

/-- A morphism of points over an isomorphism of algebras is an isomorphism. -/
theorem isIso_of_isIso_map {a b : Z.obj} (φ : a ⟶ b) (h : IsIso (Z.p.map φ)) : IsIso φ :=
  have := Z.isStronglyCocartesian φ
  Functor.IsStronglyCocartesian.isIso_of_base_isIso Z.p (Z.p.map φ) φ

/-- An identification is an isomorphism. -/
theorem isIso_of_eqToHom_map {C : Type*} [Category C] {a b : C} {φ : a ⟶ b} {e : a = b}
    (h : φ = eqToHom e) : IsIso φ :=
  h ▸ inferInstance

/-- Morphisms of points out of an image are determined by their composite and their map of
algebras. -/
theorem point_ext_of_comp {a b c : Z.obj} (φ : a ⟶ b) {χ χ' : b ⟶ c}
    (h : Z.p.map χ = Z.p.map χ') (h' : φ ≫ χ = φ ≫ χ') : χ = χ' :=
  (ClassicalPrestack.existsUnique_factor Z φ (φ ≫ χ') (Z.p.map χ')
    (Z.p.map_comp _ _).symm).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

/-- Morphisms of square roots factor uniquely over a given factorisation of points. -/
theorem existsUnique_pointFactor {L : StackLine Z} {P Q Y : SquareRootPoint L} (n : P ⟶ Q)
    (v : P ⟶ Y) (π : Q.point ⟶ Y.point) (h : n.point ≫ π = v.point) :
    ∃! u : Q ⟶ Y, u.point = π ∧ n ≫ u = v := by
  obtain ⟨u, ⟨hu, hu'⟩, huniq⟩ := ClassicalPrestack.existsUnique_factor (squareRootGerbe L) n v
    (Z.p.map π) ((Z.p.map_comp _ _).symm.trans (congrArg Z.p.map h))
  refine ⟨u, ⟨point_ext_of_comp n.point hu
    ((SquareRootPoint.comp_point n u).symm.trans
      ((congrArg SquareRootPoint.Hom.point hu').trans h.symm)), hu'⟩,
    fun u' hu'' => huniq u' ⟨congrArg Z.p.map hu''.1, hu''.2⟩⟩

end General

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}
  {ρ σ : ModuleOperation.{u + 1}} (f : ρ ⟶ σ) (c : GlobalCut σ)

/-- Maps of bundles of equal morphisms of chains are equal. -/
theorem cutMap_eq_of_eq {A B : GlobalChain.{u, u + 1} X G} {φ ψ : A ⟶ B} (e : φ = ψ)
    {D : GlobalCut A.operation} {E : GlobalCut B.operation}
    (h : D.1 ≤ E.1.lift (GlobalChain.Hom.operation φ))
    (h' : D.1 ≤ E.1.lift (GlobalChain.Hom.operation ψ)) :
    GlobalChain.cutMap φ h = GlobalChain.cutMap ψ h' := by
  subst e
  rfl

/-- The bundle at the lift of a cut of the target and that of the transport at the cut. -/
def transportCut (a : (curveFibre X G ρ).obj) :
    (cutFunctor (c.lift f)).obj a ⟶ (cutFunctor c).obj ((curveTransport X G f).obj a) :=
  GlobalChain.cutMap (transportHom (curveBase X G) curveBase_exists_lift f a)
    (congrArg Subtype.val (cutAt_transportHom f c a)).le

/-- The maps to the bundles of the transports are natural. -/
theorem transportCut_naturality {a b : (curveFibre X G ρ).obj} (φ : a ⟶ b) :
    transportCut f c a ≫ (cutFunctor c).map ((curveTransport X G f).map φ) =
      (cutFunctor (c.lift f)).map φ ≫ transportCut f c b := by
  have n := (existsUnique_transportMap (curveBase X G) curveBase_exists_lift
    curveBase_existsUnique_factor f φ).choose_spec.1.2
  have h₁ := cutAt_transportHom f c a
  have h₂ := cutAt_lift ((curveTransport X G f).map φ) c
  have hl : cutAt a (c.lift f) = (cutAt ((curveTransport X G f).obj b) c).lift
      (GlobalChain.Hom.operation (transportHom (curveBase X G) curveBase_exists_lift f a ≫
        ((curveTransport X G f).map φ).1)) :=
    h₁.trans ((congrArg (GlobalCut.lift _) h₂).trans (lift_lift _ _ _))
  have hr : cutAt a (c.lift f) = (cutAt ((curveTransport X G f).obj b) c).lift
      (GlobalChain.Hom.operation (φ.1 ≫ transportHom (curveBase X G) curveBase_exists_lift f b)) :=
    (cutAt_lift φ (c.lift f)).trans
      ((congrArg (GlobalCut.lift _) (cutAt_transportHom f c b)).trans (lift_lift _ _ _))
  refine (GlobalChain.cutMap_comp _ _ (congrArg Subtype.val hl).le _ _).symm.trans ?_
  exact (cutMap_eq_of_eq n _ (congrArg Subtype.val hr).le).trans
    (GlobalChain.cutMap_comp φ.1 _ _ _ _)

/-- The map to the bundle of the transport is over an isomorphism of algebras. -/
theorem isIso_transportCut (a : (curveFibre X G ρ).obj) : IsIso (transportCut f c a) :=
  isIso_of_isIso_map _ (by
    change IsIso ((curveBase X G).map (transportHom (curveBase X G) curveBase_exists_lift f a)).2
    exact isIso_of_eqToHom_map (e := transportObj_snd (curveBase X G) curveBase_exists_lift f a)
      (congrArg Prod.snd (map_transportHom (curveBase X G) curveBase_exists_lift f a)))

variable (L) in
/-- The comparison of forgetting roots and transport. -/
abbrev forgetCurveTransportIso :
    ((rootedCurveTransport L f).comp (forgetCurveRoots L σ)).toFunctor ≅
      ((forgetCurveRoots L ρ).comp (curveTransport X G f)).toFunctor :=
  fibreTransportIso (RootedGlobalChain.toChain L) (𝟭 _) rfl (rootedCurveBase_exists_lift L)
    (rootedCurveBase_existsUnique_factor L) curveBase_exists_lift curveBase_existsUnique_factor f

/-- The bundle at the cut under the comparison. -/
theorem transportRoot_point_comp (a : (rootedCurveFibre L ρ).obj) :
    (transportRoot f c a).point ≫
        (cutFunctor c).map (fibreTransportApp (RootedGlobalChain.toChain L) (𝟭 _) rfl
          (rootedCurveBase_exists_lift L) curveBase_exists_lift curveBase_existsUnique_factor f
          a).hom =
      transportCut f c ((forgetCurveRoots L ρ).obj a) := by
  let θ := (fibreTransportApp (RootedGlobalChain.toChain L) (𝟭 _) rfl
    (rootedCurveBase_exists_lift L) curveBase_exists_lift curveBase_existsUnique_factor f a).hom
  let l := transportHom (rootedCurveBase L) (rootedCurveBase_exists_lift L) f a
  have e : (RootedGlobalChain.toChain L).map l ≫ θ.1 = transportHom (curveBase X G)
      curveBase_exists_lift f ((forgetCurveRoots L ρ).obj a) :=
    (fibreTransportApp_spec (RootedGlobalChain.toChain L) (𝟭 _) rfl
      (rootedCurveBase_exists_lift L) curveBase_exists_lift curveBase_existsUnique_factor f a).2
  have h := (cutAt_rootedTransportHom f c a).trans
    ((congrArg (GlobalCut.lift _) (cutAt_lift θ c)).trans (lift_lift _ _ _))
  refine (congrArg (· ≫ _) (RootedGlobalChain.Hom.root_point l _)).trans ?_
  refine (GlobalChain.cutMap_comp l.chain θ.1 (congrArg Subtype.val h).le _ _).symm.trans ?_
  exact cutMap_eq_of_eq e _ _

/-- The prestack of chains over the source with a chain with roots over the target. -/
abbrev rootedTarget (L : StackLine (bunStack X G)) : ClassicalPrestack k :=
  ClassicalPrestack.fiberProduct (curveTransport X G f)
    ((forgetCurveRoots L σ).comp (BasedFunctor.id (curveFibre X G σ).toBasedCategory))

/-- The inverse of a vertical isomorphism is vertical. -/
theorem map_inv_eq_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a b : C}
    (e : a ≅ b) {h : F.obj a = F.obj b} (he : F.map e.hom = eqToHom h) :
    F.map e.inv = eqToHom h.symm := by
  rw [← cancel_epi (F.map e.hom), ← F.map_comp, e.hom_inv_id, F.map_id, he, eqToHom_trans,
    eqToHom_refl]

/-- The map of algebras of the inverse comparison. -/
theorem isHomLift_forgetCurveTransportIso_inv (a : (rootedCurveFibre L ρ).obj) :
    (curveFibre X G σ).p.IsHomLift (𝟙 ((curveFibre X G ρ).p.obj ((forgetCurveRoots L ρ).obj a)))
      ((forgetCurveTransportIso L f).inv.app a) :=
  IsHomLift.of_fac' _ _ _
    (BasedFunctor.w_obj (curveTransport X G f) ((forgetCurveRoots L ρ).obj a))
    (BasedFunctor.w_obj ((rootedCurveTransport L f).comp (forgetCurveRoots L σ)) a)
    ((map_inv_eq_eqToHom (curveFibre X G σ).p ((forgetCurveTransportIso L f).app a)
      (map_fibreTransportIso_hom (RootedGlobalChain.toChain L) (𝟭 _) rfl
        (rootedCurveBase_exists_lift L) (rootedCurveBase_existsUnique_factor L)
        curveBase_exists_lift curveBase_existsUnique_factor f a)).trans (by
      simp
      exact (eqToHom_trans _ _).symm))

/-- **A chain with roots gives its chain and its transport.** -/
def toRootedTarget :
    (rootedCurveFibre L ρ).toBasedCategory ⥤ᵇ (rootedTarget f L).toBasedCategory where
  obj a :=
    { fst := (forgetCurveRoots L ρ).obj a
      snd := (rootedCurveTransport L f).obj a
      iso := ((forgetCurveTransportIso L f).app a).symm
      isHomLift := isHomLift_forgetCurveTransportIso_inv f a }
  map φ :=
    { fst := (forgetCurveRoots L ρ).map φ
      snd := (rootedCurveTransport L f).map φ
      w := (forgetCurveTransportIso L f).inv.naturality φ }
  map_id a := ClassicalPrestack.FiberProductPoint.Hom.ext ((forgetCurveRoots L ρ).map_id a)
    ((rootedCurveTransport L f).map_id a)
  map_comp φ ψ := ClassicalPrestack.FiberProductPoint.Hom.ext
    ((forgetCurveRoots L ρ).map_comp φ ψ) ((rootedCurveTransport L f).map_comp φ ψ)
  w := rfl

/-- The bundle at the lift of the cut and that of the chain with roots at the cut. -/
def targetCut (y : (rootedTarget f L).obj) :
    (cutFunctor (c.lift f)).obj y.fst ⟶
      (cutFunctor c).obj ((forgetCurveRoots L σ).obj y.snd) :=
  transportCut f c y.fst ≫ (cutFunctor c).map y.iso.hom

/-- The bundles at the cuts are isomorphic. -/
theorem isIso_targetCut (y : (rootedTarget f L).obj) : IsIso (targetCut f c y) :=
  have := isIso_transportCut f c y.fst
  have : IsIso y.iso.hom := y.iso.isIso_hom
  inferInstanceAs (IsIso (transportCut f c y.fst ≫ (cutFunctor c).map y.iso.hom))

/-- The bundles at the cuts are natural. -/
theorem targetCut_naturality {y z : (rootedTarget f L).obj} (m : y ⟶ z) :
    (cutFunctor (c.lift f)).map m.fst ≫ targetCut f c z =
      targetCut f c y ≫ (cutFunctor c).map ((forgetCurveRoots L σ).map m.snd) := by
  have hw : (curveTransport X G f).map m.fst ≫ z.iso.hom =
      y.iso.hom ≫ (forgetCurveRoots L σ).map m.snd := m.w
  refine (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) (transportCut_naturality f c m.fst).symm).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (transportCut f c y.fst ≫ ·) ?_
  exact ((cutFunctor c).map_comp _ _).symm.trans
    ((congrArg (cutFunctor c).map hw).trans ((cutFunctor c).map_comp _ _))

/-- For a chain with roots the comparison of bundles is under that of roots. -/
theorem targetCut_toRootedTarget (a : (rootedCurveFibre L ρ).obj) :
    targetCut f c ((toRootedTarget f).obj a) = (transportRoot f c a).point := by
  refine (congrArg (· ≫ _) (transportRoot_point_comp f c a).symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _))
  exact ((cutFunctor c).map_comp _ _).symm.trans ((congrArg (cutFunctor c).map
    ((forgetCurveTransportIso L f).hom_inv_id_app a)).trans ((cutFunctor c).map_id _))

/-- The maps of roots to the transports are invertible. -/
theorem isIso_transportRoot (a : (rootedCurveFibre L ρ).obj) : IsIso (transportRoot f c a) := by
  refine isIso_of_isIso_map (Z := squareRootGerbe L) _ ?_
  change IsIso ((bunStack X G).p.map (transportRoot f c a).point)
  exact (congrArg (fun t => IsIso ((bunStack X G).p.map t)) (targetCut_toRootedTarget f c a)).mp
    (@Functor.map_isIso _ _ _ _ _ _ (bunStack X G).p _
      (isIso_targetCut f c ((toRootedTarget f).obj a)))

/-- The second components of two morphisms with the same first one have the same chain. -/
theorem forget_snd_eq {y z : (rootedTarget f L).obj} {m m' : y ⟶ z} (h : m.fst = m'.fst) :
    (forgetCurveRoots L σ).map m.snd = (forgetCurveRoots L σ).map m'.snd :=
  (cancel_epi y.iso.hom).1 (m.w.symm.trans ((congrArg
    (fun t => (curveTransport X G f).map t ≫ z.iso.hom) h).trans m'.w))

end LanglandsTheory.Hecke

end
