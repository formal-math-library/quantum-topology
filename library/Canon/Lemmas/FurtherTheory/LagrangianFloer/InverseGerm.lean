/-
Germs of inverse images of sheaves.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.PullbackCoherence
import Canon.Lemmas.FurtherTheory.LagrangianFloer.StalkFunctor

/-!
# Germs of inverse images of sheaves

A section of a sheaf near `i x` gives a germ at `x` of the inverse image along `i`.  On these germs
the map of inverse images along a commutative square is the map of sections.

## Main definitions

* `FurtherTheory.LagrangianFloer.inverseGerm`: the germ of the inverse image of a section.
* `FurtherTheory.LagrangianFloer.germsMap`: the map of germs given by a map out of an inverse image.

## Main results

* `FurtherTheory.LagrangianFloer.inverseGerm_germsMap`
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

section Sheaf

variable {k : Type} [Ring k] {U U' P P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P}
  {G : U' ⟶ U} {F F' : U.Sheaf (ModuleCat.{0} k)} {K : P.Sheaf (ModuleCat.{0} k)} {W : Opens U}
  {x : P}

/-- The adjunction between inverse and direct images of sheaves. -/
abbrev sheafAdjunction (k : Type) [Ring k] {U P : TopCat.{0}} (i : P ⟶ U) :=
  TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k) i

variable (i F) in
/-- The germ at `x` of the inverse image of a section. -/
def inverseGerm (hx : i x ∈ W) :
    F.obj.obj (op W) ⟶ ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj F).presheaf.stalk x :=
  F.presheaf.germ W (i x) hx ≫ pullbackStalkHom i F x

theorem exists_inverseGerm_eq
    (a : ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj F).presheaf.stalk x) :
    ∃ (W : Opens U) (hx : i x ∈ W) (σ : F.obj.obj (op W)), inverseGerm i F hx σ = a := by
  obtain ⟨b, rfl⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 (isIso_pullbackStalkHom i F x)).2 a
  obtain ⟨W, hx, σ, rfl⟩ := F.presheaf.exists_germ_eq b
  exact ⟨W, hx, σ, rfl⟩

theorem exists_map_eq_of_inverseGerm_eq {W' : Opens U} {hx : i x ∈ W} {hx' : i x ∈ W'}
    {σ : F.obj.obj (op W)} {σ' : F.obj.obj (op W')}
    (h : inverseGerm i F hx σ = inverseGerm i F hx' σ') :
    ∃ (V : Opens U) (_ : i x ∈ V) (e : V ⟶ W) (e' : V ⟶ W'),
      F.obj.map e.op σ = F.obj.map e'.op σ' := by
  have h' := ((ConcreteCategory.isIso_iff_bijective _).1 (isIso_pullbackStalkHom i F x)).1 h
  obtain ⟨V, hV, e, e', h''⟩ := F.presheaf.germ_eq (i x) hx hx' σ σ' h'
  exact ⟨V, hV, e, e', h''⟩

theorem inverseGerm_res {W' : Opens U} (e : W' ⟶ W) (hx : i x ∈ W') (σ : F.obj.obj (op W)) :
    inverseGerm i F hx (F.obj.map e.op σ) = inverseGerm i F (e.le hx) σ :=
  congrArg (pullbackStalkHom i F x) (F.presheaf.germ_res_apply e (i x) hx σ)

theorem map_inverseGerm (b : F ⟶ F') (hx : i x ∈ W) (σ : F.obj.obj (op W)) :
    (moduleStalk k x).map ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i).map b)
      (inverseGerm i F hx σ) = inverseGerm i F' hx (b.hom.app (op W) σ) :=
  (ConcreteCategory.congr_hom (pullbackStalkHom_naturality i b x)
    (F.presheaf.germ W (i x) hx σ)).trans (congrArg (pullbackStalkHom i F' x)
      (TopCat.Presheaf.stalkFunctor_map_germ_apply W (i x) hx b.hom σ))

/-- The germ at `x` of the section given by a map out of an inverse image. -/
def adjunctGerm (a : (TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj F ⟶ K) (hx : i x ∈ W) :
    F.obj.obj (op W) ⟶ K.presheaf.stalk x :=
  ((sheafAdjunction k i).homEquiv _ _ a).hom.app (op W) ≫ K.presheaf.germ ((Opens.map i).obj W) x hx

theorem adjunctGerm_pullbackCongr {j : P ⟶ U} (e : i = j)
    (a : (TopCat.Sheaf.pullback (ModuleCat.{0} k) j).obj F ⟶ K) (hx : i x ∈ W) (hx' : j x ∈ W) :
    adjunctGerm ((pullbackCongr k e).hom.app F ≫ a) hx = adjunctGerm a hx' := by
  subst e
  exact congrArg (fun b => adjunctGerm b hx) (Category.id_comp a)

theorem stalkTranspose_homEquiv (a : (TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj F ⟶ K)
    (x : P) : stalkTranspose i ((sheafAdjunction k i).homEquiv _ _ a).hom x =
      pullbackStalkHom i F x ≫ (moduleStalk k x).map a := by
  refine Eq.trans ?_ (stalkTranspose_comp _ _ x)
  refine congrArg (fun α => stalkTranspose i α x) ?_
  exact congrArg (·.hom) ((sheafAdjunction k i).homEquiv_unit _ _ a)

theorem inverseGerm_comp (a : (TopCat.Sheaf.pullback (ModuleCat.{0} k) i).obj F ⟶ K)
    (hx : i x ∈ W) : inverseGerm i F hx ≫ (moduleStalk k x).map a = adjunctGerm a hx :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (stalkTranspose_homEquiv a x).symm).trans
    (germ_stalkTranspose _ x W hx))

theorem inverseGerm_stalkTranspose_comp {K : P'.Sheaf (ModuleCat.{0} k)} {x : P'}
    (a : (TopCat.Sheaf.pullback (ModuleCat.{0} k) (j ≫ i)).obj F ⟶ K) (hx : i (j x) ∈ W) :
    inverseGerm i F hx ≫ stalkTranspose j ((sheafAdjunction k j).homEquiv _ _
      ((sheafPullbackComp k j i).hom.app F ≫ a)).hom x = adjunctGerm a hx := by
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (inverseGerm_comp
    ((sheafAdjunction k j).homEquiv _ _ ((sheafPullbackComp k j i).hom.app F ≫ a)) hx)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (TopCat.Presheaf.stalkPushforward_germ
        (ModuleCat.{0} k) j K.presheaf ((Opens.map i).obj W) x hx)).trans ?_)))
  exact congrArg (fun b => b.hom.app (op W) ≫
    K.presheaf.germ ((Opens.map j).obj ((Opens.map i).obj W)) x hx)
      (homEquiv_sheafPullbackComp_hom_comp k j i a)

/-- On germs, the map of inverse images along a square is the map of sections. -/
theorem inverseGerm_stalkTranspose (h : j ≫ i = i' ≫ G) {F' : U'.Sheaf (ModuleCat.{0} k)}
    (c : F ⟶ (TopCat.Sheaf.pushforward _ G).obj F') {x : P'} (hx : i (j x) ∈ W)
    (hx' : G (i' x) ∈ W) :
    inverseGerm i F hx ≫ stalkTranspose j ((sheafAdjunction k j).homEquiv _ _
        ((squareIso k h).hom.app F ≫ (TopCat.Sheaf.pullback (ModuleCat.{0} k) i').map
          (((sheafAdjunction k G).homEquiv _ _).symm c))).hom x =
      c.hom.app (op W) ≫ inverseGerm i' F' (W := (Opens.map G).obj W) hx' := by
  let z := ((sheafAdjunction k G).homEquiv F F').symm c
  let y := (sheafPullbackComp k i' G).inv.app F ≫
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) i').map z
  have h₁ : (squareIso k h).hom.app F ≫ (TopCat.Sheaf.pullback (ModuleCat.{0} k) i').map z =
      (sheafPullbackComp k j i).hom.app F ≫ (pullbackCongr k h).hom.app F ≫ y := by
    simp [y]
  have h₂ : (sheafPullbackComp k i' G).hom.app F ≫ y =
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) i').map z := Iso.hom_inv_id_app_assoc _ _ _
  have h₃ : stalkTranspose i' ((sheafAdjunction k i').homEquiv _ _
      ((TopCat.Sheaf.pullback (ModuleCat.{0} k) i').map z)).hom x =
        (moduleStalk k (i' x)).map z ≫ pullbackStalkHom i' F' x :=
    (stalkTranspose_homEquiv _ x).trans (pullbackStalkHom_naturality i' z x)
  have h₄ : adjunctGerm z hx' = c.hom.app (op W) ≫ F'.presheaf.germ ((Opens.map G).obj W) _ hx' :=
    congrArg (fun b => b.hom.app (op W) ≫ F'.presheaf.germ ((Opens.map G).obj W) _ hx')
      (((sheafAdjunction k G).homEquiv F F').apply_symm_apply c)
  refine (congrArg (fun b => inverseGerm i F hx ≫
    stalkTranspose j ((sheafAdjunction k j).homEquiv _ _ b).hom x) h₁).trans ?_
  refine (inverseGerm_stalkTranspose_comp _ hx).trans
    ((adjunctGerm_pullbackCongr h y hx hx').trans ?_)
  refine (inverseGerm_stalkTranspose_comp y hx').symm.trans ((congrArg (fun b =>
    inverseGerm G F hx' ≫ stalkTranspose i' ((sheafAdjunction k i').homEquiv _ _ b).hom x) h₂).trans
      ((congrArg (_ ≫ ·) h₃).trans ?_))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((inverseGerm_comp z hx').trans
    h₄)).trans (Category.assoc _ _ _))

end Sheaf

variable {k : Type} [CommRing k] {U U' P P' : TopCat.{0}} {j : P' ⟶ P} {B C : SheafComplex k P}
  {B' C' : SheafComplex k P'}

/-- The map of germs given by a map out of an inverse image. -/
def germsMap (a : inverseImage k j C ⟶ C') (x : P') :
    (stalkFunctor k (j x)).obj C ⟶ (stalkFunctor k x).obj C' :=
  (stalkImageIso k j x).inv.app C ≫ (stalkFunctor k x).map a

theorem quasiIso_stalkFunctor_map (b : B ⟶ C) [QuasiIso b] (x : P) :
    QuasiIso ((stalkFunctor k x).map b) := inferInstance

/-- On germs a quasi-isomorphism is one. -/
theorem quasiIso_germsMap {a : inverseImage k j C ⟶ C'} (_ : QuasiIso a) (x : P') :
    QuasiIso (germsMap a x) :=
  quasiIso_comp ((stalkImageIso k j x).inv.app C) ((stalkFunctor k x).map a)
    (hφ' := quasiIso_stalkFunctor_map a x)

theorem map_germsMap (b : B ⟶ C) (a : inverseImage k j C ⟶ C') (x : P') :
    (stalkFunctor k (j x)).map b ≫ germsMap a x =
      germsMap ((inverseImageFunctor k j).map b ≫ a) x :=
  ((stalkImageIso k j x).inv.naturality_assoc b _).trans
    (congrArg (_ ≫ ·) ((stalkFunctor k x).map_comp _ _).symm)

theorem germsMap_map (a : inverseImage k j C ⟶ C') (b : C' ⟶ B') (x : P') :
    germsMap a x ≫ (stalkFunctor k x).map b = germsMap (a ≫ b) x :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((stalkFunctor k x).map_comp _ _).symm)

/-- **On germs of sections, the map of inverse images along a square is the map of sections.** -/
theorem inverseGerm_germsMap {i : P ⟶ U} {i' : P' ⟶ U'} {G : U' ⟶ U} (h : j ≫ i = i' ≫ G)
    {C : SheafComplex k U} {C' : SheafComplex k U'} (c : C ⟶ (directImageFunctor k G).obj C')
    (n : ℤ) {W : Opens U} {x : P'} (hx : i (j x) ∈ W) (hx' : G (i' x) ∈ W) :
    inverseGerm i (C.X n) hx ≫ (germsMap (restrictHom k h c) x).f n =
      (c.f n).hom.app (op W) ≫ inverseGerm i' (C'.X n) (W := (Opens.map G).obj W) hx' :=
  (congrArg (inverseGerm i (C.X n) hx ≫ ·) (stalkTranspose_homEquiv _ x).symm).trans
    (inverseGerm_stalkTranspose h (c.f n) hx hx')

end FurtherTheory.LagrangianFloer

end
