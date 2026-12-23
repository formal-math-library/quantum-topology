/-
The cone of the constants in the cochains of the fibres of a map.
-/
import Canon.Lemmas.Bordism.ComponentRestriction
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.ConeClasses
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Quadratic.ConeConnecting
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Split.PieceSheaves
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FibreGerms

/-!
# Constants and classes of fibres

Let `g : Y → X` be continuous, and suppose that the parts of `Y` over small neighbourhoods of `x`
have the cohomology of a sphere.  Then the germs at `x` of the cone of the constants in the direct
image of the cochains of `Y` have cohomology of rank one, in the degree of the sphere.

## Main definitions

* `FurtherTheory.LagrangianFloer.constantsCone k g x`: the germs of the cone.

## Main results

* `FurtherTheory.LagrangianFloer.bijective_smul_coneClass`: the class of a generator is a basis.
* `FurtherTheory.LagrangianFloer.isZero_homology_constantsCone`: the other degrees.
-/

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology TopCat.Sheaf.Microlocal
  FarTopology.CochainSheaf FarTopology.SkeinFloer

noncomputable section

namespace FurtherTheory.LagrangianFloer

/-- A map from an object in degree zero to the image of a complex. -/
theorem single_comp_map_mkHomFromSingle {A B : Type*} [Category A] [Category B] [Preadditive A]
    [Preadditive B] [HasZeroObject A] [HasZeroObject B] (F : A ⥤ B) [F.Additive] {S : B} {T : A}
    (u : S ⟶ F.obj T) {K : CochainComplex A ℤ} (φ : T ⟶ K.X 0)
    (hφ : ∀ j, (ComplexShape.up ℤ).Rel 0 j → φ ≫ K.d 0 j = 0) :
    (((HomologicalComplex.single _ (.up ℤ) 0).map u ≫
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app T) ≫
        (F.mapHomologicalComplex (.up ℤ)).map (HomologicalComplex.mkHomFromSingle φ hφ)).f 0 =
      (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) S).hom ≫ u ≫ F.map φ := by
  have key {P Q : B} {R : A} (a : P ≅ F.obj T) (b : R ≅ T) (e : Q ⟶ S) :
      ((e ≫ u ≫ a.inv) ≫ a.hom ≫ F.map b.inv) ≫ F.map (b.hom ≫ φ) = e ≫ u ≫ F.map φ := by
    simp only [F.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← F.map_comp_assoc, Iso.inv_hom_id, F.map_id, Category.id_comp]
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f, HomologicalComplex.mkHomFromSingle_f]
  exact key _ _ _

section PointClasses

variable {k : Type} [CommRing k] {Z : Type} [TopologicalSpace Z] {n : ℕ}

/-- In degree zero the classes of a point are the constants. -/
theorem mem_pointClasses_zero_iff (c : singularCohomologyB k Z k 0) :
    c ∈ pointClasses k Z 0 ↔ ∃ a : k, Submodule.Quotient.mk (constantCocycle k Z a) = c := by
  constructor
  · rintro ⟨b, rfl⟩
    let e := singularCohomologyZeroEquivOfPathConnected k PUnit.{1} k
    have h : Submodule.Quotient.mk (constantCocycle k PUnit.{1} (e b)) = b := e.injective
      (singularCohomologyZeroEquivOfPathConnected_mk (constantCocycle k PUnit.{1} (e b)) PUnit.unit)
    exact ⟨e b, congrArg (singularCohomologyB.map k k 0 (ContinuousMap.const Z PUnit.unit)) h⟩
  · rintro ⟨a, rfl⟩
    exact ⟨Submodule.Quotient.mk (constantCocycle k PUnit.{1} a), rfl⟩

/-- In the other degrees there are none. -/
theorem pointClasses_eq_bot (hn : n ≠ 0) : pointClasses k Z n = ⊥ := by
  have := subsingleton_singularCohomology_of_subsingleton k PUnit.{1} k hn
  exact LinearMap.range_eq_bot.2 (LinearMap.ext fun c =>
    (congrArg _ (Subsingleton.elim c 0)).trans (map_zero _))

end PointClasses

variable (k : Type) [CommRing k] {X Y : TopCat.{0}} (g : Y ⟶ X)

theorem constantsToCochains_f_zero : (constantsToCochains k g).f 0 =
    (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) (unitSheaf k X)).hom ≫
      unitSheafMap k g ≫
        (TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).map (constantSheafHom k Y) :=
  single_comp_map_mkHomFromSingle (K := cochainComplex k Y)
    (TopCat.Sheaf.pushforward (ModuleCat.{0} k) g) (unitSheafMap k g) _ _

/-- Constants as sections of the constant sheaf. -/
def constantSection (V : Opens X) (c : k) : (unitSheaf k X).obj.obj (op V) :=
  (toSheafify (Opens.grothendieckTopology X) (constantPresheaf k X)).app (op V) c

variable {k} in
theorem constantsToCochains_constantSection (V : Opens X) (c : k) :
    (unitSheafMap k g ≫ (TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).map
      (constantSheafHom k Y)).hom.app (op V) (constantSection k V c) =
        toSection k ((Opens.map g).obj V) (constantCocycle k ((Opens.map g).obj V) c).1 := by
  have h₁ : (unitSheafMap k g).hom.app (op V) (constantSection k V c) =
      constantSection k ((Opens.map g).obj V) c :=
    ConcreteCategory.congr_hom (congrArg (fun a => a.app (op V))
      (toSheafify_sheafifyLift (Opens.grothendieckTopology X) (constantPresheafMap k g ≫
        Functor.whiskerLeft (Opens.map g).op (toSheafify _ (constantPresheaf k Y)))
        ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).obj (unitSheaf k Y)).property)) c
  have h₂ : (constantSheafHom k Y).hom.app (op ((Opens.map g).obj V)) (constantSection k _ c) =
      toSection k ((Opens.map g).obj V) (constantCocycle k ((Opens.map g).obj V) c).1 :=
    (ConcreteCategory.congr_hom (congrArg (fun a => a.app (op ((Opens.map g).obj V)))
      (CategoryTheory.toSheafify_naturality (Opens.grothendieckTopology Y)
        (constantPresheafHom k Y))) c).symm
  exact (congrArg _ h₁).trans h₂

section Germs

variable (x : X)

/-- The germs of the constants. -/
abbrev constantGerms : CochainComplex (ModuleCat.{0} k) ℤ :=
  ((moduleStalk k x).mapHomologicalComplex (.up ℤ)).obj
    ((CochainComplex.singleFunctor _ 0).obj (unitSheaf k X))

/-- The constants as germs of cochains of the fibres. -/
abbrev constantsToGerms : constantGerms k x ⟶ fibreGerms k g x :=
  ((moduleStalk k x).mapHomologicalComplex (.up ℤ)).map (constantsToCochains k g)

/-- The germ of a constant. -/
def constantGerm : ModuleCat.of k k ⟶ (constantGerms k x).X 0 :=
  (toSheafify (Opens.grothendieckTopology X) (constantPresheaf k X)).app (op ⊤) ≫
    (unitSheaf k X).presheaf.germ ⊤ x trivial ≫ (moduleStalk k x).map
      (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) (unitSheaf k X)).inv

theorem constantGerm_comp_d : constantGerm k x ≫ (constantGerms k x).d 0 (0 + 1) = 0 := by
  have : (constantGerms k x).d 0 (0 + 1) = 0 := (moduleStalk k x).map_zero _ _
  rw [this, comp_zero]

/-- The class of the germ of a constant. -/
def constantClass : ModuleCat.of k k ⟶ (constantGerms k x).homology 0 :=
  (constantGerms k x).liftCycles (constantGerm k x) _ (CochainComplex.next _ _)
    (constantGerm_comp_d k x) ≫ (constantGerms k x).homologyπ 0

theorem iCycles_constantGerm (c : k) : (constantGerms k x).iCycles 0
    ((constantGerms k x).liftCycles (constantGerm k x) _ (CochainComplex.next _ _)
      (constantGerm_comp_d k x) c) = constantGerm k x c :=
  ConcreteCategory.congr_hom ((constantGerms k x).liftCycles_i (constantGerm k x) _
    (CochainComplex.next _ _) (constantGerm_comp_d k x)) c

theorem constantGerm_bijective : Function.Bijective (constantGerm k x) := by
  have h (c : k) : constantGerm k x c = (moduleStalk k x).map
      (HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) (unitSheaf k X)).inv
        (c • (unitSheaf k X).presheaf.germ ⊤ x trivial (rankOneSection k X)) := by
    refine congrArg _ (Eq.trans (congrArg _ ?_)
      (map_smul ((unitSheaf k X).presheaf.germ ⊤ x trivial).hom c _))
    exact (congrArg _ (mul_one c).symm).trans (map_smul ((toSheafify (Opens.grothendieckTopology X)
      (constantPresheaf k X)).app (op ⊤)).hom c (1 : k))
  rw [show ⇑(constantGerm k x) = _ from funext h]
  exact ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).comp
    (bijective_smul_germ_rankOneSection (R := k) x)

theorem constantClass_bijective : Function.Bijective (constantClass k x) := by
  refine ⟨(injective_iff_map_eq_zero (constantClass k x).hom).2 fun c hc => ?_, fun a => ?_⟩
  · obtain ⟨y, hy⟩ := (homologyπ_eq_zero_iff rfl _).1 hc
    have h : (constantGerms k x).d (0 - 1) 0 = 0 := (moduleStalk k x).map_zero _ _
    rw [h] at hy
    exact (constantGerm_bijective k x).1
      ((iCycles_constantGerm k x c).symm.trans
        (hy.symm.trans (map_zero (constantGerm k x).hom).symm))
  · obtain ⟨z, rfl⟩ := homologyπ_surjective a
    obtain ⟨c, hc⟩ := (constantGerm_bijective k x).2 ((constantGerms k x).iCycles 0 z)
    exact ⟨c, congrArg ((constantGerms k x).homologyπ 0)
      (iCycles_injective ((iCycles_constantGerm k x c).trans hc))⟩

/-- The constants have no other cohomology. -/
theorem subsingleton_homology_constantGerms {i : ℤ} (hi : i ≠ 0) :
    Subsingleton ((constantGerms k x).homology i) :=
  ModuleCat.subsingleton_of_isZero (ShortComplex.isZero_homology_of_isZero_X₂ _
    ((moduleStalk k x).map_isZero (isZero_single_X hi)))

/-- The class of a constant is the germ of the class of a constant. -/
theorem homologyMap_constantClass (c : k) :
    HomologicalComplex.homologyMap (constantsToGerms k g x) 0 (constantClass k x c) =
      classGerm k g 0 (V := ⊤) (x := x) trivial
        (Submodule.Quotient.mk (constantCocycle k ((Opens.map g).obj ⊤) c)) := by
  refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (constantsToGerms k g x) 0) _).trans (congrArg ((fibreGerms k g x).homologyπ 0)
      (iCycles_injective ?_))
  refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (constantsToGerms k g x) 0) _).trans (Eq.trans ?_ (iCycles_cycleGerm (V := ⊤) trivial _).symm)
  refine (congrArg ((constantsToGerms k g x).f 0) (iCycles_constantGerm k x c)).trans ?_
  let e := HomologicalComplex.singleObjXSelf (.up ℤ) (0 : ℤ) (unitSheaf k X)
  have h : e.inv ≫ (constantsToCochains k g).f 0 = unitSheafMap k g ≫
      (TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).map (constantSheafHom k Y) :=
    (congrArg (e.inv ≫ ·) (constantsToCochains_f_zero k g)).trans (Iso.inv_hom_id_assoc e _)
  refine (ConcreteCategory.congr_hom (((moduleStalk k x).map_comp _ _).symm.trans
    (congrArg (moduleStalk k x).map h)) _).trans ?_
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x trivial _
    (constantSection k ⊤ c)).trans ?_
  exact congrArg _ (constantsToCochains_constantSection g ⊤ c)

/-- The germs of the cone of the constants in the cochains. -/
abbrev constantsCone : CochainComplex (ModuleCat.{0} k) ℤ :=
  CochainComplex.mappingCone (constantsToGerms k g x)

end Germs

variable {k g} {x : X} {n : ℕ} {V : Opens X} (hV : x ∈ V)

variable (k g n) in
/-- The class in the cone given by a cohomology class over an open set. -/
def coneClass :
    singularCohomologyB k ((Opens.map g).obj V) k n →ₗ[k] (constantsCone k g x).homology n :=
  (HomologicalComplex.homologyMap
    (CochainComplex.mappingCone.inr (constantsToGerms k g x)) n).hom.comp (classGerm k g n hV)

theorem coneClass_res {W : Opens X} (h : W ≤ V) (hW : x ∈ W)
    (c : singularCohomologyB k ((Opens.map g).obj V) k n) :
    coneClass k g n hW (classRes h c) = coneClass k g n hV c :=
  congrArg _ (classGerm_res hV h hW c)

/-- The classes of a point are zero in the cone. -/
theorem coneClass_eq_zero_of_mem {c : singularCohomologyB k ((Opens.map g).obj V) k n}
    (h : c ∈ pointClasses k ((Opens.map g).obj V) n) : coneClass k g n hV c = 0 := by
  refine (homologyMap_coneInr_eq_zero_iff _ _ _).2 ?_
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨c, rfl⟩ := (mem_pointClasses_zero_iff _).1 h
    exact ⟨constantClass k x c, (homologyMap_constantClass k g x c).trans
      (classGerm_res (V := ⊤) trivial le_top hV _).symm⟩
  · rw [pointClasses_eq_bot hn, Submodule.mem_bot] at h
    exact ⟨0, (map_zero _).trans (by rw [h, map_zero])⟩

/-- The germs of cochains have no cohomology in negative degrees. -/
theorem isZero_homology_fibreGerms_of_neg {i : ℤ} (hi : i < 0) :
    IsZero ((fibreGerms k g x).homology i) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    ((moduleStalk k x).map_isZero ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) g).map_isZero
      (isZero_cochainComplex_X k Y hi)))

variable [T2Space Y] (hY : ∀ V : Opens Y, ParacompactSpace V)
include hY

/-- If a class is zero in the cone, then over a smaller open set it is the class of a point. -/
theorem exists_mem_of_coneClass_eq_zero {c : singularCohomologyB k ((Opens.map g).obj V) k n}
    (h : coneClass k g n hV c = 0) : ∃ (W : Opens X) (h : W ≤ V), x ∈ W ∧
      classRes h c ∈ pointClasses k ((Opens.map g).obj W) n := by
  obtain ⟨a, ha⟩ := (homologyMap_coneInr_eq_zero_iff _ _ _).1 h
  suffices H : ∃ p ∈ pointClasses k ((Opens.map g).obj V) n, classGerm k g n hV (c - p) = 0 by
    obtain ⟨p, hp, e⟩ := H
    obtain ⟨W, h, hW, e⟩ := (classGerm_eq_zero_iff hV hY _).1 e
    exact ⟨W, h, hW, sub_eq_zero.1 ((map_sub _ c p).symm.trans e) ▸ map_mem_pointClasses _ hp⟩
  rcases eq_or_ne n 0 with rfl | hn
  · obtain ⟨b, rfl⟩ := (constantClass_bijective k x).2 a
    exact ⟨_, (mem_pointClasses_zero_iff _).2 ⟨b, rfl⟩, (map_sub (classGerm k g 0 hV) c _).trans
      (sub_eq_zero.2 (ha.symm.trans ((homologyMap_constantClass k g x b).trans
        (classGerm_res (V := ⊤) trivial le_top hV _).symm)))⟩
  · have := subsingleton_homology_constantGerms k x (Int.natCast_ne_zero.2 hn)
    exact ⟨0, zero_mem _, by
      rw [sub_zero]
      exact ha.symm.trans ((congrArg _ (Subsingleton.elim a 0)).trans (map_zero _))⟩

/-- Every class of the cone comes from a class over an open set. -/
theorem exists_coneClass_eq (a : (constantsCone k g x).homology n) :
    ∃ (V : Opens X) (hV : x ∈ V) (c : singularCohomologyB k ((Opens.map g).obj V) k n),
      coneClass k g n hV c = a := by
  have : Subsingleton ((constantGerms k x).homology ((n : ℤ) + 1)) :=
    subsingleton_homology_constantGerms k x (by omega)
  obtain ⟨b, rfl⟩ := surjective_homologyMap_coneInr (constantsToGerms k g x) n
    (Function.injective_of_subsingleton _) a
  obtain ⟨V, hV, c, rfl⟩ := exists_classGerm_eq hY b
  exact ⟨V, hV, c, rfl⟩

/-- If no fibre near `x` is empty, then the cone has no cohomology in negative degrees. -/
theorem isZero_homology_constantsCone_of_neg
    (hx : ∀ V : Opens X, x ∈ V → Nonempty ((Opens.map g).obj V)) {i : ℤ} (hi : i < 0) :
    IsZero ((constantsCone k g x).homology i) := by
  have h₀ : Subsingleton ((fibreGerms k g x).homology i) :=
    ModuleCat.subsingleton_of_isZero (isZero_homology_fibreGerms_of_neg hi)
  have h₁ : Function.Injective
      (HomologicalComplex.homologyMap (constantsToGerms k g x) (i + 1)) := by
    rcases eq_or_ne (i + 1) 0 with h | h
    · rw [h, injective_iff_map_eq_zero]
      intro a ha
      obtain ⟨c, rfl⟩ := (constantClass_bijective k x).2 a
      obtain ⟨W, h, hW, e⟩ := (classGerm_eq_zero_iff (V := ⊤) trivial hY _).1
        ((homologyMap_constantClass k g x c).symm.trans ha)
      have := hx W hW
      obtain rfl : c = 0 := mk_constantCocycle_injective (R := k) (X := (Opens.map g).obj W) e
      exact map_zero _
    · have := subsingleton_homology_constantGerms k x h
      exact Function.injective_of_subsingleton _
  have := (surjective_homologyMap_coneInr (constantsToGerms k g x) i h₁).subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- If the fibres near `x` are empty, then the cone has the cohomology of the constants, in degree
minus one. -/
theorem homology_constantsCone_of_isEmpty (hx : x ∈ V) (hV : IsEmpty ((Opens.map g).obj V)) :
    Nonempty ((constantsCone k g x).homology (-1) ≃ₗ[k] k) ∧
      ∀ i ≠ -1, IsZero ((constantsCone k g x).homology i) := by
  have h₀ (i : ℤ) : IsZero ((fibreGerms k g x).homology i) := by
    rcases lt_or_ge i 0 with h | h
    · exact isZero_homology_fibreGerms_of_neg h
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
      refine @ModuleCat.isZero_of_subsingleton k _ _ (subsingleton_of_forall_eq 0 fun a => ?_)
      obtain ⟨W, hW, c, rfl⟩ := exists_classGerm_eq hY a
      have : IsEmpty ((Opens.map g).obj (W ⊓ V)) := ⟨fun y => hV.false ⟨y.1, y.2.2⟩⟩
      have : Subsingleton (singularCohomologyB k ((Opens.map g).obj (W ⊓ V)) k n) :=
        singularCohomologyB.subsingleton_of_isEmpty k k n
      rw [← classGerm_res hW inf_le_left ⟨hW, hx⟩, Subsingleton.elim (classRes _ c) 0, map_zero]
  have h₁ (i : ℤ) : Nonempty ((constantsCone k g x).homology i ≃ₗ[k]
      (constantGerms k x).homology (i + 1)) :=
    have := isIso_coneHomologyConnecting (constantsToGerms k g x) i (i + 1) rfl (h₀ _) (h₀ _)
    ⟨(asIso (coneHomologyConnecting (constantsToGerms k g x) i (i + 1) rfl)).toLinearEquiv⟩
  refine ⟨?_, fun i hi => ?_⟩
  · obtain ⟨e⟩ := h₁ (-1)
    exact ⟨e.trans (LinearEquiv.ofBijective _ (constantClass_bijective k x)).symm⟩
  · have := subsingleton_homology_constantGerms k x (show i + 1 ≠ 0 by omega)
    obtain ⟨e⟩ := h₁ i
    have := e.toEquiv.subsingleton
    exact ModuleCat.isZero_of_subsingleton _

section Sphere

variable {m : ℕ} {γ : singularCohomologyB k ((Opens.map g).obj V) k m}
  (H : ∀ W : Opens X, x ∈ W → ∃ (W' : Opens X) (h : W' ≤ V), W' ≤ W ∧ x ∈ W' ∧
    Nonempty ((Opens.map g).obj W') ∧ IsReducedGenerator k (classRes h γ) ∧
      ∀ j ≠ m, pointClasses k ((Opens.map g).obj W') j = ⊤)
include H

/-- **If a class generates the reduced cohomology of all small fibres, then it generates the
cohomology of the cone.** -/
theorem bijective_smul_coneClass : Function.Bijective fun r : k => r • coneClass k g m hV γ := by
  refine ⟨fun r r' e => ?_, fun a => ?_⟩
  · have e' : coneClass k g m hV (r • γ - r' • γ) = 0 := by
      rw [map_sub, map_smul, map_smul]
      exact sub_eq_zero.2 e
    obtain ⟨W, h, hW, e'⟩ := exists_mem_of_coneClass_eq_zero hV hY e'
    obtain ⟨W', h', hW', -, -, hγ, -⟩ := H W hW
    refine (hγ (r • classRes h' γ)).unique (by rw [sub_self]; exact zero_mem _) ?_
    have e := map_mem_pointClasses (incl ((Opens.map g).map (homOfLE hW')).le) e'
    rw [singularCohomologyB.map_map, map_sub, map_smul, map_smul] at e
    exact e
  · obtain ⟨W, hW, c, rfl⟩ := exists_coneClass_eq hY a
    obtain ⟨W', h, hW', hx, -, hγ, -⟩ := H W hW
    obtain ⟨r, hr, -⟩ := hγ (classRes hW' c)
    have e := coneClass_eq_zero_of_mem hx hr
    rw [map_sub, map_smul, coneClass_res hW, coneClass_res hV, sub_eq_zero] at e
    exact ⟨r, e.symm⟩

/-- In the other degrees the cone has no cohomology. -/
theorem isZero_homology_constantsCone {i : ℤ} (hi : i ≠ m) :
    IsZero ((constantsCone k g x).homology i) := by
  rcases lt_or_ge i 0 with h | h
  · refine isZero_homology_constantsCone_of_neg hY (fun W hW => ?_) h
    obtain ⟨W', -, h, -, ⟨y⟩, -⟩ := H W hW
    exact ⟨⟨y.1, h y.2⟩⟩
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    refine @ModuleCat.isZero_of_subsingleton k _ _ (subsingleton_of_forall_eq 0 fun a => ?_)
    obtain ⟨W, hW, c, rfl⟩ := exists_coneClass_eq hY a
    obtain ⟨W', h, hW', hx, -, -, e⟩ := H W hW
    rw [← coneClass_res hW hW' hx]
    exact coneClass_eq_zero_of_mem hx (e n (by simpa using hi) ▸ Submodule.mem_top)

end Sphere

end FurtherTheory.LagrangianFloer

end
