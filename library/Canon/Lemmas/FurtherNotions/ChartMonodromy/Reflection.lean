/-
A reflection changes the sign of vanishing cycles.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ComposePullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemComp
import Canon.Lemmas.FurtherTheory.LagrangianFloer.OddFunctionSheaf
import Canon.Lemmas.FurtherTheory.LagrangianFloer.TrivialCover
import Canon.Lemmas.FurtherTheory.LagrangianFloer.VanishingSign
import Canon.Lemmas.FurtherNotions.ChartMonodromy.FiniteVanishing
import Mathlib.Topology.LocalAtTarget

/-!
# Reflections and vanishing cycles

An involution whose quotient is a function without critical points changes the sign of vanishing
cycles.
-/

noncomputable section

namespace FurtherNotions.ChartMonodromy

/-!
### Maps of vanishing cycles are additive in the coefficients

#### Main results

* `FurtherNotions.ChartMonodromy.Q_map_vanishingCyclesMap_add`
-/

section MapSum

open CategoryTheory Limits TopologicalSpace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

/-- The sum of two maps of mapping cones. -/
theorem mappingConeMap_add {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]
    {K L K' L' : CochainComplex C ℤ} (φ : K ⟶ L) (φ' : K' ⟶ L') {a a' : K ⟶ K'} {b b' : L ⟶ L'}
    (h : φ ≫ b = a ≫ φ') (h' : φ ≫ b' = a' ≫ φ') (h'' : φ ≫ (b + b') = (a + a') ≫ φ') :
    CochainComplex.mappingCone.map φ φ' (a + a') (b + b') h'' =
      CochainComplex.mappingCone.map φ φ' a b h + CochainComplex.mappingCone.map φ φ' a' b' h' := by
  ext n
  simp [CochainComplex.mappingCone.ext_from_iff φ (n + 1) n rfl, CochainComplex.mappingCone.map]

variable {k : Type} [CommRing k] {U U' P P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P}
  {G : U' ⟶ U} (h : j ≫ i = i' ≫ G) {f : U → ℂ} {f' : U' → ℂ} {l : C(expCover f', ℂ)}
  (hl : ∀ y, Complex.exp (l y) = f (G y.1.1)) {C : SheafComplex k U} {C' : SheafComplex k U'}

/-- The map of cones given by two sums. -/
theorem restrictCone_add {D : SheafComplex k U} {a : C ⟶ D} {D' : SheafComplex k U'} {a' : C' ⟶ D'}
    {s s' : C ⟶ (directImageFunctor k G).obj C'} {t t' : D ⟶ (directImageFunctor k G).obj D'}
    (w : a ≫ t = s ≫ (directImageFunctor k G).map a')
    (w' : a ≫ t' = s' ≫ (directImageFunctor k G).map a')
    (w'' : a ≫ (t + t') = (s + s') ≫ (directImageFunctor k G).map a') :
    restrictCone h (s + s') (t + t') w'' = restrictCone h s t w + restrictCone h s' t' w' := by
  simp only [restrictCone, restrictHom_add]
  exact (congrArg (_ ≫ ·) (mappingConeMap_add _ _ _ _ _)).trans (Preadditive.comp_add _ _ _ _ _ _)

/-- **The map of vanishing cycles given by a sum** is the sum, in the derived category. -/
theorem Q_map_vanishingCyclesMap_add (c c' : C ⟶ (directImageFunctor k G).obj C') :
    DerivedCategory.Q.map (vanishingCyclesMap k h hl (c + c')) =
      DerivedCategory.Q.map (vanishingCyclesMap k h hl c) +
        DerivedCategory.Q.map (vanishingCyclesMap k h hl c') := by
  obtain ⟨e, he⟩ := exists_resolution_map k hl c
  obtain ⟨e', he'⟩ := exists_resolution_map k hl c'
  have he'' : (toCoverDirectImage k f).app C ≫ (coverHom hl e + coverHom hl e') =
      (c + c') ≫ (directImageFunctor k G).map ((toCoverDirectImage k f').app C') :=
    (Preadditive.comp_add _ _ _ _ _ _).trans ((congrArg₂ (· + ·) he he').trans
      (Preadditive.add_comp _ _ _ _ _ _).symm)
  refine (Q_map_vanishingCyclesMap_eq h hl (c + c') (e := e + e') he'').trans ?_
  exact (congrArg DerivedCategory.Q.map (restrictCone_add h he he' he'')).trans
    (DerivedCategory.Q.map_add.trans (congrArg₂ (· + ·) (Q_map_vanishingCyclesMap_eq h hl c he).symm
      (Q_map_vanishingCyclesMap_eq h hl c' he').symm))

/-- The map of vanishing cycles given by a composite with a map of coefficients on the base. -/
theorem Q_map_vanishingCyclesMap_comp_left {B : SheafComplex k U} (a : B ⟶ C)
    (c : C ⟶ (directImageFunctor k G).obj C') :
    DerivedCategory.Q.map (vanishingCyclesMap k h hl (a ≫ c)) =
      DerivedCategory.Q.map ((inverseImageFunctor k j).map ((vanishingCycleFunctor k f i).map a)) ≫
        DerivedCategory.Q.map (vanishingCyclesMap k h hl c) := by
  obtain ⟨e, he⟩ := exists_resolution_map k hl c
  let b := (resolution k _).map ((inverseImageFunctor k (expProjection f)).map a)
  have hb : (toCoverDirectImage k f).app B ≫ (directImageFunctor k (expProjection f)).map b =
      a ≫ (toCoverDirectImage k f).app C := ((toCoverDirectImage k f).naturality a).symm
  have w : (toCoverDirectImage k f).app B ≫ coverHom hl (b ≫ e) =
      (a ≫ c) ≫ (directImageFunctor k G).map ((toCoverDirectImage k f').app C') :=
    (congrArg (_ ≫ ·) (map_comp_coverHom hl b e).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ coverHom hl e) hb).trans ((Category.assoc _ _ _).trans
        ((congrArg (a ≫ ·) he).trans (Category.assoc _ _ _).symm))))
  have e₁ : (vanishingCycleFunctor k f i).map a =
      imageConeMap i a ((directImageFunctor k (expProjection f)).map b) hb := rfl
  have e₂ := imageConeMap_comp_restrictCone h hb he w rfl (map_comp_coverHom hl b e)
  refine (Q_map_vanishingCyclesMap_eq h hl (a ≫ c) w).trans ((congrArg DerivedCategory.Q.map
    e₂.symm).trans ((DerivedCategory.Q.map_comp _ _).trans ?_))
  exact congrArg₂ (· ≫ ·) (congrArg (fun x => DerivedCategory.Q.map ((inverseImageFunctor k j).map
    x)) e₁.symm) (Q_map_vanishingCyclesMap_eq h hl c he).symm

end MapSum

/-!
### The trace of functions along the quotient by an involution

Let `G : U' → U` be the quotient by an involution `σ`.  The sum of a locally constant function and
its image under `σ` comes from `U`.  So the sum of the identity and of `σ` on the direct image of
the constant sheaf of `U'` factors through the constant sheaf of `U`.

#### Main results

* `FurtherNotions.ChartMonodromy.IsFold.exists_trace`
-/

section FoldTrace

open CategoryTheory Limits TopologicalSpace Opposite FurtherTheory.LagrangianFloer

variable {k : Type} [CommRing k] {U U' : Type} [TopologicalSpace U] [TopologicalSpace U']

/-- The quotient of a space by an involution. -/
structure IsFold (G : C(U', U)) (σ : C(U', U')) : Prop where
  apply_apply : ∀ v, σ (σ v) = v
  map_apply : ∀ v, G (σ v) = G v
  eq_or_eq : ∀ v w, G v = G w → v = w ∨ v = σ w
  isOpenMap : IsOpenMap G
  surjective : Function.Surjective G

namespace IsFold

variable {G : C(U', U)} {σ : C(U', U')} (h : IsFold G σ)
include h

variable (k) in
/-- The sum of the values of a function on the fibres of the quotient. -/
def fibreSum {V : Set U} (t : (Prod.fst : U' × Bool → U') ⁻¹' (G ⁻¹' V) → k)
    (y : (Prod.fst : U × Bool → U) ⁻¹' V) : k :=
  have hw : G (h.surjective y.1.1).choose ∈ V := (h.surjective y.1.1).choose_spec.symm ▸ y.2
  t ⟨((h.surjective y.1.1).choose, y.1.2), hw⟩ +
    t ⟨(σ (h.surjective y.1.1).choose, y.1.2), show G (σ _) ∈ V from (h.map_apply _).symm ▸ hw⟩

/-- The sum over the fibre of `G v` is the sum of the values at `v` and at its image under the
involution. -/
theorem fibreSum_apply {V : Set U} (t : (Prod.fst : U' × Bool → U') ⁻¹' (G ⁻¹' V) → k) (v : U')
    (b : Bool) (hv : G v ∈ V) : h.fibreSum k t ⟨(G v, b), hv⟩ =
      t ⟨(v, b), hv⟩ + t ⟨(σ v, b), show G (σ v) ∈ V from (h.map_apply v).symm ▸ hv⟩ := by
  have hw := (h.surjective (G v)).choose_spec
  rw [fibreSum]
  generalize_proofs h₁ h₂ h₃ h₄
  generalize h₁.choose = w at *
  rcases h.eq_or_eq w v hw with rfl | rfl
  · rfl
  · refine (add_comm _ _).trans (congrArg (· + _) (congrArg t (Subtype.ext (Prod.ext ?_ rfl))))
    exact h.apply_apply v

/-- The sum of a locally constant function over the fibres is locally constant. -/
theorem isLocallyConstant_fibreSum {V : Set U}
    {t : (Prod.fst : U' × Bool → U') ⁻¹' (G ⁻¹' V) → k} (ht : IsLocallyConstant t) :
    IsLocallyConstant (h.fibreSum k t) := by
  let A : Set (U × Bool) := Prod.fst ⁻¹' V
  let m := A.restrictPreimage (Prod.map G (id : Bool → Bool))
  have hm : IsOpenMap m := IsOpenMap.restrictPreimage (h.isOpenMap.prodMap IsOpenMap.id) A
  let s : (Prod.fst : U' × Bool → U') ⁻¹' (G ⁻¹' V) → (Prod.fst : U' × Bool → U') ⁻¹' (G ⁻¹' V) :=
    fun y => ⟨(σ y.1.1, y.1.2), show G (σ y.1.1) ∈ V from (h.map_apply _).symm ▸ y.2⟩
  have hs : Continuous s := by fun_prop
  have hr : IsLocallyConstant fun y => t y + t (s y) := ht.add (ht.comp_continuous hs)
  intro S
  convert hm _ (hr S) using 1
  ext y
  constructor
  · intro hy
    obtain ⟨⟨u, b⟩, hu⟩ := y
    obtain ⟨v, rfl⟩ := h.surjective u
    exact ⟨⟨(v, b), hu⟩, (h.fibreSum_apply t v b hu).subst (motive := (· ∈ S)) hy, rfl⟩
  · rintro ⟨⟨⟨v, b⟩, hv⟩, hS, rfl⟩
    exact show _ ∈ S from (h.fibreSum_apply t v b hv).symm ▸ hS

/-- The sum of an odd function over the fibres is odd. -/
theorem fibreSum_mem {V : Set U} {t : (Prod.fst : U' × Bool → U') ⁻¹' (G ⁻¹' V) → k}
    (ht : t ∈ oddFunctions k (isDoubleCovering_fst U') (G ⁻¹' V)) :
    h.fibreSum k t ∈ oddFunctions k (isDoubleCovering_fst U) V := by
  refine ⟨h.isLocallyConstant_fibreSum ht.1, fun ⟨u, b⟩ hu hu' => ?_⟩
  obtain ⟨v, rfl⟩ := h.surjective u
  have hb (w : U') (hw : G w ∈ V) : t ⟨(w, !b), hw⟩ = -t ⟨(w, b), hw⟩ := by
    have e := sheetSwap_fst (w, b)
    exact (congrArg t (Subtype.ext e.symm)).trans (ht.2 (w, b) hw (by rw [e]; exact hw))
  refine (congrArg (h.fibreSum k t) (Subtype.ext (sheetSwap_fst (G v, b)) :
    _ = (⟨(G v, !b), hu⟩ : (Prod.fst : U × Bool → U) ⁻¹' V))).trans ?_
  refine (h.fibreSum_apply t v (!b) hu).trans (Eq.trans ?_
    (congrArg Neg.neg (h.fibreSum_apply t v b hu).symm))
  rw [hb v hu, hb (σ v) _, neg_add]

variable (k) in
/-- The sums over the fibres, as a map of presheaves. -/
def fibreSumMap : (Opens.map (TopCat.ofHom G)).op ⋙
    oddFunctionPresheaf k (isDoubleCovering_fst U') ⟶
      oddFunctionPresheaf k (isDoubleCovering_fst U) where
  app V := ModuleCat.ofHom
    { toFun t := ⟨h.fibreSum k t.1, h.fibreSum_mem t.2⟩
      map_add' t t' := Subtype.ext (funext fun _ => add_add_add_comm _ _ _ _)
      map_smul' c t := Subtype.ext (funext fun _ => (mul_add _ _ _).symm) }

end IsFold

section Complex

variable {Q' : Type} [TopologicalSpace Q'] {p' : Q' → U'} (hp' : IsDoubleCovering p') (G : C(U', U))

/-- Maps from the direct image of a local system are equal if they agree on odd functions. -/
theorem directImage_localSystem_hom_ext {D : SheafComplex k (TopCat.of U)}
    {a b : (directImageFunctor k (TopCat.ofHom G)).obj (localSystem k hp') ⟶ D}
    (h : ∀ (V : Opens (TopCat.of U)) (s : oddFunctions k hp' (G ⁻¹' V)),
      (a.f 0).hom.app (op V) (localSection k hp' ((Opens.map (TopCat.ofHom G)).obj V) s) =
        (b.f 0).hom.app (op V) (localSection k hp' ((Opens.map (TopCat.ofHom G)).obj V) s)) :
    a = b := by
  refine HomologicalComplex.hom_ext _ _ fun n => ?_
  by_cases hn : n = 0
  · subst hn
    refine ObjectProperty.hom_ext _ ?_
    ext V x
    obtain ⟨s, rfl⟩ := (bijective_localSection k hp' ((Opens.map (TopCat.ofHom G)).obj V.unop)).2 x
    exact h V.unop s
  · exact ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) (TopCat.ofHom G)).map_isZero
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 _ n hn)).eq_of_src _ _

/-- The value in degree zero of a map from an image of an object as a map of complexes. -/
theorem map_singleObjXSelf_inv_comp {C D : Type*} [Category C] [Preadditive C] [HasZeroObject C]
    [Category D] [Preadditive D] [HasZeroObject D] (F : C ⥤ D) [F.PreservesZeroMorphisms] {A : D}
    {B : C} (x : F.obj B ⟶ A) :
    F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv ≫
        ((HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app B ≫
          (HomologicalComplex.single D (ComplexShape.up ℤ) 0).map x).f 0 =
      x ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv := by
  have h {X Y Z W : D} (e : X ≅ Y) (f : Z ≅ Y) (y : Y ⟶ W) :
      e.inv ≫ (e.hom ≫ f.inv) ≫ f.hom ≫ y = y := by simp
  rw [HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  exact h (F.mapIso (HomologicalComplex.singleObjXSelf _ 0 B)) _ _

end Complex

namespace IsFold

variable {G : C(U', U)} {σ : C(U', U')} (h : IsFold G σ)

variable (k) in
/-- The sums over the fibres, as a map of complexes of sheaves. -/
theorem exists_trace : ∃ τ : (directImageFunctor k (TopCat.ofHom G)).obj
      (localSystem k (isDoubleCovering_fst U')) ⟶ localSystem k (isDoubleCovering_fst U),
    ∀ (V : Opens (TopCat.of U)) (t : oddFunctions k (isDoubleCovering_fst U') (G ⁻¹' V)),
      (τ.f 0).hom.app (op V) (localSection k (isDoubleCovering_fst U')
        ((Opens.map (TopCat.ofHom G)).obj V) t) =
          localSection k (isDoubleCovering_fst U) V ((h.fibreSumMap k).app (op V) t) := by
  let F := TopCat.Sheaf.pushforward (ModuleCat.{0} k) (TopCat.ofHom G)
  let S' := (presheafToSheaf (Opens.grothendieckTopology (TopCat.of U')) (ModuleCat.{0} k)).obj
    (oddFunctionPresheaf k (isDoubleCovering_fst U'))
  let S := (presheafToSheaf (Opens.grothendieckTopology (TopCat.of U)) (ModuleCat.{0} k)).obj
    (oddFunctionPresheaf k (isDoubleCovering_fst U))
  let e := toSheafify (Opens.grothendieckTopology (TopCat.of U'))
    (oddFunctionPresheaf k (isDoubleCovering_fst U'))
  have he : IsIso e := CategoryTheory.isIso_toSheafify _ (isSheaf_oddFunctionPresheaf k _)
  let x : F.obj S' ⟶ S := ⟨Functor.whiskerLeft (Opens.map (TopCat.ofHom G)).op (inv e) ≫
    h.fibreSumMap k ≫ toSheafify _ _⟩
  refine ⟨(HomologicalComplex.singleMapHomologicalComplex F _ 0).hom.app S' ≫
    (CochainComplex.singleFunctor _ 0).map x, fun V t => ?_⟩
  have h₁ := map_singleObjXSelf_inv_comp F x
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun a => a.hom) h₁) (op V))
    (e.app (op ((Opens.map (TopCat.ofHom G)).obj V)) t)).trans ?_
  have h₂ : (inv e).app (op ((Opens.map (TopCat.ofHom G)).obj V))
      (e.app (op ((Opens.map (TopCat.ofHom G)).obj V)) t) = t :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.hom_inv_id e)
      (op ((Opens.map (TopCat.ofHom G)).obj V))) t
  exact congrArg (fun t => (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 S).inv.hom.app
    (op V) ((toSheafify _ (oddFunctionPresheaf k (isDoubleCovering_fst U))).app (op V)
      ((h.fibreSumMap k).app (op V) t))) h₂

end IsFold

end FoldTrace

/-!
### A reflection changes the sign of vanishing cycles

#### Main results

* `FurtherNotions.ChartMonodromy.IsFold.Q_map_vanishingCyclesMap`
-/

section Reflection

open CategoryTheory Limits TopologicalSpace Opposite FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {k : Type} [CommRing k]

section Congr

variable {X X' : TopCat.{0}} {G G' : X' ⟶ X} (e : G = G') (D : SheafComplex k X')

variable (k) in
/-- Direct images along equal maps. -/
abbrev directImageCongr : (directImageFunctor k G).obj D ⟶ (directImageFunctor k G').obj D :=
  eqToHom (by rw [e])

/-- The map between the direct images along two equal maps acts on sections as the restriction along
the equality of the preimages. -/
theorem directImageCongr_f_app (n : ℤ) (V : Opens X)
    (s : (D.X n).obj.obj (op ((Opens.map G).obj V))) :
    ((directImageCongr k e D).f n).hom.app (op V) s =
      (D.X n).obj.map (eqToHom (by rw [e]) : (Opens.map G').obj V ⟶ (Opens.map G).obj V).op s := by
  subst e
  simp
  rfl

/-- Equal maps of spaces induce the same map of vanishing cycles. -/
theorem vanishingCyclesMap_congr {P P' : TopCat.{0}} {i : P ⟶ X} {i' : P' ⟶ X'} {j : P' ⟶ P}
    (h : j ≫ i = i' ≫ G) (h' : j ≫ i = i' ≫ G') {f : X → ℂ} {f' : X' → ℂ} {l : C(expCover f', ℂ)}
    (hl : ∀ y, Complex.exp (l y) = f (G y.1.1)) (hl' : ∀ y, Complex.exp (l y) = f (G' y.1.1))
    {C : SheafComplex k X} {C' : SheafComplex k X'} (c : C ⟶ (directImageFunctor k G).obj C') :
    vanishingCyclesMap k h hl c = vanishingCyclesMap k h' hl' (c ≫ directImageCongr k e C') := by
  subst e
  exact congrArg (vanishingCyclesMap k h hl) (Category.comp_id c).symm

end Congr

namespace IsFold

variable {U U' : Type} [TopologicalSpace U] [TopologicalSpace U'] {G : C(U', U)} {σ : C(U', U')}
  (h : IsFold G σ)

/-- The map of trivial double covers over a map of spaces. -/
abbrev trivialMap (G : C(U', U)) : C(U' × Bool, U × Bool) :=
  G.prodMap (.id Bool)

/-- A point of the trivial double cover is determined by its base point and its image. -/
theorem eq_of_trivialMap_eq (y z : U' × Bool) (h : y.1 = z.1)
    (h' : trivialMap G y = trivialMap G z) : y = z :=
  Prod.ext h (Prod.ext_iff.1 h').2

variable (k) in
/-- The map of the local systems of the trivial double covers. -/
abbrev trivialSystemMap (G : C(U', U)) : localSystem k (isDoubleCovering_fst U) ⟶
    (directImageFunctor k (TopCat.ofHom G)).obj (localSystem k (isDoubleCovering_fst U')) :=
  localSystemMap k (isDoubleCovering_fst U) (isDoubleCovering_fst U') G (trivialMap G)
    (fun _ => rfl) eq_of_trivialMap_eq

include h in
/-- The involution followed by the quotient map is the quotient map. -/
theorem ofHom_comp_ofHom : TopCat.ofHom σ ≫ TopCat.ofHom G = TopCat.ofHom G :=
  TopCat.hom_ext (ContinuousMap.ext h.map_apply)

/-- The sum of the identity and the reflection factors through the local system of the quotient. -/
theorem exists_comp_eq_add : ∃ τ : (directImageFunctor k (TopCat.ofHom G)).obj
      (localSystem k (isDoubleCovering_fst U')) ⟶ localSystem k (isDoubleCovering_fst U),
    τ ≫ trivialSystemMap k G = 𝟙 _ + (directImageFunctor k (TopCat.ofHom G)).map
      (trivialSystemMap k σ) ≫ directImageCongr k h.ofHom_comp_ofHom _ := by
  obtain ⟨τ, hτ⟩ := h.exists_trace k
  refine ⟨τ, directImage_localSystem_hom_ext _ _ fun V t => ?_⟩
  refine (congrArg (((trivialSystemMap k G).f 0).hom.app (op V)) (hτ V t)).trans ?_
  refine (localSystemMap_localSection _ _ _ _ _ _ V _).trans ?_
  let W := (Opens.map (TopCat.ofHom G)).obj V
  let i : W ⟶ (Opens.map (TopCat.ofHom σ)).obj W := eqToHom (by
    rw [← Opens.map_comp_obj, h.ofHom_comp_ofHom])
  let t' := (oddFunctionPresheaf k (isDoubleCovering_fst U')).map i.op
    ((oddFunctionPresheafMap k _ (isDoubleCovering_fst U') σ (trivialMap σ) (fun _ => rfl)
      eq_of_trivialMap_eq).app (op W) t)
  have e₁ : ((directImageCongr k h.ofHom_comp_ofHom _).f 0).hom.app (op V)
      (((trivialSystemMap k σ).f 0).hom.app (op W) (localSection k _ W t)) =
        localSection k (isDoubleCovering_fst U') W t' := by
    refine (congrArg _ (localSystemMap_localSection _ _ _ _ _ _ W t)).trans ?_
    exact (directImageCongr_f_app h.ofHom_comp_ofHom _ 0 V _).trans (map_localSection k _ i _)
  refine Eq.trans ?_ (congrArg (localSection k (isDoubleCovering_fst U') W t + ·) e₁.symm)
  refine Eq.trans (congrArg _ (Subtype.ext (funext fun y => ?_)))
    (map_add (localSection k _ W) t t')
  exact h.fibreSum_apply t.1 y.1.1 y.1.2 y.2

/-- The identity induces the identity on the direct image of the local system of the trivial double
cover. -/
theorem map_trivialSystemMap_id : (directImageFunctor k (TopCat.ofHom G)).map
    (trivialSystemMap k (.id U')) = 𝟙 _ := by
  refine directImage_localSystem_hom_ext _ _ fun V t => ?_
  exact localSystemMap_localSection _ _ _ _ _ _ ((Opens.map (TopCat.ofHom G)).obj V) t

variable {P : TopCat.{0}} (i' : P ⟶ TopCat.of U') {f : U → ℂ} {f' : U' → ℂ}
  (hf : ∀ u, f' u = f (G u))
  (hz : IsZero (DerivedCategory.Q.obj ((vanishingCycleFunctor k f (i' ≫ TopCat.ofHom G)).obj
    (localSystem k (isDoubleCovering_fst U)))))

include hz in
/-- The sum of the identity and the reflection is zero on vanishing cycles. -/
theorem Q_map_vanishingCyclesMap_comp_eq_zero
    (τ : (directImageFunctor k (TopCat.ofHom G)).obj
      (localSystem k (isDoubleCovering_fst U')) ⟶ localSystem k (isDoubleCovering_fst U))
    {j : P ⟶ P} (hj : j ≫ i' ≫ TopCat.ofHom G = i' ≫ TopCat.ofHom G) :
    DerivedCategory.Q.map (vanishingCyclesMap k hj (exp_coverLog hf) (τ ≫ trivialSystemMap k G)) =
      0 := by
  let F := TopCat.Sheaf.pullback (ModuleCat.{0} k) j
  have h₀ : IsZero (DerivedCategory.Q.obj ((inverseImageFunctor k j).obj
      ((vanishingCycleFunctor k f (i' ≫ TopCat.ofHom G)).obj
        (localSystem k (isDoubleCovering_fst U))))) :=
    (F.mapDerivedCategory.map_isZero hz).of_iso (F.mapDerivedCategoryFactors.app _).symm
  refine (Q_map_vanishingCyclesMap_comp_left hj (exp_coverLog hf) τ (trivialSystemMap k G)).trans ?_
  exact (congrArg (· ≫ _) (h₀.eq_of_tgt _ 0)).trans zero_comp

include h hz in
/-- **A reflection changes the sign of vanishing cycles**, if the function comes from the quotient
and has no vanishing cycles there. -/
theorem Q_map_vanishingCyclesMap [T2Space U'] (hG : IsClosedMap G) (hi : ∀ x, σ (i' x) = i' x)
    (h₁ : 𝟙 P ≫ i' = i' ≫ TopCat.ofHom σ) (h₂ : 𝟙 P ≫ i' = i' ≫ TopCat.ofHom (.id U')) :
    DerivedCategory.Q.map (vanishingCyclesMap k (f := f') h₁
        (exp_coverLog fun v => (hf v).trans ((congrArg f (h.map_apply v).symm).trans (hf _).symm))
          (trivialSystemMap k σ)) =
      -DerivedCategory.Q.map (vanishingCyclesMap k (f := f') h₂ (exp_coverLog fun _ => rfl)
        (trivialSystemMap k (.id U'))) := by
  let g := TopCat.ofHom G
  have h₀ : 𝟙 P ≫ i' ≫ g = i' ≫ g := rfl
  let D := localSystem k (isDoubleCovering_fst U')
  have hA : QuasiIso
      (vanishingCyclesMap k h₀ (exp_coverLog hf) (𝟙 ((directImageFunctor k g).obj D))) := by
    refine quasiIso_vanishingCyclesMap_id hG h₀ (fun x v hv => ?_) hf (fun u => ?_) D
    · exact (h.eq_or_eq _ _ hv).elim id fun h' => h'.trans (hi x)
    · obtain ⟨w, rfl⟩ := h.surjective u
      exact (Set.toFinite {w, σ w}).subset fun v hv => h.eq_or_eq v w hv
  have hfσ (v : U') : f' v = f' (σ v) :=
    (hf v).trans ((congrArg f (h.map_apply v).symm).trans (hf _).symm)
  have h₃ : (𝟙 P ≫ 𝟙 P) ≫ i' ≫ g = i' ≫ g := rfl
  have h₄ : (𝟙 P ≫ 𝟙 P) ≫ i' ≫ g = i' ≫ TopCat.ofHom σ ≫ g :=
    congrArg (i' ≫ ·) h.ofHom_comp_ofHom.symm
  have e₁ := Q_map_vanishingCyclesMap_comp h₀ h₁ h₄ (exp_coverLog hf) (exp_coverLog hfσ)
    (exp_coverLog (G := TopCat.ofHom σ ≫ g) fun v => (hfσ v).trans (hf _)) (fun _ => rfl)
    (𝟙 ((directImageFunctor k g).obj D)) (trivialSystemMap k σ)
  have e₂ := Q_map_vanishingCyclesMap_comp h₀ h₂ h₃ (exp_coverLog hf) (exp_coverLog fun _ => rfl)
    (exp_coverLog (G := TopCat.ofHom (.id U') ≫ g) hf) (fun _ => rfl)
    (𝟙 ((directImageFunctor k g).obj D)) (trivialSystemMap k (.id U'))
  let V (c : (directImageFunctor k g).obj D ⟶ (directImageFunctor k g).obj D) :=
    DerivedCategory.Q.map (vanishingCyclesMap k h₃ (exp_coverLog hf) c)
  let s := (directImageFunctor k g).map (trivialSystemMap k σ) ≫
    directImageCongr k h.ofHom_comp_ofHom D
  have e₃ := congrArg (fun c => DerivedCategory.Q.map (vanishingCyclesMap k
    (G := TopCat.ofHom σ ≫ g) h₄ (exp_coverLog fun v => (hfσ v).trans (hf _)) c))
      (Category.id_comp ((directImageFunctor k g).map (trivialSystemMap k σ))) |>.trans
        (congrArg DerivedCategory.Q.map (vanishingCyclesMap_congr h.ofHom_comp_ofHom h₄ h₃ _
          (exp_coverLog hf) _))
  have e₄ := congrArg V ((Category.id_comp _).trans (map_trivialSystemMap_id (k := k) (G := G)))
  have h0 : V (𝟙 _) + V s = 0 := by
    obtain ⟨τ, hτ⟩ := h.exists_comp_eq_add (k := k)
    exact (Q_map_vanishingCyclesMap_add h₃ (exp_coverLog hf) _ _).symm.trans
      ((congrArg V hτ.symm).trans (Q_map_vanishingCyclesMap_comp_eq_zero i' hf hz τ h₃))
  have hE : IsIso (DerivedCategory.Q.map ((inverseImageFunctor k (𝟙 P)).map
    (vanishingCyclesMap k h₀ (exp_coverLog hf) (𝟙 ((directImageFunctor k g).obj D))))) :=
    inferInstance
  refine (@cancel_epi _ _ _ _ _ _ (@IsIso.epi_of_iso _ _ _ _ _ hE) _ _).1 ?_
  refine (e₁.trans (congrArg (_ ≫ ·) (e₃.trans (eq_neg_of_add_eq_zero_right h0)))).trans ?_
  refine (Preadditive.comp_neg _ _).trans (Eq.trans ?_ (Preadditive.comp_neg _ _).symm)
  exact congrArg Neg.neg (e₂.trans (congrArg (_ ≫ ·) e₄)).symm

end IsFold

end Reflection

end FurtherNotions.ChartMonodromy

end
