/-
Nearby cycles as the direct image of the constant sheaf of a fibre.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ReducedGerms
import Canon.Lemmas.FurtherTheory.LagrangianFloer.StalkFunctor
import Canon.Lemmas.MicrolocalSheaf.Derived.BaseChange

/-!
# Nearby cycles as a direct image

Let `f : U → ℂ` be continuous with cover by logarithms `Ũ → U`, let `r : F → D` be continuous and
let `P` be a space over `U` and over `D`.  Suppose that a map `G` to `F` from a part `Z` of `Ũ` is a
homotopy equivalence from the logarithms near `i p` to the part of `F` near `u p`, for all points
`p` of `P`.  Then the nearby cycles of `f` on `P` are the inverse image of the derived direct image
`Rr_* k`.

## Main definitions

* `FurtherNotions.VanishingExt.cochainPullback k m`: pullback of sheaves of singular cochains.
* `FurtherNotions.VanishingExt.IsHomotopyEquivNear w x'`: a map over two spaces is a homotopy
  equivalence near a point.
* `FurtherNotions.VanishingExt.fibrePullbackIso k w`: direct images that agree near every point have the
  same inverse image.
* `FurtherNotions.VanishingExt.directImageConstantIso`: `Rr_* k` by singular cochains.
* `FurtherNotions.VanishingExt.nearbyCyclesIso`: nearby cycles as a direct image.

## Main results

* `FurtherNotions.VanishingExt.quasiIso_germPullback`: pullback along a homotopy equivalence near a
  point is a quasi-isomorphism on germs of cochains.
-/

open CategoryTheory Limits TopologicalSpace Opposite AlgebraicTopology TopCat.Sheaf.Microlocal
open FurtherTheory.LagrangianFloer FarTopology.CochainSheaf

noncomputable section

namespace FurtherNotions.VanishingExt

/-! ### Pullback of sheaves of singular cochains

A continuous map `m : Z → Y` pulls back singular cochains, so it gives a map from the complex of
sheaves of cochains of `Y` to the direct image of that of `Z`.  Let `g' : Z → X'` and `g : Y → X`
be maps with `g ∘ m = G ∘ g'`, as in the square

```
Z --m--> Y
|        |
g'       g
v        v
X' -G--> X
```

If `m` is a homotopy equivalence between the parts of `Z` and of `Y` over small neighbourhoods of a
point `x'` and of `G x'`, up to smaller neighbourhoods, then the pull back of cochains is a
quasi-isomorphism on the germs of the direct images. -/

section Cochains

variable (k : Type) [CommRing k] {X X' Y Z : TopCat.{0}}

section Pullback

variable (m : Z ⟶ Y)

/-- Pull back of cochains of degree `n`, on presheaves. -/
def cochainPresheafMap (n : ℕ) : cochainPresheaf k Y n ⟶
    (TopCat.Presheaf.pushforward (ModuleCat.{0} k) m).obj (cochainPresheaf k Z n) where
  app V := ModuleCat.ofHom (singularCochainMap k k n (m.hom.restrictPreimage (V.unop : Set Y)))
  naturality V W i := ModuleCat.hom_ext ((singularCochainMap_comp k k n (incl i.unop.le)
    (m.hom.restrictPreimage (W.unop : Set Y))).symm.trans (singularCochainMap_comp k k n
      (m.hom.restrictPreimage (V.unop : Set Y)) (incl ((Opens.map m).map i.unop).le)))

/-- Pull back of cochains of degree `n`, on sheaves. -/
def cochainSheafMap (n : ℕ) : cochainSheaf k Y n ⟶
    (TopCat.Sheaf.pushforward (ModuleCat.{0} k) m).obj (cochainSheaf k Z n) :=
  ⟨sheafifyLift (Opens.grothendieckTopology Y) (cochainPresheafMap k m n ≫
    Functor.whiskerLeft (Opens.map m).op (toSheafify _ (cochainPresheaf k Z n)))
      ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) m).obj (cochainSheaf k Z n)).property⟩

/-- The map of sheaves is induced by that of presheaves. -/
theorem toSheafify_comp_cochainSheafMap (n : ℕ) :
    toSheafify _ (cochainPresheaf k Y n) ≫ (cochainSheafMap k m n).hom = cochainPresheafMap k m n ≫
      Functor.whiskerLeft (Opens.map m).op (toSheafify _ (cochainPresheaf k Z n)) :=
  toSheafify_sheafifyLift ..

variable {k m} in
/-- The pull back of the section given by a cochain. -/
theorem cochainSheafMap_toSection {n : ℕ} (V : Opens Y) (φ : singularCochain V k n) :
    (cochainSheafMap k m n).hom.app (op V) (toSection k V φ) = toSection k ((Opens.map m).obj V)
      (singularCochainMap k k n (m.hom.restrictPreimage (V : Set Y)) φ) :=
  ConcreteCategory.congr_hom
    (congrArg (fun a => a.app (op V)) (toSheafify_comp_cochainSheafMap k m n)) φ

variable {k} in
/-- The coboundary of the section given by a cochain. -/
theorem cochainSheafD_toSection {n : ℕ} (V : Opens Y) (φ : singularCochain V k n) :
    (cochainSheafD k Y n).hom.app (op V) (toSection k V φ) =
      toSection k V (singularCoboundary k V k n φ) :=
  (ConcreteCategory.congr_hom (congrArg (fun a => a.app (op V))
    (toSheafify_naturality (Opens.grothendieckTopology Y) (cochainPresheafD k Y n))) φ).symm

/-- Pull back of cochains commutes with the coboundary. -/
theorem cochainSheafMap_comp_map (n : ℕ) : cochainSheafMap k m n ≫
    (TopCat.Sheaf.pushforward (ModuleCat.{0} k) m).map (cochainSheafD k Z n) =
      cochainSheafD k Y n ≫ cochainSheafMap k m (n + 1) := by
  refine Sheaf.hom_ext (sheafify_hom_ext _ _ _
    ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) m).obj (cochainSheaf k Z (n + 1))).property ?_)
  ext V φ
  refine (congrArg ((cochainSheafD k Z n).hom.app (op ((Opens.map m).obj V.unop)))
    (cochainSheafMap_toSection V.unop φ)).trans ((cochainSheafD_toSection _ _).trans ?_)
  refine Eq.trans ?_ (congrArg ((cochainSheafMap k m (n + 1)).hom.app V)
    (cochainSheafD_toSection V.unop φ)).symm
  refine Eq.trans ?_ (cochainSheafMap_toSection V.unop _).symm
  exact congrArg _ (singularCochainMap_singularCoboundary k k n
    (m.hom.restrictPreimage (V.unop : Set Y)) φ).symm

/-- Pull back of cochains in degree `i`. -/
def cochainTermMap (i : ℤ) : cochainTerm k Y i ⟶
    (TopCat.Sheaf.pushforward (ModuleCat.{0} k) m).obj (cochainTerm k Z i) :=
  match i with
  | Int.ofNat n => cochainSheafMap k m n
  | Int.negSucc _ => 0

/-- **Pull back of singular cochains**, as a map of complexes of sheaves. -/
def cochainPullback : cochainComplex k Y ⟶ (directImageFunctor k m).obj (cochainComplex k Z) where
  f i := cochainTermMap k m i
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    match i with
    | Int.ofNat n =>
      have h := cochainSheafMap_comp_map k m n
      rw [← cochainComplex_d, ← cochainComplex_d] at h
      exact h
    | Int.negSucc n => exact (isZero_cochainComplex_X k Y (Int.negSucc_lt_zero n)).eq_of_src _ _

variable {k m} in
/-- The map of complexes on the section given by a cochain. -/
theorem sectionsMap_cochainPullback {n : ℕ} (V : Opens Y) (φ : singularCochain V k n) :
    TopCat.SheafComplex.sectionsMap (cochainPullback k m) n V (toSection k V φ) =
      toSection k ((Opens.map m).obj V)
        (singularCochainMap k k n (m.hom.restrictPreimage (V : Set Y)) φ) :=
  cochainSheafMap_toSection V φ

end Pullback

section Germs

variable {k} {g : Y ⟶ X} {G : X' ⟶ X} {g' : Z ⟶ X'} {m : Z ⟶ Y} (w : g' ≫ G = m ≫ g)

/-- The map `m` over an open subset. -/
def squareRestrict (V : Opens X) :
    C((Opens.map g').obj ((Opens.map G).obj V), (Opens.map g).obj V) :=
  ⟨fun z => ⟨m z.1, comap_comap_le w V z.2⟩, by fun_prop⟩

variable (k) in
/-- Pull back of cochains on the germs of direct images. -/
abbrev germPullback (x' : X') : fibreGerms k g (G x') ⟶ fibreGerms k g' x' :=
  stalkComparison G (squareMap w (cochainPullback k m)) x'

/-- Pull back of the germ of a cocycle. -/
theorem germPullback_cocycleGerm {x' : X'} {n : ℕ} {V : Opens X} (hV : G x' ∈ V)
    (φ : singularCocyclesB k ((Opens.map g).obj V) k n) :
    (germPullback k w x').f n (cocycleGerm k g n hV φ) =
      cocycleGerm k g' n (V := (Opens.map G).obj V) hV
        (singularCocycleMap k k n (squareRestrict w V) φ) := by
  refine (stalkComparison_germ hV _).trans (congrArg _ ?_)
  refine (sectionsMap_squareMap w _ _ _ _).trans ?_
  refine (congrArg (TopCat.SheafComplex.res (cochainComplex k Z) (comap_comap_le w V))
    (sectionsMap_cochainPullback ((Opens.map g).obj V) φ.1)).trans ?_
  exact (toSection_cochainRes (comap_comap_le w V) _).symm

/-- **Pull back of cochains on classes.** -/
theorem homologyMap_germPullback {x' : X'} {n : ℕ} {V : Opens X} (hV : G x' ∈ V)
    (c : singularCohomologyB k ((Opens.map g).obj V) k n) :
    HomologicalComplex.homologyMap (germPullback k w x') n (classGerm k g n hV c) =
      classGerm k g' n (V := (Opens.map G).obj V) hV
        (singularCohomologyB.map k k n (squareRestrict w V) c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine (ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (germPullback k w x') n) _).trans (congrArg ((fibreGerms k g' x').homologyπ n)
      (iCycles_injective ?_))
  refine (ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (germPullback k w x') n) _).trans (Eq.trans ?_ (iCycles_cycleGerm (g := g')
      (V := (Opens.map G).obj V) hV _).symm)
  exact (congrArg ((germPullback k w x').f n) (iCycles_cycleGerm hV φ)).trans
    (germPullback_cocycleGerm w hV φ)

variable (g') in
/-- The inclusion of the part of `Z` over a smaller open subset. -/
abbrev partIncl {W W' : Opens X'} (h : W ≤ W') : C((Opens.map g').obj W, (Opens.map g').obj W') :=
  incl ((Opens.map g').map (homOfLE h)).le

/-- The map `m` is a homotopy equivalence near `x'`: over small open subsets `V` it has a section
`σ`, and `σ ∘ m` is homotopic to the inclusion of a smaller part of `Z`. -/
def IsHomotopyEquivNear (x' : X') : Prop :=
  ∀ W' : Opens X', x' ∈ W' → ∃ (V : Opens X) (W : Opens X') (h : W ≤ W')
    (hV : W ≤ (Opens.map G).obj V) (σ : C((Opens.map g).obj V, (Opens.map g').obj W')), x' ∈ W ∧
      (∀ y, m (σ y).1 = y.1) ∧
      (σ.comp ((squareRestrict w V).comp (partIncl g' hV))).Homotopic (partIncl g' h)

variable [T2Space Y] (hY : ∀ V : Opens Y, ParacompactSpace V) [T2Space Z]
  (hZ : ∀ V : Opens Z, ParacompactSpace V)
include hY hZ

/-- **Pull back along a map which is a homotopy equivalence near a point** is a quasi-isomorphism on
germs of cochains. -/
theorem quasiIso_germPullback {x' : X'} (H : IsHomotopyEquivNear w x') :
    QuasiIso (germPullback k w x') := by
  refine ⟨fun i => (quasiIsoAt_iff_isIso_homologyMap _ _).2 ?_⟩
  rcases lt_or_ge i 0 with hi | hi
  · exact ⟨0, (isZero_homology_fibreGerms_of_neg hi).eq_of_src _ _,
      (isZero_homology_fibreGerms_of_neg hi).eq_of_src _ _⟩
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  refine (ConcreteCategory.isIso_iff_bijective _).2
    ⟨(injective_iff_map_eq_zero (HomologicalComplex.homologyMap (germPullback k w x') n).hom).2
      fun a ha => ?_, fun b => ?_⟩
  · obtain ⟨V₀, hV₀, c, rfl⟩ := exists_classGerm_eq hY a
    have ha := (homologyMap_germPullback w hV₀ c).symm.trans ha
    obtain ⟨W', h', hx', e⟩ := (classGerm_eq_zero_iff (g := g') (V := (Opens.map G).obj V₀)
      hV₀ hZ _).1 ha
    obtain ⟨V, W, h, hV, σ, hx, hσ, -⟩ := H W' hx'
    refine (classGerm_eq_zero_iff hV₀ hY c).2 ⟨V ⊓ V₀, inf_le_right, ⟨hV hx, hV₀⟩, ?_⟩
    have e' := congrArg (singularCohomologyB.map k k n
      (σ.comp (partIncl g (inf_le_left : V ⊓ V₀ ≤ V)))) e
    rw [singularCohomologyB.map_map, singularCohomologyB.map_map, map_zero] at e'
    refine Eq.trans (congrArg (fun f => singularCohomologyB.map k k n f c) ?_) e'
    ext y
    exact (hσ (partIncl g inf_le_left y)).symm
  · obtain ⟨W', hx', c, rfl⟩ := exists_classGerm_eq hZ b
    obtain ⟨V, W, h, hV, σ, hx, hσ, hh⟩ := H W' hx'
    refine ⟨classGerm k g n (hV hx) (singularCohomologyB.map k k n σ c), ?_⟩
    refine (homologyMap_germPullback w (hV hx) _).trans ?_
    rw [← classGerm_res (g := g') (V := (Opens.map G).obj V) (hV hx) hV hx,
      ← classGerm_res hx' h hx, singularCohomologyB.map_map, singularCohomologyB.map_map]
    exact congrArg _ (singularCohomologyB.map_apply_eq_of_homotopic n hh c)

end Germs

end Cochains

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive HasDerivedCategory.standard

variable {k : Type} [CommRing k]

/-! ### Direct images which agree near every point

Let `m : Z → Y` be a map over `G : X' → X` and `δ : P → X'`.  If `m` is a homotopy equivalence near
all points `δ p`, then the direct images of the singular cochains of `Y` and of `Z` have the same
inverse image to `P`. -/

section InverseImage

variable {P X X' Y Z : TopCat.{0}}

/-- The inverse image of a map is a quasi-isomorphism if the map is one on the stalks there. -/
theorem quasiIso_inverseImage_map (δ : P ⟶ X) {A B : SheafComplex k X} (φ : A ⟶ B)
    (h : ∀ p, QuasiIso ((stalkFunctor k (δ p)).map φ)) :
    QuasiIso ((inverseImageFunctor k δ).map φ) := by
  refine ⟨fun n => (quasiIsoAt_iff_stalk _ n).2 fun p => ?_⟩
  have := h p
  have e := (stalkImageIso k δ p).hom.naturality φ
  have : QuasiIso ((inverseImageFunctor k δ ⋙ stalkFunctor k p).map φ ≫
      (stalkImageIso k δ p).hom.app B) := e ▸ inferInstance
  exact ((quasiIso_iff_comp_right _ ((stalkImageIso k δ p).hom.app B)).1 this).1 n

variable {g : Y ⟶ X} {G : X' ⟶ X} {g' : Z ⟶ X'} {m : Z ⟶ Y} (w : g' ≫ G = m ≫ g)

variable (k) in
/-- Pull back of the cochains of the fibres, as a map from an inverse image. -/
def fibrePullback : (inverseImageFunctor k G).obj ((directImageFunctor k g).obj
    (cochainComplex k Y)) ⟶ (directImageFunctor k g').obj (cochainComplex k Z) :=
  ((imageAdjunction k G).homEquiv _ _).symm (squareMap w (cochainPullback k m))

variable [T2Space Y] (hY : ∀ V : Opens Y, ParacompactSpace V) [T2Space Z]
  (hZ : ∀ V : Opens Z, ParacompactSpace V) (δ : P ⟶ X') (H : ∀ p, IsHomotopyEquivNear w (δ p))
include hY hZ H

/-- The pull back of cochains is a quasi-isomorphism on the inverse image. -/
theorem quasiIso_inverseImage_fibrePullback :
    QuasiIso ((inverseImageFunctor k δ).map (fibrePullback k w)) :=
  quasiIso_inverseImage_map δ _ fun p => ⟨fun n => (quasiIsoAt_stalkComparison_adjunct_iff _ n).1
    ((quasiIso_germPullback w hY hZ (H p)).1 n)⟩

variable (k) in
/-- **Direct images which agree near every point** have the same inverse image. -/
def fibrePullbackIso {i : P ⟶ X} (hi : δ ≫ G = i) :
    DerivedCategory.Q.obj ((inverseImageFunctor k i).obj
      ((directImageFunctor k g).obj (cochainComplex k Y))) ≅
    DerivedCategory.Q.obj ((inverseImageFunctor k δ).obj
      ((directImageFunctor k g').obj (cochainComplex k Z))) :=
  have := quasiIso_inverseImage_fibrePullback (k := k) w hY hZ δ H
  DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex
    (eqToIso (congrArg (TopCat.Sheaf.pullback (ModuleCat.{0} k)) hi.symm) ≪≫
      (sheafPullbackComp k δ G).symm) (.up ℤ)).app _) ≪≫
    @asIso _ _ _ _ (DerivedCategory.Q.map ((inverseImageFunctor k δ).map (fibrePullback k w)))
      ((DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 this)

end InverseImage

/-! ### Nearby cycles -/

section Nearby

variable {P U : TopCat.{0}} {f : U → ℂ} {L : SheafComplex k U} (R : CycleResolution k f L)

/-- The map from the direct image on the cover to that of a resolution. -/
def coverDirectImageMap : (coverDirectImage k f).obj L ⟶
    (directImageFunctor k (expProjection f)).obj ((resolution k _).obj R.F) :=
  (directImageFunctor k (expProjection f)).map ((resolution k _).map R.cover)

/-- It is a quasi-isomorphism. -/
instance quasiIso_coverDirectImageMap : QuasiIso (coverDirectImageMap R) := by
  have : QuasiIso R.cover := R.quasiIso_cover
  obtain ⟨-, _, _, -⟩ := resolution_spec k ((inverseImageFunctor k (expProjection f)).obj L)
  obtain ⟨-, _, _, -⟩ := resolution_spec k R.F
  have : QuasiIso ((resolution k _).map R.cover) := by
    have : QuasiIso ((toResolution k _).app ((inverseImageFunctor k (expProjection f)).obj L) ≫
        (resolution k _).map R.cover) := by
      rw [R.toResolution_comp_map]
      infer_instance
    exact quasiIso_of_comp_left ((toResolution k _).app _) _
  exact quasiIso_directImage_map (expProjection f) ((resolution k _).map R.cover)

/-- The map to the direct image of a resolution is a quasi-isomorphism. -/
instance quasiIso_toDirect : QuasiIso R.toDirect :=
  R.quasiIso_γ

/-- A resolution for vanishing cycles computes nearby cycles. -/
def nearbyResolutionIso (i : P ⟶ U) : DerivedCategory.Q.obj ((nearbyCycles k f i).obj L) ≅
    DerivedCategory.Q.obj ((inverseImageFunctor k i).obj R.T) :=
  (asIso (DerivedCategory.Q.map ((inverseImageFunctor k i).map (coverDirectImageMap R))) ≪≫
    (asIso (DerivedCategory.Q.map ((inverseImageFunctor k i).map R.toDirect))).symm :)

end Nearby

section DirectImage

variable (k) {D F : TopCat.{0}} (r : F ⟶ D)

/-- The constant sheaf as an object of the derived category. -/
abbrev constantPlus (F : TopCat.{0}) : DPlus k F :=
  (DerivedCategory.Plus.singleFunctor _ 0).obj (unitSheaf k F)

/-- The singular cochains as a bounded below complex. -/
def cochainPlus (F : TopCat.{0}) : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{0} k) F) :=
  ⟨cochainComplex k F, 0, (CochainComplex.isStrictlyGE_iff _ _).2
    fun _ hi => isZero_cochainComplex_X k _ hi⟩

variable [T2Space F] (hF : ∀ V : Opens F, ParacompactSpace V)
  (hc : ∀ (y : F) (V : Opens F), y ∈ V → ∃ W : Opens F, W ≤ V ∧ y ∈ W ∧ ContractibleSpace W)
include hF hc

/-- The singular cochains represent the constant sheaf. -/
def constantPlusIso : constantPlus k F ≅
    DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.quotient _).obj (cochainPlus k F)) :=
  haveI := quasiIso_augmentation (k := k) hF hc
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app (unitSheaf k F) ≪≫
      asIso (DerivedCategory.Q.map (augmentation k F)) ≪≫
        ((DerivedCategory.quotientCompQhIso _).app _).symm)

/-- The derived direct image of the constant sheaf by singular cochains. -/
def directImageConstantIso :
    DerivedCategory.Plus.ι.obj ((directImagePlus k r).obj (constantPlus k F)) ≅
      DerivedCategory.Q.obj ((directImageFunctor k r).obj (cochainComplex k F)) :=
  haveI := (isAcyclicClass_isFlasque_pushforward (k := k) r).isIso_rightDerivedFunctorPlusUnit_app
    (cochainPlus k F) (isFlasque_cochainComplex_X hF)
  DerivedCategory.Plus.ι.mapIso ((directImagePlus k r).mapIso (constantPlusIso k hF hc) ≪≫
    (asIso ((TopCat.Sheaf.pushforward (ModuleCat.{0} k) r).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj (cochainPlus k F)))).symm) ≪≫
    (DerivedCategory.quotientCompQhIso _).app _

end DirectImage

section Iso

variable (k) {P U Z F D : TopCat.{0}} (f : U → ℂ) (i : P ⟶ U) (r : F ⟶ D) (u : P ⟶ D)
  (j : Z ⟶ expCover f) (G : Z ⟶ F)

/-- The points of `Z` as pairs of points of `U` and of `D`. -/
def pairMap : Z ⟶ TopCat.of (U × D) :=
  TopCat.ofHom ((expProjection f).hom.comp j.hom |>.prodMk (r.hom.comp G.hom))

/-- The pairs lie over the points of the cover. -/
theorem pairMap_fst : pairMap f r j G ≫ TopCat.prodFst = j ≫ expProjection f :=
  rfl

/-- The pairs lie over the points of `F`. -/
theorem pairMap_snd : pairMap f r j G ≫ TopCat.prodSnd = G ≫ r :=
  rfl

variable {f r j G} [T2Space (expCover f)] (hY : ∀ V : Opens (expCover f), ParacompactSpace V)
  (hYc : ∀ (y : expCover f) (V : Opens (expCover f)), y ∈ V →
    ∃ W : Opens (expCover f), W ≤ V ∧ y ∈ W ∧ ContractibleSpace W)
  [T2Space F] (hF : ∀ V : Opens F, ParacompactSpace V)
  (hFc : ∀ (y : F) (V : Opens F), y ∈ V → ∃ W : Opens F, W ≤ V ∧ y ∈ W ∧ ContractibleSpace W)
  [T2Space Z] (hZ : ∀ V : Opens Z, ParacompactSpace V)
  (h₁ : ∀ p, IsHomotopyEquivNear (pairMap_fst f r j G) (i p, u p))
  (h₂ : ∀ p, IsHomotopyEquivNear (pairMap_snd f r j G) (i p, u p))

/-- **Nearby cycles as a direct image.** -/
def nearbyCyclesIso : DerivedCategory.Q.obj ((nearbyCycles k f i).obj
    ((CochainComplex.singleFunctor _ 0).obj (unitSheaf k U))) ≅
    DerivedCategory.Plus.ι.obj ((inverseImagePlus k u).obj
      ((directImagePlus k r).obj (constantPlus k F))) :=
  let δ : P ⟶ TopCat.of (U × D) := TopCat.ofHom (i.hom.prodMk u.hom)
  nearbyResolutionIso (constantCycles k f hY hYc) i ≪≫
    fibrePullbackIso k (pairMap_fst f r j G) hY hZ δ h₁ rfl ≪≫
    (fibrePullbackIso k (pairMap_snd f r j G) hF hZ δ h₂ rfl).symm ≪≫
    ((TopCat.Sheaf.pullback (ModuleCat.{0} k) u).mapDerivedCategoryFactors.app _).symm ≪≫
    (TopCat.Sheaf.pullback (ModuleCat.{0} k) u).mapDerivedCategory.mapIso
      (directImageConstantIso k r hF hFc).symm

end Iso

end FurtherNotions.VanishingExt

end
