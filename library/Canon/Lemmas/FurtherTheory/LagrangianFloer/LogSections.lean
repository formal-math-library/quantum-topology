/-
Vanishing cycles given by sections on the cover by logarithms.
-/
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LocalSystemPullback
import Canon.Lemmas.FurtherTheory.LagrangianFloer.LogSheets
import Canon.Lemmas.FurtherTheory.LagrangianFloer.ResolvedCone

/-!
# Vanishing cycles given by sections on the cover by logarithms

The sections on the cover by logarithms of the local system of a double cover give nearby cycles, so
they give vanishing cycles.  The maps of vanishing cycles pull these sections back.

## Main definitions

* `FurtherTheory.LagrangianFloer.sectionCycles`: the map from sections to vanishing cycles.

## Main results

* `FurtherTheory.LagrangianFloer.map_sectionCycles_comp`
-/

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable (k : Type) [CommRing k] {U Q : Type} [TopologicalSpace U] [TopologicalSpace Q] {p : Q → U}
  (hp : IsDoubleCovering p) (f : U → ℂ)

/-- The local system of the pull back of a double cover to the cover by logarithms. -/
abbrev logSystem : SheafComplex k (expCover (U := TopCat.of U) f) :=
  localSystem k (isDoubleCovering_logSheets hp f)

/-- The pull back of odd functions to the cover by logarithms. -/
def toLogSystem : localSystem k hp ⟶
    (directImageFunctor k (expProjection (U := TopCat.of U) f)).obj (logSystem k hp f) :=
  localSystemMap k hp (isDoubleCovering_logSheets hp f) (expProjection (U := TopCat.of U) f).hom
    ⟨fun y => y.1.1, by fun_prop⟩ (fun _ => rfl)
      fun _ _ h h' => Subtype.ext (Prod.ext h' (congrArg (fun b => b.1.2) h))

/-- The inverse image of the local system is the one of the pulled back cover. -/
def logSystemIso : (inverseImageFunctor k (expProjection (U := TopCat.of U) f)).obj
    (localSystem k hp) ≅ logSystem k hp f :=
  have := isIso_adjunct_localSystemMap (k := k) (hp := hp) (isDoubleCovering_logSheets hp f)
    (expProjection (U := TopCat.of U) f).hom ⟨fun y => y.1.1, by fun_prop⟩ (fun _ => rfl)
      fun _ _ h h' => Subtype.ext (Prod.ext h' (congrArg (fun b => b.1.2) h))
  @asIso _ _ _ _ (((imageAdjunction k (expProjection (U := TopCat.of U) f)).homEquiv _ _).symm
    (toLogSystem k hp f)) this

/-- Sections of the local system on the cover by logarithms are sections of the nearby cycles. -/
def sectionMap : (directImageFunctor k (expProjection (U := TopCat.of U) f)).obj
    (logSystem k hp f) ⟶ (coverDirectImage k f).obj (localSystem k hp) :=
  (directImageFunctor k (expProjection (U := TopCat.of U) f)).map
    ((logSystemIso k hp f).inv ≫ (toResolution k _).app _)

theorem homEquiv_logSystemIso : (imageAdjunction k (expProjection (U := TopCat.of U) f)).homEquiv
    _ _ (logSystemIso k hp f).hom = toLogSystem k hp f :=
  Equiv.apply_symm_apply _ _

theorem toLogSystem_comp_sectionMap :
    toLogSystem k hp f ≫ sectionMap k hp f = (toCoverDirectImage k f).app (localSystem k hp) := by
  rw [← homEquiv_logSystemIso, Adjunction.homEquiv_unit, sectionMap]
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
    ((Functor.map_comp _ _ _).symm.trans (congrArg _ (Iso.hom_inv_id_assoc _ _))))

section Map

variable {k} {hp} {f}
variable {U' Q' : Type} [TopologicalSpace U'] [TopologicalSpace Q'] {p' : Q' → U'}
  {hp' : IsDoubleCovering p'} {G : C(U', U)} {m : C(Q', Q)} (hm : ∀ y, p (m y) = G (p' y))
  (hm' : ∀ y z, p' y = p' z → m y = m z → y = z) {f' : U' → ℂ}
  {l : C(expCover (U := TopCat.of U') f', ℂ)}
  (hl : ∀ y, Complex.exp (l y) = f ((TopCat.ofHom G : TopCat.of U' ⟶ TopCat.of U) y.1.1))

variable (hp') in
/-- The map of the double covers on the covers by logarithms. -/
def logSheetsLift : C({y : Q' × ℂ // Complex.exp y.2 = f' (p' y.1)},
    {y : Q × ℂ // Complex.exp y.2 = f (p y.1)}) :=
  ⟨fun y => ⟨(m y.1.1, l (logSheets p' f' y)), (hl _).trans (congrArg f (hm y.1.1).symm)⟩,
    ((m.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (l.continuous.comp (isDoubleCovering_logSheets hp' f').1.continuous)).subtype_mk _⟩

variable (k hp hp') in
/-- The pull back of odd functions on the covers by logarithms. -/
def logSystemMap : logSystem k hp f ⟶
    (directImageFunctor k (expCoverMap (G := TopCat.ofHom G) hl)).obj (logSystem k hp' f') :=
  localSystemMap k (isDoubleCovering_logSheets hp f) (isDoubleCovering_logSheets hp' f')
    (expCoverMap (G := TopCat.ofHom G) hl).hom (logSheetsLift hp' hm hl)
      (fun y => Subtype.ext (Prod.ext (hm y.1.1) rfl)) fun _ _ h h' =>
        Subtype.ext (Prod.ext (hm' _ _ (congrArg (fun b => b.1.1) h) (congrArg (fun b => b.1.1) h'))
          (congrArg (fun b => b.1.2) h))

/-- The two pull backs of odd functions to the cover of `U'` agree. -/
theorem toLogSystem_comp_coverHom :
    toLogSystem k hp f ≫ coverHom (G := TopCat.ofHom G) hl (logSystemMap k hp hp' hm hm' hl) =
      localSystemMap k hp hp' G m hm hm' ≫
        (directImageFunctor k (TopCat.ofHom G)).map (toLogSystem k hp' f') := by
  refine localSystem_hom_ext fun V s => ?_
  have h₁ := localSystemMap_localSection hp (isDoubleCovering_logSheets hp f)
    (expProjection (U := TopCat.of U) f).hom ⟨fun y => y.1.1, by fun_prop⟩ (fun _ => rfl)
      (fun _ _ h h' => Subtype.ext (Prod.ext h' (congrArg (fun b => b.1.2) h))) V s
  have h₂ := localSystemMap_localSection hp hp' G m hm hm' V s
  refine ((congrArg (((logSystemMap k hp hp' hm hm' hl).f 0).hom.app
    (op ((Opens.map (expProjection (U := TopCat.of U) f)).obj V))) h₁).trans
      (localSystemMap_localSection _ _ _ _ _ _ _ _)).trans (Eq.trans ?_
        ((congrArg (((toLogSystem k hp' f').f 0).hom.app
          (op ((Opens.map (TopCat.ofHom G)).obj V))) h₂).trans
            (localSystemMap_localSection _ _ _ _ _ _ _ _)).symm)
  rfl

/-- **An extension to the resolutions pulls back the sections** of the local system. -/
theorem sectionMap_comp_coverHom {e : (resolution k _).obj
      ((inverseImageFunctor k (expProjection (U := TopCat.of U) f)).obj (localSystem k hp)) ⟶
        (directImageFunctor k (expCoverMap (G := TopCat.ofHom G) hl)).obj
          ((resolution k _).obj ((inverseImageFunctor k
            (expProjection (U := TopCat.of U') f')).obj (localSystem k hp')))}
    (he : (toCoverDirectImage k f).app (localSystem k hp) ≫ coverHom (G := TopCat.ofHom G) hl e =
      localSystemMap k hp hp' G m hm hm' ≫ (directImageFunctor k (TopCat.ofHom G)).map
        ((toCoverDirectImage k f').app (localSystem k hp'))) :
    sectionMap k hp f ≫ coverHom (G := TopCat.ofHom G) hl e =
      coverHom (G := TopCat.ofHom G) hl (logSystemMap k hp hp' hm hm' hl) ≫
        (directImageFunctor k (TopCat.ofHom G)).map (sectionMap k hp' f') := by
  let a := imageAdjunction k (expProjection (U := TopCat.of U) f)
  let μ := expCoverMap (U := TopCat.of U) (U' := TopCat.of U') (G := TopCat.ofHom G) hl
  let b' := (logSystemIso k hp' f').inv ≫ (toResolution k _).app _
  have h₁ : (toResolution k _).app _ ≫ e =
      (logSystemIso k hp f).hom ≫ logSystemMap k hp hp' hm hm' hl ≫
        (directImageFunctor k μ).map b' := by
    refine (a.homEquiv _ _).injective ?_
    have e₁ : a.homEquiv _ _ ((toResolution k _).app _ ≫ e) =
        (toCoverDirectImage k f).app (localSystem k hp) ≫ coverHom (G := TopCat.ofHom G) hl e :=
      (a.homEquiv_unit _ _ _).trans ((congrArg (a.unit.app _ ≫ ·)
        ((directImageFunctor k _).map_comp _ _)).trans (Category.assoc _ _ _).symm)
    have e₂ : a.homEquiv _ _ ((logSystemIso k hp f).hom ≫ logSystemMap k hp hp' hm hm' hl ≫
        (directImageFunctor k μ).map b') = toLogSystem k hp f ≫ coverHom (G := TopCat.ofHom G) hl
          (logSystemMap k hp hp' hm hm' hl ≫ (directImageFunctor k μ).map b') :=
      (a.homEquiv_naturality_right _ _).trans (congrArg (· ≫ _) (homEquiv_logSystemIso k hp f))
    refine e₁.trans (he.trans (Eq.trans ?_ e₂.symm))
    refine (congrArg (fun c => _ ≫ (directImageFunctor k (TopCat.ofHom G)).map c)
      (toLogSystem_comp_sectionMap k hp' f').symm).trans ?_
    refine (congrArg (_ ≫ ·) ((directImageFunctor k (TopCat.ofHom G)).map_comp _ _)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
      (toLogSystem_comp_coverHom hm hm' hl).symm).trans ((Category.assoc _ _ _).trans ?_))
    exact congrArg (toLogSystem k hp f ≫ ·) (coverHom_comp_map hl _ b')
  refine (map_comp_coverHom hl _ e).trans ?_
  refine Eq.trans (congrArg (coverHom hl) ?_) (coverHom_comp_map hl _ b').symm
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (Iso.inv_hom_id_assoc _ _))

end Map

section Cone

variable {k} {U P U' P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P} {G : U' ⟶ U}
  (h : j ≫ i = i' ≫ G)

omit hp in
variable (k) in
/-- Nearby cycles give vanishing cycles. -/
def nearbyToCycles (f : U → ℂ) (i : P ⟶ U) (C : SheafComplex k U) :
    (nearbyCycles k f i).obj C ⟶ (vanishingCycleFunctor k f i).obj C :=
  CochainComplex.mappingCone.inr ((toNearbyCycles k f i).app C)

theorem map_inr_comp_restrictCone {A B : SheafComplex k U} {a : A ⟶ B}
    {A' B' : SheafComplex k U'} {a' : A' ⟶ B'} (s : A ⟶ (directImageFunctor k G).obj A')
    (t : B ⟶ (directImageFunctor k G).obj B') (w : a ≫ t = s ≫ (directImageFunctor k G).map a') :
    (inverseImageFunctor k j).map (CochainComplex.mappingCone.inr _) ≫ restrictCone h s t w =
      restrictHom k h t ≫ CochainComplex.mappingCone.inr _ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (CochainComplex.mappingCone.map_inr
    ((inverseImageFunctor k i).map a) (TopCat.Sheaf.pullback (ModuleCat.{0} k) j))).trans
      (CochainComplex.mappingCone.inr_desc _ _ _ _))

end Cone

section Cycles

variable {k} {hp} {f}
variable {U' Q' : Type} [TopologicalSpace U'] [TopologicalSpace Q'] {p' : Q' → U'}
  {hp' : IsDoubleCovering p'} {G : C(U', U)} {m : C(Q', Q)} (hm : ∀ y, p (m y) = G (p' y))
  (hm' : ∀ y z, p' y = p' z → m y = m z → y = z) {f' : U' → ℂ}
  {l : C(expCover (U := TopCat.of U') f', ℂ)}
  (hl : ∀ y, Complex.exp (l y) = f ((TopCat.ofHom G : TopCat.of U' ⟶ TopCat.of U) y.1.1))
  {P P' : TopCat.{0}} (i : P ⟶ TopCat.of U) {i' : P' ⟶ TopCat.of U'} {j : P' ⟶ P}
  (h : j ≫ i = i' ≫ TopCat.ofHom G)

variable (k hp f) in
/-- Sections of the local system on the cover by logarithms give vanishing cycles. -/
def sectionCycles : (inverseImageFunctor k i).obj
      ((directImageFunctor k (expProjection (U := TopCat.of U) f)).obj (logSystem k hp f)) ⟶
    (vanishingCycleFunctor k (U := TopCat.of U) f i).obj (localSystem k hp) :=
  (inverseImageFunctor k i).map (sectionMap k hp f) ≫ nearbyToCycles k (U := TopCat.of U) f i _

variable {i} in
/-- **Pull back of vanishing cycles pulls back the sections** of the local system. -/
theorem map_sectionCycles_comp : (inverseImageFunctor k j).map (sectionCycles k hp f i) ≫
    vanishingCyclesMap k h hl (localSystemMap k hp hp' G m hm hm') =
      restrictHom k h (coverHom hl (logSystemMap k hp hp' hm hm' hl)) ≫
        sectionCycles k hp' f' i' := by
  let w := (exists_resolution_map k hl (localSystemMap k hp hp' G m hm hm')).choose_spec
  let e := (exists_resolution_map k hl (localSystemMap k hp hp' G m hm hm')).choose
  have h₁ : (inverseImageFunctor k j).map (nearbyToCycles k (U := TopCat.of U) f i _) ≫
      vanishingCyclesMap k h hl (localSystemMap k hp hp' G m hm hm') =
        restrictHom k h (coverHom hl e) ≫ nearbyToCycles k (U := TopCat.of U') f' i' _ :=
    map_inr_comp_restrictCone h _ _ w
  have h₂ := sectionMap_comp_coverHom hm hm' hl w
  refine (congrArg (· ≫ _) ((inverseImageFunctor k j).map_comp _ _)).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) ((map_comp_restrictHom h _ _).trans
    ((congrArg (restrictHom k h) h₂).trans (restrictHom_comp_map h _ _).symm))).trans ?_)
  exact Category.assoc _ _ _

end Cycles

end FurtherTheory.LagrangianFloer

end
