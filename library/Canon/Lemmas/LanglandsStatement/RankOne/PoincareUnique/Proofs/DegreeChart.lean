import Canon.Lemmas.LanglandsSpectral.RK1.CurveClasses.BundleMap
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.DegreeSplitAtlas
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.FamilyFunctors
import Canon.Lemmas.SatakeTheory.ModuleFibre.CutTransport
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.PicardChart

/-!
# Line bundles of one degree as pairs

Let `L` over the scheme `W` be the universal line bundle of degree `d` on a curve that is trivial
along a rational point.  Line bundles of degree `d` are the bundles `L_h ⊗ N` for a point `h` of `W`
and a line bundle `N` on the base: this gives a map from the product of `W` and the classifying
stack of `𝔾ₘ`, through which the line bundles of degree `d` factor.

## Main results

* `AlgebraicGeometry.isLocallyIsoOverBase_tensorObj`: bundles of the base are trivial locally on it.
* `LanglandsSpectral.RankOne.exists_degreeChart`: the map from the product.

See more: Kleiman, *The Picard scheme*, Section 9.2.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open DerivedGeometry DerivedGeometry.ClassicalPrestack ClassicalLanglands
open scoped CategoryTheory.Bicategory

noncomputable section

namespace AlgebraicGeometry

open Scheme.Modules

variable {B : Scheme.{u}} {X S : Over B}

/-- Locally on the base a line bundle of the base changes nothing in a tensor product. -/
theorem isLocallyIsoOverBase_tensorObj {L : (X ⊗ S).left.Modules} (hL : L.IsInvertible)
    {N : S.left.Modules} (hN : N.IsInvertible) :
    IsLocallyIsoOverBase (tensorObj L ((Scheme.Modules.pullback (snd X S).left).obj N)) L := by
  have h : IsLocallyIsoOverBase ((Scheme.Modules.pullback (snd X S).left).obj N)
      (structureModule (X ⊗ S).left) := fun q ↦ by
    obtain ⟨V, hq, ⟨τ⟩⟩ := hN q
    let j : Over.mk (V.ι ≫ S.hom) ⟶ S := Over.homMk V.ι
    have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion V.ι)
    exact ⟨_, j, inferInstance, ⟨⟨q, hq⟩, rfl⟩,
      ⟨squareIso (s' := (X ◁ j).left) (isPullback_whiskerLeft_left X j).w N ≪≫
        (Scheme.Modules.pullback _).mapIso
          (((restrictFunctorIsoPullback V.ι).app N).symm ≪≫ τ) ≪≫
        pullbackUnitIso _ ≪≫ (pullbackUnitIso _).symm⟩⟩
  exact ((IsLocallyIsoOverBase.of_iso (Iso.refl L)).tensorObj h hL hL (hN.pullback _)
    (Scheme.LineBundle.trivial _).2).trans
      (.of_iso (tensorSwap L (structureModule (X ⊗ S).left) ≪≫ tensorUnitIso L))

end AlgebraicGeometry

namespace DerivedGeometry.ClassicalPrestack

/-- The morphism classified by an object, followed by that of a transformation, is the morphism
classified by the image of the object. -/
def ofElementsMapCompIso {k : Type u} [CommRing k] {D : Type (u + 1)}
    [Category.{u} D] (H : CommAlgCat.{u} k ⥤ D) {G G' : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}}
    (hG : ∀ R, IsGroupoid ((H.toPseudofunctor.comp G).obj R))
    (hG' : ∀ R, IsGroupoid ((H.toPseudofunctor.comp G').obj R))
    (θ : Pseudofunctor.StrongTrans G G') {d₀ : D} (c : G.obj ⟨d₀⟩) {c' : G'.obj ⟨d₀⟩}
    (e : (θ.app ⟨d₀⟩).toFunctor.obj c ≅ c') {P : CommAlgCat.{u} k ⥤ Type u}
    (ξ : ∀ p : P.Elements, d₀ ⟶ H.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ H.map φ.1 = ξ q) :
    BasedFunctor.comp (ofElementsMap H G hG c ξ hξ)
      (ofPseudofunctorMap (hG := hG') (Pseudofunctor.StrongTrans.compLeft H.toPseudofunctor θ)) ≅
        ofElementsMap H G' hG' c' ξ hξ :=
  BasedNatIso.mkNatIso (LanglandsSpectral.RK1.ofElementsMapIso θ H c e ξ hξ) fun p =>
    IsHomLift.map (Pseudofunctor.Grothendieck.forget _)
      ((LanglandsSpectral.RK1.ofElementsMapIso θ H c e ξ hξ).hom.app p)

end DerivedGeometry.ClassicalPrestack

namespace LanglandsSpectral.RankOne

open LanglandsStatement.RankOne LanglandsSpectral.RK1 LanglandsSpectral.CurveClasses SatakeTheory.Tori
open LanglandsTheory.BunPicard (ReachesPoints)

section General

variable {k : Type u} [CommRing k] {A B C P V Y Z : ClassicalPrestack k}

/-- Morphisms to the two components of a composite are one to the pair. -/
theorem nonempty_hom_comp_prodLift {c : Y.toBasedCategory ⥤ᵇ V.toBasedCategory}
    {s : V.toBasedCategory ⥤ᵇ A.toBasedCategory} {t : V.toBasedCategory ⥤ᵇ B.toBasedCategory}
    {a : Y.toBasedCategory ⥤ᵇ A.toBasedCategory} {b : Y.toBasedCategory ⥤ᵇ B.toBasedCategory}
    (α : a ⟶ c.comp s) (β : b ⟶ c.comp t) : Nonempty (prodLift a b ⟶ c.comp (prodLift s t)) :=
  ⟨SatakeTheory.ModuleFibre.prodLiftMap α β⟩

/-- A map with an inverse on composites, in coordinates. -/
theorem exists_coordinateChart {s : A.toBasedCategory ⥤ᵇ P.toBasedCategory}
    {t : P.toBasedCategory ⥤ᵇ V.toBasedCategory}
    (h : (s.comp t).toFunctor.Full ∧ (s.comp t).toFunctor.Faithful ∧ ReachesPoints (s.comp t))
    (ι : A.toBasedCategory ⥤ᵇ Z.toBasedCategory) :
    ∃ q : V.toBasedCategory ⥤ᵇ Z.toBasedCategory, Nonempty ((s.comp t).comp q ⟶ ι) ∧
      ∀ {Y : ClassicalPrestack k} {a : Y.toBasedCategory ⥤ᵇ V.toBasedCategory}
        {p : Y.toBasedCategory ⥤ᵇ P.toBasedCategory} {b : Y.toBasedCategory ⥤ᵇ A.toBasedCategory}
        {b' : Y.toBasedCategory ⥤ᵇ Z.toBasedCategory}, (a ⟶ p.comp t) → (p ⟶ b.comp s) →
          (b.comp ι ⟶ b') → Nonempty (a.comp q ⟶ b') := by
  obtain ⟨q, hq⟩ := exists_chart h ι
  refine ⟨q, hq (BasedFunctor.id _) _ rfl, fun {Y a p b b'} α β γ => ?_⟩
  obtain ⟨δ⟩ := hq b _ rfl
  exact ⟨BasedCategory.whiskerRight (α ≫ BasedCategory.whiskerRight β t) q ≫ δ ≫ γ⟩

end General

section Pair

variable {k : CommRingCat.{u}} {V W : Over (Spec k)}

/-- The point of `W × pt/𝔾ₘ` over `V` of a map to `W` and a line bundle on `V`. -/
def pairPoint (f : V ⟶ W) {N : V.left.Modules} (hN : N.IsInvertible) :
    (Pseudofunctor.discreteProd (yoneda.obj W) (classifyingStackGm (Spec k))).obj ⟨op V⟩ :=
  (⟨f⟩, bundlePoint hN)

/-- The map of the points of `V` classified by a map to `W` and a line bundle on `V`. -/
def pairMap (f : V ⟶ W) {N : V.left.Modules} (hN : N.IsInvertible) :
    (schemePrestack V).toBasedCategory ⥤ᵇ (schemeTimesGm W).toBasedCategory :=
  ofElementsMap (P := (Scheme.schemePoints k).obj V) (algSpec k).rightOp _
    (isGroupoid_schemeTimesGmPoints W) (pairPoint f hN) (fun p => Quiver.Hom.op p.2)
    fun φ => congrArg Quiver.Hom.op φ.2

/-- The line bundle of the map is the given one. -/
def bundleMapIso (f : V ⟶ W) {N : V.left.Modules} (hN : N.IsInvertible) :
    (pairMap f hN).comp (timesGmLine W) ≅ bundleMap hN :=
  ofElementsMapCompIso (algSpec k).rightOp (isGroupoid_schemeTimesGmPoints W)
    (isGroupoid_classifyingGmPoints k)
    (Pseudofunctor.discreteProdSnd (yoneda.obj W) (classifyingStackGm (Spec k)))
    (pairPoint f hN) (Iso.refl _) (P := (Scheme.schemePoints k).obj V)
    (fun p => Quiver.Hom.op p.2) fun φ => congrArg Quiver.Hom.op φ.2

/-- The point of `W` of the map is the given one. -/
theorem nonempty_hom_pairMap_comp_proj (f : V ⟶ W) {N : V.left.Modules} (hN : N.IsInvertible) :
    Nonempty (ofFunctorMap ((Scheme.schemePoints k).map f) ⟶
      (pairMap f hN).comp (timesGmProj W)) :=
  ⟨{ toNatTrans :=
      { app := fun p => ⟨𝟙 p.1, Functor.map_id_apply _ _ _⟩
        naturality := fun _ _ φ => CategoryOfElements.ext _ _ _
          ((Category.comp_id φ.1).trans (Category.id_comp φ.1).symm) }
     isHomLift' := fun _ => IsHomLift.of_fac' _ _ _ rfl rfl
          ((Category.id_comp _).trans (Category.comp_id _)).symm }⟩

/-- The components of the map are the map to `W` and the map classified by the line bundle. -/
theorem nonempty_prodLift_hom (f : V ⟶ W) {N : V.left.Modules} (hN : N.IsInvertible) :
    Nonempty (prodLift (ofFunctorMap ((Scheme.schemePoints k).map f)) (bundleMap hN) ⟶
      (pairMap f hN).comp (timesGmPair W)) := by
  obtain ⟨α⟩ := nonempty_hom_pairMap_comp_proj f hN
  exact nonempty_hom_comp_prodLift (s := timesGmProj W) (t := timesGmLine W) α
    (bundleMapIso f hN).inv

end Pair

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} {d : ℤ}
  {V W : Over (Spec (CommRingCat.of k))} {r : (picardDegreeFunctor x d).RepresentableBy W}

/-- The bundle `L_f ⊗ N` of a map `f` to `W` and a line bundle `N` on the base. -/
abbrev chartBundle (L : (X ⊗ W).left.LineBundle) (f : V ⟶ W) {N : V.left.Modules}
    (hN : N.IsInvertible) : (X ⊗ V).left.LineBundle :=
  ⟨Scheme.Modules.tensorObj ((Scheme.LineBundle.pullback (X ◁ f).left).obj L).1
      ((Scheme.Modules.pullback (snd X V).left).obj N),
    ((Scheme.LineBundle.pullback (X ◁ f).left).obj L).2.tensorObj (hN.pullback (snd X V).left)⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- It has the degree of `L`. -/
theorem hasFibreDegree_chartBundle {L : (X ⊗ W).left.LineBundle} (hL : HasFibreDegree L.1 d)
    (f : V ⟶ W) {N : V.left.Modules} (hN : N.IsInvertible) :
    HasFibreDegree (chartBundle L f hN).1 d :=
  (hL.pullback f).of_isLocallyIsoOverBase (isLocallyIsoOverBase_tensorObj
    ((Scheme.LineBundle.pullback (X ◁ f).left).obj L).2 hN).symm

/-- **The coordinates of `L_f ⊗ N`** are `f` and `N`. -/
theorem nonempty_degreeSplit_iso {L : (X ⊗ W).left.LineBundle} (hL : IsUniversal r L) (f : V ⟶ W)
    {N : V.left.Modules} (hN : N.IsInvertible) :
    Nonempty (((degreeSplitTrans x (surjective_app_snd_left x) r).app ⟨op V⟩).toFunctor.obj
      ⟨⟨⟨(chartBundle L f hN).1, (chartBundle L f hN).2⟩⟩,
        hasFibreDegree_chartBundle hL.hasFibreDegree f hN⟩ ≅ pairPoint f hN) := by
  let hS := surjective_app_snd_left x
  let c : (picardDegreeStack X d).obj ⟨op W⟩ := ⟨⟨⟨L.1, L.2⟩⟩, hL.hasFibreDegree⟩
  let c' : (picardDegreeStack X d).obj ⟨op V⟩ :=
    ⟨⟨⟨(chartBundle L f hN).1, (chartBundle L f hN).2⟩⟩,
      hasFibreDegree_chartBundle hL.hasFibreDegree f hN⟩
  let L' := (Scheme.LineBundle.pullback (X ◁ f).left).obj L
  have h : degreeClassPoint x hS r (op W) c = 𝟙 W :=
    (congrArg r.homEquiv.symm (Subtype.ext hL.classOf_eq)).trans (r.homEquiv.symm_apply_apply _)
  have hc : degreeClassPoint x hS r (op V) c' = f := by
    refine Eq.trans (congrArg r.homEquiv.symm (Subtype.ext ?_)) ((degreeClassPoint_map x hS r
      (Quiver.Hom.op f) c).trans ((congrArg _ h).trans (Category.comp_id f)))
    exact (classOf_eq_classOf_iff x hS _ L').2 (isLocallyIsoOverBase_tensorObj L'.2 hN)
  obtain ⟨e⟩ := hL.trivial_along
  obtain ⟨t⟩ := Scheme.Modules.nonempty_pullback_tensorObj_iso (sectionAlong x V).left L'.2
    (hN.pullback (snd X V).left)
  refine ⟨Iso.prod (Discrete.eqToIso hc) (Core.isoMk (ObjectProperty.isoMk _ (t ≪≫
    Scheme.Modules.tensorMapIso ?_ ((Scheme.Modules.pullbackComp _ _).app N ≪≫
      (Scheme.Modules.pullbackCongr (sectionAlong_snd x V)).app N ≪≫
        (Scheme.Modules.pullbackId V.left).app N) ≪≫ Scheme.Modules.tensorUnitIso N)))⟩
  exact (Scheme.Modules.pullbackComp _ _).app _ ≪≫
    (Scheme.Modules.pullbackCongr (sectionAlong_naturality x f)).app _ ≪≫
      ((Scheme.Modules.pullbackComp _ _).app _).symm ≪≫
        (Scheme.Modules.pullback _).mapIso e ≪≫ Scheme.Modules.pullbackUnitIso _

/-- The coordinates of the family `L_f ⊗ N`. -/
theorem nonempty_pairMap_hom {L : (X ⊗ W).left.LineBundle} (hL : IsUniversal r L) (f : V ⟶ W)
    {N : V.left.Modules} (hN : N.IsInvertible) :
    Nonempty (pairMap f hN ⟶ (degreeAtlas (chartBundle L f hN)
      (hasFibreDegree_chartBundle hL.hasFibreDegree f hN)).comp
        (degreePieceSplit x (surjective_app_snd_left x) r)) := by
  obtain ⟨e⟩ := nonempty_degreeSplit_iso hL f hN
  exact ⟨(ofElementsMapCompIso (algSpec (CommRingCat.of k)).rightOp
    (isGroupoid_degreePoints X d) (isGroupoid_schemeTimesGmPoints W)
    (degreeSplitTrans x (surjective_app_snd_left x) r) _ e
    (P := (Scheme.schemePoints (CommRingCat.of k)).obj V) (fun p => Quiver.Hom.op p.2)
    fun φ => congrArg Quiver.Hom.op φ.2).inv⟩

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- A family of degree `d` in the stack of all line bundles. -/
theorem nonempty_degreeAtlas_comp_hom {L : (X ⊗ W).left.LineBundle} (hL : HasFibreDegree L.1 d) :
    Nonempty (BasedFunctor.comp (degreeAtlas L hL) (degreePieceι X d) ⟶ familyAtlas L) :=
  ⟨(ofElementsMapCompIso (algSpec (CommRingCat.of k)).rightOp
    (isGroupoid_degreePoints X d) (isGroupoid_picardPoints X) (picardDegreeStackι X d) _
    (Iso.refl _) (P := (Scheme.schemePoints (CommRingCat.of k)).obj W)
    (fun p => Quiver.Hom.op p.2) fun φ => congrArg Quiver.Hom.op φ.2).hom⟩

/-- **Line bundles of degree `d` are the bundles `L_h ⊗ N`** for the universal bundle `L`: they
factor through a map that takes a point `h` of `W` and a line bundle `N` on the base there. -/
theorem exists_degreeChart (r : (picardDegreeFunctor x d).RepresentableBy W)
    {L : (X ⊗ W).left.LineBundle} (hL : IsUniversal r L) :
    ∃ q : ((schemePrestack W).prod (classifyingGm (CommRingCat.of k))).toBasedCategory ⥤ᵇ
        (picardPrestack X).toBasedCategory,
      (∃ G : (degreePiece X d).toBasedCategory ⥤ᵇ
          ((schemePrestack W).prod (classifyingGm (CommRingCat.of k))).toBasedCategory,
        Nonempty (BasedFunctor.comp G q ⟶ degreePieceι X d)) ∧
      ∀ {V : Over (Spec (CommRingCat.of k))} (f : V ⟶ W) {N : V.left.Modules} (hN : N.IsInvertible),
        Nonempty (BasedFunctor.comp (prodLift (ofFunctorMap
          ((Scheme.schemePoints (CommRingCat.of k)).map f)) (bundleMap hN)) q ⟶
            familyAtlas (chartBundle L f hN)) := by
  obtain ⟨q, hG, hq⟩ := exists_coordinateChart
    (s := degreePieceSplit x (surjective_app_snd_left x) r) (t := timesGmPair W)
    (fullyFaithful_degreeCoordinates x (surjective_app_snd_left x) r) (degreePieceι X d)
  refine ⟨q, ⟨_, hG⟩, fun {V} f N hN => ?_⟩
  obtain ⟨α⟩ := nonempty_prodLift_hom f hN
  obtain ⟨β⟩ := nonempty_pairMap_hom hL f hN
  obtain ⟨γ⟩ := nonempty_degreeAtlas_comp_hom
    (hasFibreDegree_chartBundle hL.hasFibreDegree f hN)
  exact hq α β γ

end LanglandsSpectral.RankOne

end
