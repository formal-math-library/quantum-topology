import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PairsLocality
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.Proofs.UniversalMaps
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.DegreeSplitAtlas
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.AtlasDetects
import Canon.Lemmas.LanglandsStatement.RankOne.WeightDecomposition.Proofs.PointPullback
import Canon.Lemmas.LanglandsStatement.RankOne.WeilPairing.LinesMap
import Canon.Lemmas.LanglandsStatement.StackLine.AffineBundles
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.Proofs.TorusPerfect
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.DegreeCoordinates

/-!
# The atlas of one degree in coordinates

Derived stacks do not distinguish the part of degree `d` of the Picard stack of a curve from the
product of a derived stack `F` and `pt/𝔾ₘ`, nor the atlas of a universal bundle from `F`.  So a
sheaf on the product with a derived point is trivial if it is so over the point and along the atlas.

## Main results

* `LanglandsSpectral.RankOne.exists_pieceCoordinates`
* `LanglandsSpectral.RankOne.eq_one_of_degreeAtlas`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet AlgebraicGeometry Opposite
open DerivedGeometry ClassicalLanglands InfinityCat
open ClassicalPrestack SatakeTheory.Tori LanglandsSpectral.RK1 LanglandsStatement.RankOne
open LanglandsStatement
open scoped CategoryTheory.Bicategory

noncomputable section

namespace LanglandsSpectral.RankOne

section General

variable {k : Type u} [CommRing k] {D : Type (u + 1)} [Category.{u} D]
  (H : CommAlgCat.{u} k ⥤ D) {G G' : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}}
  (hG : ∀ R, IsGroupoid ((H.toPseudofunctor.comp G).obj R))
  (hG' : ∀ R, IsGroupoid ((H.toPseudofunctor.comp G').obj R))
  (θ : Pseudofunctor.StrongTrans G G') {d₀ : D} (c : G.obj ⟨d₀⟩) {c' : G'.obj ⟨d₀⟩}

/-- The morphism classified by the image of an object under a transformation is isomorphic to the
composite of the one classified by the object with the transformation. -/
theorem nonempty_hom_ofElementsMap
    (e : (θ.app ⟨d₀⟩).toFunctor.obj c ≅ c') {P : CommAlgCat.{u} k ⥤ Type u}
    (ξ : ∀ p : P.Elements, d₀ ⟶ H.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ H.map φ.1 = ξ q) :
    Nonempty (ClassicalPrestack.ofElementsMap H G' hG' c' ξ hξ ⟶
      BasedFunctor.comp (ClassicalPrestack.ofElementsMap H G hG c ξ hξ)
        (ClassicalPrestack.ofPseudofunctorMap (hG := hG')
          (Pseudofunctor.StrongTrans.compLeft H.toPseudofunctor θ))) :=
  ⟨{ toNatTrans := (ofElementsMapIso θ H c e ξ hξ).inv
     isHomLift' := fun _ => isHomLift_id_of_map_eq
      (ClassicalPrestack.ofPseudofunctor (H.toPseudofunctor.comp G') hG') _ rfl rfl rfl }⟩

end General

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X} {d : ℤ}
  {W : Over (Spec (CommRingCat.of k))} {r : (picardDegreeFunctor x d).RepresentableBy W}
  {L : (X ⊗ W).left.LineBundle}

/-- The universal bundle is the inclusion of `W` in the splitting. -/
theorem nonempty_hom_split (hL : IsUniversal r L) :
    Nonempty (schemeToTimesGm W ⟶ BasedFunctor.comp (degreeAtlas L hL.hasFibreDegree)
      (degreePieceSplit x (surjective_app_snd_left x) r)) := by
  obtain ⟨e⟩ := hL.nonempty_split_iso
  exact nonempty_hom_ofElementsMap (algSpec (CommRingCat.of k)).rightOp
    (isGroupoid_degreePoints X d) (isGroupoid_schemeTimesGmPoints W)
    (degreeSplitTrans x (surjective_app_snd_left x) r) _ e
    (P := (Scheme.schemePoints (CommRingCat.of k)).obj W) (fun p => Quiver.Hom.op p.2)
    fun φ => congrArg Quiver.Hom.op φ.2

variable [CharZero k] {Z : Prestack k} {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
  (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ)

include hζ in
/-- **The part of degree `d` of the Picard stack in coordinates**: derived stacks do not distinguish
it from the product of a derived stack `F` and `pt/𝔾ₘ`, nor the atlas of a universal bundle from
`F`. -/
theorem exists_pieceCoordinates (hL : IsUniversal r L) :
    ∃ (F : Prestack k) (κ : (degreePiece X d).toPrestack ⟶ Prestack.prod F Z),
      (∀ V : Over (animatedAlgebras k : SSet.{u + 1}), IsDerivedStack V → IsLocalAlong κ.hom V) ∧
      ∀ V : Over (animatedAlgebras k : SSet.{u + 1}), IsDerivedStack V →
        IsLocalAlong (toPrestackMap (degreeAtlas L hL.hasFibreDegree) ≫ κ ≫
          Prestack.prod.fst F Z).hom V := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨j, hj, -⟩ := exists_linesMap hζ
  obtain ⟨F, η, hη⟩ := exists_isUniversalMapTo_isDerivedStack (schemePrestack W).toPrestack.obj
  let F' : Prestack k := ⟨F, hη.1⟩
  let β : (schemePrestack W).toPrestack ⟶ F' := ObjectProperty.homMk η
  obtain ⟨h₁, h₂, hD⟩ := fullyFaithful_degreeCoordinates x (surjective_app_snd_left x) r
  have hκ := isUniversalMapTo_toPrestackMap_comp (degreeCoordinates x (surjective_app_snd_left x) r)
    hD (isUniversalMapTo_prodLift (β := β) hη (isUniversalMapTo_toPrestackMap_comp
      (gmLine k).toLines (reachesPoints_toLines_gmLine k) hj))
  refine ⟨F', _, fun V hV => hκ.2.2 V hV.1 hV, fun V hV => ?_⟩
  obtain ⟨a⟩ := nonempty_hom_split hL
  have e : toPrestackMap (BasedFunctor.comp (schemeToTimesGm W) (timesGmProj W)) =
      𝟙 (schemePrestack W).toPrestack := by
    have h : ∀ {A B : ClassicalPrestack k} (F G : A.toBasedCategory ⥤ᵇ B.toBasedCategory),
        F.toFunctor = G.toFunctor → F = G := by
      rintro A B ⟨F, hF⟩ ⟨G, hG⟩ rfl
      rfl
    exact Eq.trans (congrArg toPrestackMap (h _ (𝟙 (schemePrestack W).toBasedCategory)
      (schemeToTimesGm_comp_timesGmProj W))) toPrestackMap_id
  have h := areNaturallyEquivalentOver_toPrestackMap
    (BasedCategory.whiskerRight a (timesGmProj W))
  rw [e] at h
  have := F'.property.innerFibration
  have h' := CatTransfer.areNaturallyEquivalentOver_comp_right (r := F'.proj)
    (Prestack.Hom.points β) (Prestack.Hom.points_proj β) h
  refine IsLocalAlong.of_areNaturallyEquivalentOver hV.1 (f := β.hom) ?_ (hη.2.2 V hV.1 hV)
  have e₂ : toPrestackMap (degreeAtlas L hL.hasFibreDegree) ≫
      (toPrestackMap (degreeCoordinates x (surjective_app_snd_left x) r) ≫ Prestack.prod.lift
        (toPrestackMap (fiberProductFst (schemePrestack W).toFinal
          (classifyingGm (CommRingCat.of k)).toFinal) ≫ β)
        (toPrestackMap (fiberProductSnd (schemePrestack W).toFinal
          (classifyingGm (CommRingCat.of k)).toFinal) ≫ toPrestackMap (gmLine k).toLines ≫ j)) ≫
        Prestack.prod.fst F' Z =
      toPrestackMap (BasedFunctor.comp (BasedFunctor.comp (degreeAtlas L hL.hasFibreDegree)
        (degreePieceSplit x (surjective_app_snd_left x) r)) (timesGmProj W)) ≫ β := by
    rw [Category.assoc, Prestack.prod.lift_fst, ← Category.assoc, ← Category.assoc,
      ← toPrestackMap_comp, ← toPrestackMap_comp]
    rfl
  rw [e₂]
  exact h'

open DerivedGeometry.Prestack (toPoint)
open SatakeTheory.RankOne.DerivedGeometry.Prestack (SheafClasses pullbackClass)
open SatakeTheory.RankOne.LanglandsSpectral (hoPullback)
open SatakeTheory.RankOne.LanglandsSpectral.RK1 (eq_one_of_coordinates
  isPerfectArtinStack_classifyingStack)

include hζ in
/-- **The atlas of one degree detects triviality over a derived point.** -/
theorem eq_one_of_degreeAtlas (hL : IsUniversal r L) (π : Prestack.point k ⟶ Z) {O : Prestack k}
    {o : Prestack.point k ⟶ O} (ho : ∀ Y : Prestack k,
      (hoPullback (Prestack.prod.lift (toPoint Y ≫ o) (𝟙 Y))).ReflectsIsomorphisms)
    {c : SheafClasses (Prestack.prod O (degreePiece X d).toPrestack)}
    (h₀ : pullbackClass (Prestack.prod.lift (toPoint _ ≫ o) (𝟙 _)) c = 1)
    (h₁ : pullbackClass (Prestack.prod.map (𝟙 O)
      (toPrestackMap (degreeAtlas L hL.hasFibreDegree))) c = 1) : c = 1 := by
  have := Comod.splitMonoCategory_monoidAlgebra.{u} k ℤ
  obtain ⟨_, _⟩ := fullyFaithful_pullback_toPoint hζ
  obtain ⟨F, κ, hκ, hα⟩ := exists_pieceCoordinates hζ hL
  exact eq_one_of_coordinates (isPerfectArtinStack_classifyingStack hζ) π (ho F) hκ hα h₀ h₁

end LanglandsSpectral.RankOne

end
