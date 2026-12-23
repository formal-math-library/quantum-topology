/-
Sheaves on products with the Picard stack, one degree and one Jacobian at a time.
-/
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCoverProduct
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.OfPseudofunctorMap
import Canon.Lemmas.InfinityCat.EquivalenceFactors
import Canon.Lemmas.LanglandsStatement.RankOne.DegreePieceProduct
import Canon.Lemmas.LanglandsStatement.RankOne.DegreePieceSplit

/-!
# Sheaves on products with the Picard stack, degree by degree

For every prestack `T` the crystals in the second factor of `T × Pic_dR` are the families over
the degrees of those on `T × (J × B𝔾ₘ)_dR`, for the Jacobian `J`.  So a functor between sheaves
on two such products that commutes with the restrictions to each degree, by equivalences there,
is an equivalence.

## Main results

* `LanglandsTheory.Tori.isEquivalence_underlyingPullback_prod_ofPseudofunctorMap`: a transformation
  that is an equivalence on reduced algebras gives an equivalence of sheaves on the products with
  any prestack.
* `LanglandsTheory.Tori.exists_degreeSplit_prod`: the part of degree `d` has, in every product, the
  sheaves of `J × B𝔾ₘ`.
* `LanglandsTheory.Tori.isEquivalence_of_pieceRestriction` and
  `LanglandsTheory.Tori.isEquivalence_of_degreeSplit`: the tests for equivalences.
-/

universe u

open CategoryTheory Simplicial Opposite SSet AlgebraicGeometry DerivedGeometry ClassicalLanglands
  InfinityCat Limits MonoidalCategory CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.RankOne

open scoped CategoryTheory.Bicategory

noncomputable section

namespace LanglandsTheory.Tori

section

variable {k : Type u} [CommRing k] [Algebra ℚ k] (T : Prestack k)
  {F G : LocallyDiscrete (CommAlgCat.{u} k) ⥤ᵖ Cat.{u, u + 1}}
  {hF : ∀ R, IsGroupoid (F.obj R)} {hG : ∀ R, IsGroupoid (G.obj R)}

/-- A transformation that is an equivalence on every reduced algebra gives an equivalence of the
sheaves on the products with every prestack. -/
theorem isEquivalence_underlyingPullback_prod_ofPseudofunctorMap
    (α : Pseudofunctor.StrongTrans F G)
    (hα : ∀ R : CommAlgCat.{u} k, IsReduced R → (α.app ⟨R⟩).toFunctor.IsEquivalence) :
    InfinityCat.IsEquivalence (Prestack.underlyingPullback (Prestack.prod.map (𝟙 T)
      (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.ofPseudofunctorMap (hF := hF) (hG := hG) α)))) := by
  refine ClassicalPrestack.isEquivalence_underlyingPullback_prod_of_clopen T _
    (fun z z' hz' _ => ?_) fun a _ => ?_
  · have := hα z'.base hz'
    exact ClassicalPrestack.bijective_ofPseudofunctorMap_map α z z'
      (Functor.FullyFaithful.ofFullyFaithful _)
  · refine ⟨1, fun _ => 1, CompleteOrthogonalIdempotents.unique_iff.2 rfl,
      fun l b φ hb _ => ?_⟩
    have := hα b.base hb
    let e := (α.app ⟨b.base⟩).toFunctor.objObjPreimageIso b.fiber
    exact ⟨⟨b.base, (α.app ⟨b.base⟩).toFunctor.objPreimage b.fiber⟩,
      ⟨(Pseudofunctor.Grothendieck.fibreInclusion G b.base).map e.hom⟩⟩

end

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]

/-- In every product the part of degree `d` of the Picard stack has the crystals of `J × B𝔾ₘ`,
for a scheme `J` that represents the degree zero part of the rigidified Picard functor. -/
theorem exists_degreeSplit_prod (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X)
    {J : Over (Spec (CommRingCat.of k))} (r : (picardDegreeFunctor x 0).RepresentableBy J)
    (d : ℤ) :
    ∃ G : (degreePiece X d).toBasedCategory ⥤ᵇ (schemeTimesGm J).toBasedCategory,
      ∀ T : Prestack k, InfinityCat.IsEquivalence (Prestack.underlyingPullback
        (Prestack.prod.map (𝟙 T) (ClassicalPrestack.deRhamMap G))) := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨e⟩ := C.nonempty_picardDegreeFunctor_iso x 0 d
  exact ⟨degreePieceSplit x (surjective_app_snd_left x) (r.ofIso e), fun T =>
    isEquivalence_underlyingPullback_prod_ofPseudofunctorMap T _ fun _ _ =>
      isEquivalence_degreeSplitTrans_app x (surjective_app_snd_left x) _ _⟩

variable {T T' : Prestack k}
  {F : (Prestack.QCoh (Prestack.prod T (picardPrestack X).deRham) : SSet.{u + 1}) ⟶
    (Prestack.QCoh (Prestack.prod T' (picardPrestack X).deRham) : SSet.{u + 1})}

/-- **A functor that is an equivalence in each degree is an equivalence**: `F` commutes with the
restrictions to the parts of each degree, where the functors `F' d` are equivalences. -/
theorem isEquivalence_of_pieceRestriction
    (F' : ∀ d : ℤ,
      (Prestack.QCoh (Prestack.prod T (degreePiece X d).deRham) : SSet.{u + 1}) ⟶
        (Prestack.QCoh (Prestack.prod T' (degreePiece X d).deRham) : SSet.{u + 1}))
    (hF' : ∀ d, InfinityCat.IsEquivalence (F' d))
    (h : ∀ d, AreNaturallyEquivalent (F ≫ pieceRestriction T' X d)
      (pieceRestriction T X d ≫ F' d)) :
    InfinityCat.IsEquivalence F :=
  isEquivalence_of_factors (isEquivalence_piLift_pieceRestriction T X)
    (isEquivalence_piLift_pieceRestriction T' X) (Equiv.refl _) (fun d => F' d.down)
    (fun d => hF' d.down) fun d => h d.down

/-- The same test with the crystals of each degree carried to those of `J × B𝔾ₘ`: `F` commutes
with the restrictions, the restricted functors `F' d` commute with the splittings `G d`, and the
functors `Φ d` on the products with `(J × B𝔾ₘ)_dR` are equivalences. -/
theorem isEquivalence_of_degreeSplit {J : Over (Spec (CommRingCat.of k))}
    (G : ∀ d : ℤ, (degreePiece X d).toBasedCategory ⥤ᵇ (schemeTimesGm J).toBasedCategory)
    (hG : ∀ (d : ℤ) (S : Prestack k), InfinityCat.IsEquivalence (Prestack.underlyingPullback
      (Prestack.prod.map (𝟙 S) (ClassicalPrestack.deRhamMap (G d)))))
    (F' : ∀ d : ℤ,
      (Prestack.QCoh (Prestack.prod T (degreePiece X d).deRham) : SSet.{u + 1}) ⟶
        (Prestack.QCoh (Prestack.prod T' (degreePiece X d).deRham) : SSet.{u + 1}))
    (h : ∀ d, AreNaturallyEquivalent (F ≫ pieceRestriction T' X d)
      (pieceRestriction T X d ≫ F' d))
    (Φ : ℤ → ((Prestack.QCoh (Prestack.prod T (schemeTimesGm J).deRham) : SSet.{u + 1}) ⟶
      (Prestack.QCoh (Prestack.prod T' (schemeTimesGm J).deRham) : SSet.{u + 1})))
    (hΦ : ∀ d, InfinityCat.IsEquivalence (Φ d))
    (h' : ∀ d, AreNaturallyEquivalent
      (Prestack.underlyingPullback (Prestack.prod.map (𝟙 T) (ClassicalPrestack.deRhamMap (G d))) ≫
        F' d)
      (Φ d ≫ Prestack.underlyingPullback
        (Prestack.prod.map (𝟙 T') (ClassicalPrestack.deRhamMap (G d))))) :
    InfinityCat.IsEquivalence F := by
  refine isEquivalence_of_pieceRestriction X F' (fun d => ?_) h
  have := (hG d T).2.1
  have := (hG d T').2.1
  exact (hG d T).of_comp_left (((hΦ d).comp (hG d T')).of_areNaturallyEquivalent (h' d).symm)

end LanglandsTheory.Tori

end
