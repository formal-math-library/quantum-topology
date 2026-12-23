import Canon.Lemmas.DerivedGeometry.MappingPrestack.ProductExtension
import Canon.Lemmas.InfinityCat.ReflectiveRestriction
import Canon.Lemmas.LanglandsSpectral.SL.SectionRestriction

/-!
# Descent of relative sections to a part of the family

Restriction of relative sections along `j : Z' ⟶ Z` is, on maps out of `T`, restriction of maps out
of the triples of `T` to those with end in `Z'`.  So it is a trivial fibration when that restriction
is one at every point of the base.

## Main results

* `LanglandsSpectral.curriedMap_restrictEnds`: restriction, on spaces of maps.
* `LanglandsSpectral.rlp_restrictEnds_of_restricts`: the trivial fibration.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

variable {K Z Z' W W' : SSet.{u}} {z : Z ⟶ K} {z' : Z' ⟶ K} {p : W ⟶ Z} {p' : W' ⟶ Z'}
  {j : Z' ⟶ Z} {i : W' ⟶ W}

/-- A simplex of maps into a base change, as a simplex of maps into the original. -/
theorem mapOverIsoOfIsPullback_hom_app_val {S T E E' V : SSet.{u}} {t : E' ⟶ E} {g' : E' ⟶ S}
    {g : E ⟶ T} {r : S ⟶ T} (sq : IsPullback t g' g r) (q : V ⟶ S) {n : SimplexCategoryᵒᵖ}
    (x : (mapOver q g').obj n) :
    ((mapOverIsoOfIsPullback sq q).hom.app n x).1 = x.1 ≫ t := by
  change (V ◁ SSet.yonedaEquiv.symm x) ≫ mapOver.ev q g' ≫ t = x.1 ≫ t
  rw [← Category.assoc, mapOver.whiskerLeft_yonedaEquiv_symm_ev]

/-- The map out of triples of a simplex of maps into the sections. -/
theorem curriedMap_app_val (z : Z ⟶ K) (p : W ⟶ Z) (T : Over K) {n : SimplexCategoryᵒᵖ}
    (h : (mapOver T.hom (endsPushforward z p).hom).obj n) :
    ((endsPushforward.curriedMap z p T).app n h).1 =
      mappingFibration.cylinderTriple T.hom z _ ≫
        endsPushforward.adjunctMap (endsPushforward.cylinderHom h) :=
  rfl

/-- Restriction of sections, read on the spaces of maps out of triples. -/
theorem curriedMap_restrictEnds (hz : j ≫ z = z') (sq : IsPullback i p' p j) (T : Over K) :
    mapOver.postcomp T.hom (restrictEnds hz sq).left (Over.w (restrictEnds hz sq)) ≫
        endsPushforward.curriedMap z' p' T ≫
        (mapOverIsoOfIsPullback sq (tripleEnd T.hom z')).hom =
      endsPushforward.curriedMap z p T ≫
        mapOver.precomp (endMap T.hom j hz) (endMap_end T.hom j hz) p := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun h ↦ ?_
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine Subtype.ext ?_
  rw [mapOverIsoOfIsPullback_hom_app_val]
  refine Eq.trans ?_ (congrArg (endMap T.hom j hz ▷ _ ≫ ·) (curriedMap_app_val z p T h)).symm
  rw [curriedMap_app_val]
  let A := SSet.stdSimplex.obj n.unop
  let f := endsPushforward.cylinderHom h
  have e : endsPushforward.cylinderHom
      ((mapOver.postcomp T.hom (restrictEnds hz sq).left (Over.w (restrictEnds hz sq))).app n h) =
        f ≫ restrictEnds hz sq := Over.OverMorphism.ext rfl
  rw [e, Category.assoc]
  refine (congrArg (_ ≫ ·) (adjunctMap_restrictEnds hz sq f)).trans ?_
  rw [← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ endsPushforward.adjunctMap f) (cylinderTriple_endMap T.hom j hz A)

/-- Restriction of sections is a trivial fibration when restriction of maps out of the triples
at every point to those with end in the part is one. -/
theorem rlp_restrictEnds_of_restricts [SSet.Quasicategory K] [Mono j] (hz : j ≫ z = z')
    (sq : IsPullback i p' p j) (hp : SSet.leftFibrations p)
    (h : ∀ y : K _⦋0⦌, LeftLocalization.Restricts
      (Over.homMk (endMap (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K) j hz) (endMap_end _ j hz) :
        Over.mk (tripleEnd (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K) z' ≫ j) ⟶
          Over.mk (tripleEnd (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K) z)) (Over.mk p)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (restrictEnds hz sq).left := by
  refine (leftFibrations_restrictEnds hz sq hp).rlp_monomorphisms_of_fibres fun t n u hu ↦ ?_
  let y : K _⦋0⦌ := (endsPushforward z' p').hom.app _ t
  let T : Over K := Over.mk (SSet.const y : (Δ[0] : SSet.{u}) ⟶ K)
  let r := mapOver.postcomp T.hom (restrictEnds hz sq).left (Over.w (restrictEnds hz sq))
  have e : Arrow.mk r ≅ Arrow.mk (mapOver.precomp (endMap T.hom j hz) (endMap_end T.hom j hz) p) :=
    Arrow.isoMk (asIso (endsPushforward.curriedMap z p T))
      (asIso (endsPushforward.curriedMap z' p' T) ≪≫
        mapOverIsoOfIsPullback sq (tripleEnd T.hom z'))
      (curriedMap_restrictEnds hz sq T).symm
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp r :=
    (MorphismProperty.arrow_mk_iso_iff _ e).2 (h y)
  have hy : u ≫ (endsPushforward z p).hom = SSet.const y := by
    rw [← Over.w (restrictEnds hz sq), ← Category.assoc, hu, SSet.const_comp]
  have sq' : CommSq
      (mapOver.curry T.hom _ (snd _ _ ≫ u) (by
        rw [Category.assoc, hy]; exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm))
      (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι r
      (mapOver.curry T.hom _ (SSet.const t) (by
        rw [SSet.const_comp]; exact (SSet.comp_const _ _).symm)) := ⟨by
    apply mapOver.hom_ext
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_postcomp_ev,
      ← Category.assoc, mapOver.whiskerLeft_curry_ev, Category.assoc, hu,
      MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_curry_ev,
      SSet.comp_const, SSet.comp_const]⟩
  have := hr _ (MorphismProperty.monomorphisms.infer_property
    (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι)
  let w := lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) (𝟙 _) ≫
    (T.left ◁ sq'.lift) ≫ mapOver.ev T.hom (endsPushforward z p).hom
  refine ⟨w, ?_, ?_⟩
  · have hl : ((∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι ≫
        lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) (𝟙 _)) =
        lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
          (T.left ◁ (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
      · change (_ ≫ lift _ _) ≫ snd _ _ = (lift _ _ ≫ (Δ[0] ◁ _)) ≫ snd _ _
        simp
    rw [← Category.assoc, hl, Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
      sq'.fac_left, mapOver.whiskerLeft_curry_ev]
    exact (lift_snd_assoc _ _ _).trans (Category.id_comp u)
  · have hlr : (T.left ◁ sq'.lift) ≫ mapOver.ev T.hom (endsPushforward z p).hom ≫
        (restrictEnds hz sq).left = SSet.const t := by
      rw [← mapOver.whiskerLeft_postcomp_ev T.hom _ (Over.w (restrictEnds hz sq)),
        ← MonoidalCategory.whiskerLeft_comp_assoc, sq'.fac_right, mapOver.whiskerLeft_curry_ev]
    rw [Category.assoc, Category.assoc, hlr, SSet.comp_const]

end LanglandsSpectral

end
