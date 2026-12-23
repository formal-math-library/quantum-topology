import Canon.Lemmas.InfinityCat.PointwiseAdjoint.MapsOver
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsClasses

/-!
# The map of lifts of a map out of a base change

A map `c : P' ⟶ Z` over `K'` out of the base change of `q : P ⟶ K` along `f : K' ⟶ K` sends lifts
of `z : T ⟶ K` to `P` to lifts of any `z' : T' ⟶ K'` over it to `Z`: base change, then compose.
This is natural in the source.

## Main definitions and results

* `LanglandsSpectral.liftsAlong`: the map of lifts.
* `LanglandsSpectral.exists_mapOverVertex_liftsAlong`: its value at a lift.
* `LanglandsSpectral.precomp_liftsAlong`: naturality.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {K K' P P' Z T T' U U' : SSet.{u}} {f : K' ⟶ K} {q : P ⟶ K} {q' : P' ⟶ K'}
  {gP : P' ⟶ P} (sqP : IsPullback gP q' q f) {r : Z ⟶ K'} (c : P' ⟶ Z) (hc : c ≫ r = q')
  {z : T ⟶ K} {z' : T' ⟶ K'} {g : T' ⟶ T} (w : z' ≫ f = g ≫ z)

/-- Base change of a lift, followed by `c`. -/
def liftsAlong : mapOver z q ⟶ mapOver z' r :=
  mapOver.curry z' r
    (sqP.lift (g ▷ _ ≫ mapOver.ev z q) (fst _ _ ≫ z')
      (by rw [Category.assoc, mapOver.ev_comp, whiskerRight_fst_assoc, Category.assoc, w]) ≫ c)
    (by rw [Category.assoc, hc, sqP.lift_snd])

/-- The base change of a lift is followed by `c`. -/
theorem exists_mapOverVertex_liftsAlong (l : (mapOver z q) _⦋0⦌) :
    ∃ l' : T' ⟶ P', l' ≫ q' = z' ∧ l' ≫ gP = g ≫ mapOverVertex l ∧
      mapOverVertex ((liftsAlong sqP c hc w).app _ l) = l' ≫ c := by
  have hev : ∀ {A B C : SSet.{u}} {p : A ⟶ C} {m : B ⟶ C} (x : (mapOver p m) _⦋0⦌),
      lift (𝟙 A) (SSet.const x) ≫ mapOver.ev p m = mapOverVertex x := fun {A B C p m} x => by
    have h := mapOver.whiskerLeft_yonedaEquiv_symm_ev (p := p) (q := m) x
    rw [mapOverVertex, ← h, lift_whiskerLeft_assoc, SSet.yonedaEquiv_symm_zero, const_comp]
    rfl
  refine ⟨sqP.lift (g ≫ mapOverVertex l) z'
    (by rw [Category.assoc, mapOverVertex_comp, w]), sqP.lift_snd _ _ _, sqP.lift_fst _ _ _, ?_⟩
  rw [← hev, ← const_comp, ← lift_whiskerLeft_assoc, liftsAlong, mapOver.whiskerLeft_curry_ev,
    ← Category.assoc]
  refine congrArg (· ≫ c) (sqP.hom_ext ?_ ?_)
  · rw [Category.assoc, sqP.lift_fst, sqP.lift_fst, lift_whiskerRight_assoc, Category.id_comp,
      ← hev, comp_lift_assoc, Category.comp_id, comp_const]
  · rw [Category.assoc, sqP.lift_snd, sqP.lift_snd, lift_fst_assoc, Category.id_comp]

/-- The map of lifts is natural in the source. -/
theorem precomp_liftsAlong {y : U ⟶ K} {y' : U' ⟶ K'} {gU : U' ⟶ U} (v : y' ≫ f = gU ≫ y)
    (e : U ⟶ T) (he : e ≫ z = y) (e' : U' ⟶ T') (he' : e' ≫ z' = y') (hee : e' ≫ g = gU ≫ e) :
    mapOver.precomp e he q ≫ liftsAlong sqP c hc v =
      liftsAlong sqP c hc w ≫ mapOver.precomp e' he' r := by
  refine mapOver.hom_ext _ _ ?_
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, liftsAlong, mapOver.whiskerLeft_curry_ev,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, mapOver.whiskerLeft_precomp_ev,
    whisker_exchange_assoc, liftsAlong, mapOver.whiskerLeft_curry_ev, ← Category.assoc,
    ← Category.assoc]
  refine congrArg (· ≫ c) (sqP.hom_ext ?_ ?_)
  · rw [Category.assoc, sqP.lift_fst, Category.assoc, sqP.lift_fst, whisker_exchange_assoc,
      mapOver.whiskerLeft_precomp_ev, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hee]
  · rw [Category.assoc, sqP.lift_snd, Category.assoc, sqP.lift_snd, whiskerLeft_fst_assoc,
      whiskerRight_fst_assoc, he']

end LanglandsSpectral

end
