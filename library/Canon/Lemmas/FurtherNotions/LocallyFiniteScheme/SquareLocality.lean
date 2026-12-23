import Canon.Lemmas.DerivedGeometry.AffineMorphism.LocallyAffineDiagonal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LocalisationPush
import Canon.Lemmas.DerivedGeometry.Postnikov.MemberLocality
import Canon.Lemmas.InfinityCat.DiagramPointsLocal
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.CospanDescent
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.FullReflection
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.SquareFamily

/-!
# Locality along the squares of two localisations

Let `r` be a function on the points of a left fibration.  Localising at `r` and at `1 - r` gives a
square at every point: the point, its two localisations, and the localisation at both.  Left
fibrations with descent along covers by basic opens are local along these squares.

## Main results

* `FurtherNotions.LocallyFiniteScheme.restricts_squares`: locality along the squares.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
  InfinityCat InfinityCat.LeftLocalization DerivedGeometry
open SSet (ι₀ ι₁)

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

variable {k : Type u} [CommRing k] {B T : SSet.{u + 1}} {π : B ⟶ nerve (CommAlgCat.{u} k)}
  {U V : T ⊗ Δ[1] ⟶ T}

/-- **Locality along the squares of two localisations.** When the arrows of two families are
localisations at a function and at its complement, a left fibration with descent along covers by
basic opens is local along their squares. -/
theorem restricts_squares [SSet.Quasicategory B] [SSet.Quasicategory T] {q : T ⟶ B}
    (hq : SSet.leftFibrations q) {r : ∀ x, pointRing π q x} (hr : IsNaturalElement π q r)
    (hU : ι₀ ≫ U = 𝟙 T) (hV : ι₀ ≫ V = 𝟙 T)
    (hUr : ∀ {x y : T _⦋0⦌} (e : SSet.Edge x y),
      e.edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ U) →
        IsLocalisationAt π (e.map q) (r x))
    (hVr : ∀ {x y : T _⦋0⦌} (e : SSet.Edge x y),
      e.edge = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ V) →
        IsLocalisationAt π (e.map q) (1 - r x : pointRing π q x))
    {W : Over B} (hW : SSet.leftFibrations W.hom) (hd : HasBasicDescent π W.hom) (t : T _⦋0⦌) :
    Restricts (diagramAt (squares U V ≫ q)
      (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan)) t) W := by
  have := mono_nerveMap_shapeIncl.{u} WalkingCospan
  obtain ⟨i, hi, hit⟩ := exists_isStronglyInitial_sliceEnd t
  have ht : SSet.leftAnodyne (SSet.const (corner.{u} .star) : (Δ[0] : SSet.{u + 1}) ⟶ _) :=
    leftAnodyne_const_asSmall WithInitial.starInitial
  have hp : SSet.leftFibrations (sliceEnd t ≫ q) :=
    SSet.leftHornInclusions.rlp.comp_mem _ _ (leftFibrations_sliceEnd t) hq
  let r' : ∀ z : (slice t) _⦋0⦌, pointRing π (sliceEnd t ≫ q) z := fun z => r ((sliceEnd t).app _ z)
  have hr' : IsNaturalElement π (sliceEnd t ≫ q) r' := fun e => hr (e.map (sliceEnd t))
  -- the square as one of arrows out of `t`
  obtain ⟨σ, hσ₀, hσ⟩ : ∃ σ : squareShape.{u} ⟶ slice t,
      SSet.const (corner .star) ≫ σ = (SSet.const i : (Δ[0] : SSet.{u + 1}) ⟶ _) ∧
        σ ≫ sliceEnd t = lift (𝟙 _) (SSet.const t) ≫ squares U V := by
    have sq : CommSq (SSet.const i : (Δ[0] : SSet.{u + 1}) ⟶ _) (SSet.const (corner .star))
        (sliceEnd t) (lift (𝟙 _) (SSet.const t) ≫ squares U V) := ⟨by
      rw [SSet.const_comp, SSet.const_comp, hit, app_corner, atCorner_star hU hV]
      rfl⟩
    have : HasLiftingProperty (SSet.const (corner.{u} .star) : (Δ[0] : SSet.{u + 1}) ⟶ _)
        (sliceEnd t) := ht _ (leftFibrations_sliceEnd t)
    exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩
  rw [SSet.const_comp] at hσ₀
  obtain rfl : σ.app _ (corner .star) = i := by
    have := congrArg (fun F : (Δ[0] : SSet.{u + 1}) ⟶ slice t =>
      F.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) hσ₀
    simpa using this
  have he : ∀ {i j : WithInitial WalkingCospan} (f : i ⟶ j),
      (((side f).map σ).map (sliceEnd t)).edge =
        (lift (𝟙 _) (SSet.const t) ≫ squares U V).app _ (side f).edge := fun f =>
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ (op ⦋1⦌)) _
  -- the localisations along its sides
  have hl : IsLocalisationAt π (((side (WithInitial.homTo WalkingCospan.left)).map σ).map
      (sliceEnd t ≫ q)) (r' (σ.app _ (corner .star))) :=
    hUr _ ((he _).trans ((squares_side_left hV t).trans (by rw [hit])))
  have hr₁ : IsLocalisationAt π (((side (WithInitial.homTo WalkingCospan.right)).map σ).map
      (sliceEnd t ≫ q)) (1 - r' (σ.app _ (corner .star)) : pointRing π (sliceEnd t ≫ q) _) :=
    hVr _ ((he _).trans ((squares_side_right hU t).trans (by rw [hit])))
  have ho : IsLocalisationAt π (((side (WithInitial.incl.map WalkingCospan.Hom.inl)).map σ).map
      (sliceEnd t ≫ q)) (1 - r' (σ.app _ (corner (.of .left))) : pointRing π (sliceEnd t ≫ q) _) :=
    hVr _ ((he _).trans ((squares_side_one t).trans (by
      rw [← atCorner_left hV, ← app_corner, ← hσ]
      rfl)))
  have hu : ∀ {x y : (slice t) _⦋0⦌} {s : ∀ z, pointRing π (sliceEnd t ≫ q) z}
      (_ : IsNaturalElement π _ s) (e : SSet.Edge x y)
      (_ : IsLocalisationAt π (e.map (sliceEnd t ≫ q)) (s x)), y ∈ unitLocus π _ s :=
    fun {x y s} hs e h => by
      change IsUnit (s y)
      rw [← hs e]
      exact h.isUnit
  have il := hl.isStronglyInitial_push hp hr' (hx := Set.mem_univ _) (isStronglyInitial_univ hi) _
    ⟨Set.mem_univ _, hu hr' _ hl⟩
  have ir := hr₁.isStronglyInitial_push hp hr'.one_sub (hx := Set.mem_univ _)
    (isStronglyInitial_univ hi) _ ⟨Set.mem_univ _, hu hr'.one_sub _ hr₁⟩
  have hlu : σ.app _ (corner (.of .left)) ∈ Set.univ ∩ unitLocus π _ r' :=
    ⟨Set.mem_univ _, hu hr' _ hl⟩
  have io := ho.isStronglyInitial_push hp hr'.one_sub (hx := hlu) il _
    ⟨⟨Set.mem_univ _, hr'.mem_unitLocus_of_edge
      ((side (WithInitial.incl.map WalkingCospan.Hom.inl)).map σ) hlu.2⟩, hu hr'.one_sub _ ho⟩
  have key : ∀ {P Q : Set ((slice t) _⦋0⦌)} {y : (slice t) _⦋0⦌}
      {h : y ∈ (fullSubcomplex (slice t) P).obj (op ⦋0⦌)} (_ : P = Q)
      (_ : IsStronglyInitial (X := (fullSubcomplex (slice t) P : SSet.{u + 1})) ⟨y, h⟩),
      ∃ h, IsStronglyInitial (X := (fullSubcomplex (slice t) Q : SSet.{u + 1})) ⟨y, h⟩ := by
    intro P Q y h e h'
    subst e
    exact ⟨_, h'⟩
  exact restricts_cospan_of_union hW (sliceEnd t ≫ q)
    (P₁ := unitLocus π _ r') (P₂ := unitLocus π _ fun x => 1 - r' x)
    hr'.mem_unitLocus_of_edge (IsNaturalElement.mem_unitLocus_of_edge hr'.one_sub)
    (restricts_union_unitLocus hW hd hp hr') σ ht hi
    (nerveMap (DerivedGeometry.shapeIncl.{u} WalkingCospan)) (key (Set.univ_inter _) il)
    (key (Set.univ_inter _) ir) (key (by rw [Set.univ_inter]) io) (congrArg (· ≫ q) hσ)

end FurtherNotions.LocallyFiniteScheme
