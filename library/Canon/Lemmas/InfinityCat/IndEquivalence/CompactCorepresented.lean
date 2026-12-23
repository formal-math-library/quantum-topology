import Canon.Lemmas.InfinityCat.Filtered.IndLeftExact
import Canon.Lemmas.InfinityCat.PresentableGenerators.Detection
import Canon.Lemmas.InfinityCat.PresentableTensor.InitialPullback
import Canon.Lemmas.InfinityCat.SquareBaseChange

/-!
# Functors represented by compact objects

A functor to spaces that a compact object represents preserves small filtered colimits.

## Main results

* `InfinityCat.IsUniversalArrow.mapsToColimit_of_isCardinalCompact`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FoundationalLemmas.SigmaInfinity

namespace InfinityCat

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

variable {A S : SSet.{u}} [Quasicategory A] [Quasicategory S]

/-- Let `e : x ⟶ G d` be a universal arrow.  The arrows from `x` to the values of a cocone and its
image are those from `d`, up to weak equivalence. -/
theorem IsUniversalArrow.isWeakEquivalence_legProj_map {G : A ⟶ S} {x : S _⦋0⦌} {d : A _⦋0⦌}
    {e : Edge x (G.app _ d)} (he : IsUniversalArrow G e) {K : SSet.{u}} {p : K ⟶ A}
    (c : (coconeSpace p) _⦋0⦌)
    (hc : SSet.IsWeakEquivalence (pullback.fst
      (comma.toProd (SSet.const (X := (Δ[0] : SSet.{u})) d) (coconeHomotopy c))
      ((Δ[0] : SSet.{u}) ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K)))) :
    HigherCat.IsWeakEquivalence (pullback.fst
      (legProj x (coconeCylinder ((coconeSpaceMap G p).app _ c))) ι₀) := by
  obtain ⟨E, q, s, hq, hs, rfl⟩ : ∃ (E : SSet.{u}) (q : E ⟶ S) (s : E _⦋0⦌),
      leftFibrations q ∧ IsStronglyInitial s ∧ q.app _ s = x :=
    ⟨_, underObjects.base (𝟙 S) x, _, underObjects.leftFibrations_base _ _,
      isStronglyInitial_ofEdge_id x, underObjects.base_ofEdge _⟩
  obtain ⟨z, hz, f, hf⟩ := LeftClass.exists_edge_from hq rfl e
  -- the vertex of the base change along `G`
  obtain ⟨v, hvz, rfl⟩ : ∃ v : (pullback q G : SSet.{u}) _⦋0⦌,
      (pullback.fst q G).app _ v = z ∧ (pullback.snd q G).app _ v = d :=
    ⟨SSet.yonedaEquiv (pullback.lift (SSet.const z : Δ[0] ⟶ _) (SSet.const d)
      (by rw [const_comp, const_comp, hz])),
      by rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const],
      by rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]⟩
  have hv : IsStronglyInitial v :=
    isStronglyInitial_pullback_of_edge hq hs v (f.ofEq rfl hvz.symm) e hf.symm he
  -- the cocone
  obtain ⟨h, hh⟩ : ∃ h, coconeCylinder c = h := ⟨_, rfl⟩
  obtain rfl : ι₀ ≫ h = p := by rw [← hh, ι₀_coconeCylinder]
  have h₁ : ι₁ ≫ h = SSet.const (coconeApex c) :=
    (congrArg (ι₁ ≫ ·) hh).symm.trans (ι₁_coconeCylinder c)
  rw [coconeCylinder_coconeSpaceMap, hh]
  obtain ⟨c', hc', -⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h ≫ G) (h ≫ G)
    (G.app _ (coconeApex c)) rfl (by rw [reassoc_of% h₁, const_comp])
  refine (isWeakEquivalence_legArrows_iff _ _ c' hc').1
    ((FurtherNotions.isWeakEquivalence_start_iff_of_isStronglyInitial c' hc' hq hs).1 ?_)
  have hw := (FurtherNotions.isWeakEquivalence_start_iff_of_isStronglyInitial c hh
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (IsPullback.of_hasPullback q G) hq) hv).2 hc
  exact (isWeakEquivalence_fst_iff_of_isPullback ((IsPullback.of_hasPullback
    (pullback.snd q G) (legMap h)).paste_horiz (IsPullback.of_hasPullback q G)) _).1 hw

/-- **Functors represented by compact objects preserve small filtered colimits.** -/
theorem IsUniversalArrow.mapsToColimit_of_isCardinalCompact {A : SSet.{u + 1}} [Quasicategory A]
    {G : A ⟶ infinityCategoryOfSpaces.{u}} {d : A _⦋0⦌}
    {e : Edge kanComplexNerve.point.{u} (G.app _ d)} (he : IsUniversalArrow G e)
    (hd : SSet.IsCardinalCompact.{u} Cardinal.aleph0 d) {K : SSet.{u + 1}}
    (hKs : ∀ n, Small.{u} (K.obj n)) {p : K ⟶ A} {c : (coconeSpace p) _⦋0⦌}
    (hK : SSet.IsCardinalFiltered.{u} Cardinal.aleph0 K) (hc : SSet.IsColimitCocone c) :
    MapsToColimit G c := by
  obtain ⟨h, y, h₀, hh⟩ := SatakeTheory.IndCompletion.hasColimitsOfShape_spaces hKs (p ≫ G)
  obtain ⟨c', hc', rfl⟩ := exists_coconeCylinder_eq (p := p ≫ G) h y h₀ hh.1
  have hcol : SSet.IsColimitCocone c' := InfinityCat.IsColimitCocone.sset (by rwa [hc'])
  obtain ⟨k⟩ := IsCardinalFiltered.nonempty_vertex le_rfl hK
  obtain ⟨u, σ, h₂, h₀, h₁, hcolim⟩ :=
    exists_comparisonEdge (d := (coconeSpaceMap G p).app _ c) hcol
  have hdet : DetectsInvertible (C := infinityCategoryOfSpaces.{u}) {kanComplexNerve.point.{u}} :=
    DetectsInvertible.of_generates fun x => by
      obtain ⟨K, h, h₀, hh⟩ := exists_isColimitCocone_ι₀_eq_const_point x
      exact ⟨K, h, hh, fun k => by rw [h₀, SSet.const_app_vertex]; rfl⟩
  refine (mapsToColimit_iff G c).2 (hcolim (hdet u ?_))
  rintro _ rfl
  exact solvesBoxes_forget_of_witness _ k h₂ h₀ h₁
    (isWeakEquivalence_legProj c' (FurtherNotions.isCardinalCompact_point K hKs _ c' hK hcol))
    (he.isWeakEquivalence_legProj_map c (hd K hKs p c hK hc))

end InfinityCat
