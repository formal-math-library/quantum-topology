import Canon.Bridge.Proofs.InfinityCat.Presheaves.LocallySmallYoneda
import Canon.Lemmas.InfinityCat.IndEquivalence.CompactCorepresented
import Canon.SatakeTheory.CardinalFilteredColimits

/-!
# Compact objects and the functors that they corepresent

Let `x` be an object of a quasi-category `C` with a Yoneda embedding, and let `Map(x, -)` be the
functor from `C` to spaces that `x` corepresents.  Then `x` is `κ`-compact exactly when
`Map(x, -)` preserves small `κ`-filtered colimits.

See more: Lurie, *Higher topos theory*, Definition 5.3.4.5.

## Main results

* `InfinityCat.isCardinalCompact_iff_isCardinalContinuous`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open FoundationalLemmas.SigmaInfinity

namespace InfinityCat

attribute [local instance] SSet.quasicategory_infinityCategoryOfSpaces

section

variable {A S : SSet.{u}} [Quasicategory A] [Quasicategory S]

/-- Let `e : x ⟶ G d` be a universal arrow and `c` a cocone.  The arrows from `d` to the values of
the diagram are all the arrows from `d` to the cocone, up to weak equivalence, exactly when this
holds for `x` and the image of `c` under `G`. -/
theorem IsUniversalArrow.isWeakEquivalence_legProj_map_iff {G : A ⟶ S} {x : S _⦋0⦌} {d : A _⦋0⦌}
    {e : Edge x (G.app _ d)} (he : IsUniversalArrow G e) {K : SSet.{u}} {p : K ⟶ A}
    (c : (coconeSpace p) _⦋0⦌) :
    SSet.IsWeakEquivalence (pullback.fst
      (comma.toProd (SSet.const (X := (Δ[0] : SSet.{u})) d) (coconeHomotopy c))
      ((Δ[0] : SSet.{u}) ◁ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 K))) ↔
    HigherCat.IsWeakEquivalence (pullback.fst
      (legProj x (coconeCylinder ((coconeSpaceMap G p).app _ c))) ι₀) := by
  obtain ⟨E, q, s, hq, hs, rfl⟩ : ∃ (E : SSet.{u}) (q : E ⟶ S) (s : E _⦋0⦌),
      leftFibrations q ∧ IsStronglyInitial s ∧ q.app _ s = x :=
    ⟨_, underObjects.base (𝟙 S) x, _, underObjects.leftFibrations_base _ _,
      isStronglyInitial_ofEdge_id x, underObjects.base_ofEdge _⟩
  obtain ⟨z, hz, f, hf⟩ := LeftClass.exists_edge_from hq rfl e
  obtain ⟨v, hvz, rfl⟩ : ∃ v : (pullback q G : SSet.{u}) _⦋0⦌,
      (pullback.fst q G).app _ v = z ∧ (pullback.snd q G).app _ v = d :=
    ⟨SSet.yonedaEquiv (pullback.lift (SSet.const z : Δ[0] ⟶ _) (SSet.const d)
      (by rw [const_comp, const_comp, hz])),
      by rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const],
      by rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, SSet.yonedaEquiv_const]⟩
  have hv : IsStronglyInitial v :=
    isStronglyInitial_pullback_of_edge hq hs v (f.ofEq rfl hvz.symm) e hf.symm he
  obtain ⟨h, hh⟩ : ∃ h, coconeCylinder c = h := ⟨_, rfl⟩
  obtain rfl : ι₀ ≫ h = p := by rw [← hh, ι₀_coconeCylinder]
  have h₁ : ι₁ ≫ h = SSet.const (coconeApex c) :=
    (congrArg (ι₁ ≫ ·) hh).symm.trans (ι₁_coconeCylinder c)
  rw [coconeCylinder_coconeSpaceMap, hh]
  obtain ⟨c', hc', -⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h ≫ G) (h ≫ G)
    (G.app _ (coconeApex c)) rfl (by rw [reassoc_of% h₁, const_comp])
  refine Iff.trans ?_ (isWeakEquivalence_legArrows_iff _ _ c' hc')
  refine Iff.trans ?_ (FurtherNotions.isWeakEquivalence_start_iff_of_isStronglyInitial c' hc' hq hs)
  refine (FurtherNotions.isWeakEquivalence_start_iff_of_isStronglyInitial c hh
    (MorphismProperty.of_isPullback (P := leftHornInclusions.{u}.rlp)
      (IsPullback.of_hasPullback q G) hq) hv).symm.trans ?_
  exact isWeakEquivalence_fst_iff_of_isPullback ((IsPullback.of_hasPullback
    (pullback.snd q G) (legMap h)).paste_horiz (IsPullback.of_hasPullback q G)) _

end

/-- An object is `κ`-compact exactly when the functor to spaces that it corepresents preserves small
`κ`-filtered colimits. -/
theorem IsUniversalArrow.isCardinalCompact_source_iff {A : SSet.{w + 1}} [Quasicategory A]
    {G : A ⟶ infinityCategoryOfSpaces.{w}} {d : A _⦋0⦌}
    {e : Edge kanComplexNerve.point.{w} (G.app _ d)} (he : IsUniversalArrow G e)
    {κ : Cardinal.{w}} (hκ : Cardinal.aleph0 ≤ κ) :
    SSet.IsCardinalCompact κ d ↔ SatakeTheory.IsCardinalContinuous κ G := by
  have hK₀ : ∀ {K : SSet.{w + 1}}, SSet.IsCardinalFiltered κ K →
      SSet.IsCardinalFiltered.{w} Cardinal.aleph0 K := fun hK =>
    ⟨hK.1, fun A q h => hK.2 A q (h.trans_le (Cardinal.lift_le.2 hκ))⟩
  refine ⟨fun hd K hKs p c hK hc => ?_, fun hG K hKs p c hK hc => ?_⟩
  · obtain ⟨h, y, h₀, hh⟩ := SatakeTheory.IndCompletion.hasColimitsOfShape_spaces hKs (p ≫ G)
    obtain ⟨c', hc', rfl⟩ := exists_coconeCylinder_eq (p := p ≫ G) h y h₀ hh.1
    have hcol : SSet.IsColimitCocone c' := InfinityCat.IsColimitCocone.sset (by rwa [hc'])
    obtain ⟨k⟩ := IsCardinalFiltered.nonempty_vertex le_rfl (hK₀ hK)
    obtain ⟨u, σ, h₂, h₀, h₁, hcolim⟩ :=
      exists_comparisonEdge (d := (coconeSpaceMap G p).app _ c) hcol
    have hdet : DetectsInvertible (C := infinityCategoryOfSpaces.{w}) {kanComplexNerve.point.{w}} :=
      DetectsInvertible.of_generates fun x => by
        obtain ⟨K, h, h₀, hh⟩ := exists_isColimitCocone_ι₀_eq_const_point x
        exact ⟨K, h, hh, fun k => by rw [h₀, SSet.const_app_vertex]; rfl⟩
    refine (mapsToColimit_iff G c).2 (hcolim (hdet u ?_))
    rintro _ rfl
    exact solvesBoxes_forget_of_witness _ k h₂ h₀ h₁
      (isWeakEquivalence_legProj c' (FurtherNotions.isCardinalCompact_point K hKs _ c' (hK₀ hK) hcol))
      ((he.isWeakEquivalence_legProj_map_iff c).1 (hd K hKs p c hK hc))
  · exact (he.isWeakEquivalence_legProj_map_iff c).2 (isWeakEquivalence_legProj _
      (FurtherNotions.isCardinalCompact_point K hKs _ _ (hK₀ hK) ((mapsToColimit_iff G c).1
        (hG K hKs p c hK hc))))

/-- **Compact objects by corepresented functors.**  Let `j` be a Yoneda embedding of `C`, so that
the value of the presheaf `j y` at `x` is the space of maps from `x` to `y`.  An object `x` of `C`
is `κ`-compact exactly when the functor `y ↦ (j y) x` that it corepresents preserves small
`κ`-filtered colimits. -/
theorem isCardinalCompact_iff_isCardinalContinuous {C : SSet.{w + 1}} [Quasicategory C]
    {j : C ⟶ presheaves.{w} C} (hj : InfinityFoundations.IsYonedaEmbedding j) {κ : Cardinal.{w}}
    (hκ : κ.IsRegular) (x : C _⦋0⦌) :
    SSet.IsCardinalCompact κ x ↔ SatakeTheory.IsCardinalContinuous κ
      (j ≫ SSet.evalAt infinityCategoryOfSpaces.{w} (opObjEquiv.symm x)) := by
  obtain ⟨el, -, h⟩ := hj.exists_elements
  obtain ⟨⟨η, -, hη⟩, -⟩ := h (opObjEquiv.symm x)
  exact hη.isCardinalCompact_source_iff hκ.1

end InfinityCat
