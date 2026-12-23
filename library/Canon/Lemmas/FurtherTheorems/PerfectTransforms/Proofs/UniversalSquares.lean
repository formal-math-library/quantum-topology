import Canon.Bridge.Proofs.InfinityCat.Equivalence.ColimitGenerated
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.Yoneda
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowStable
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues
import Canon.Lemmas.LanglandsSpectral.SL.FullInclusionUniversal

/-!
# Universal arrows along a square with a fully faithful side

In a strict square from `G` to `G'` whose side between the sources of the functors is an equivalence
and whose side between their targets is fully faithful, an arrow is universal for `G` exactly when
its image is universal for `G'`, and a universal arrow out of an image comes from one.

## Main results

* `FurtherTheorems.PerfectTransforms.isUniversalArrow_carriedEdge_iff`
* `FurtherTheorems.PerfectTransforms.exists_isUniversalArrow_of_square`
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open SSet.Truncated (HomotopyCategory)

namespace FurtherTheorems.PerfectTransforms

variable {C D C' D' : SSet.{u}} [Quasicategory C] [Quasicategory D] [Quasicategory C']
  [Quasicategory D'] {G : D ⟶ C} {G' : D' ⟶ C'} {w : C ⟶ C'} {z : D ⟶ D'}
  (h : G ≫ w = z ≫ G') (hz : IsEquivalence z) (hw : InfinityCat.IsFullyFaithful w)

include hz hw

/-- **Universal arrows along a square** with an equivalence and a fully faithful side. -/
theorem isUniversalArrow_carriedEdge_iff {c : C _⦋0⦌} {d : D _⦋0⦌} (a : Edge c (G.app _ d)) :
    IsUniversalArrow G' (carriedEdge h a) ↔ IsUniversalArrow G a := by
  have key : ∀ {H : D ⟶ C'} (_ : G ≫ w = H) (e : Edge (w.app _ c) (H.app _ d)),
      e.edge = w.app _ a.edge → (IsUniversalArrow H e ↔ IsUniversalArrow G a) := by
    rintro H rfl e he
    obtain rfl : e = a.map w := Edge.ext he
    exact ⟨fun hu => hu.of_map_fullyFaithful hw,
      fun hu => LanglandsSpectral.isUniversalArrow_map_fullyFaithful hu hw⟩
  refine Iff.trans ⟨fun hu => ?_, fun hu => ?_⟩ (key h (carriedEdge h a) rfl)
  · exact FurtherTheory.AnimatedEquivalence.isUniversalArrow_comp_of_isFullyFaithful
      hz.isFullyFaithful_mapSpace hu _ rfl
  · exact hu.of_isEquivalence_comp hz

include h in
/-- **A universal arrow out of an image** comes from a universal arrow. -/
theorem exists_isUniversalArrow_of_square {c : C _⦋0⦌} {d' : D' _⦋0⦌}
    {a' : Edge (w.app _ c) (G'.app _ d')} (ha' : IsUniversalArrow G' a') :
    ∃ (d : D _⦋0⦌) (a : Edge c (G.app _ d)), IsUniversalArrow G a := by
  obtain ⟨-, -, k, -, h₂⟩ := id hz
  obtain ⟨g, hg⟩ := (AreNaturallyEquivalent.symm h₂).exists_edge d'
  let d := k.app _ d'
  have hd : G'.app _ (z.app _ d) = w.app _ (G.app _ d) := (app_app_of_square h d).symm
  obtain ⟨b, hb⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk a'.toTruncated ≫
    HomotopyCategory.homMk (g.map G').toTruncated)
  obtain ⟨a, ha⟩ :=
    exists_edge_homMk_map_eq w (isFullyFaithful_iff.1 hw c (G.app _ d)) (b.ofEq rfl hd)
  have key : ∀ {t : C' _⦋0⦌} (ht : t = w.app _ (G.app _ d)) (b e : Edge (w.app _ c) t),
      e.edge = (a.map w).edge → HomotopyCategory.homMk (a.map w).toTruncated =
        HomotopyCategory.homMk (b.ofEq rfl ht).toTruncated →
      HomotopyCategory.homMk b.toTruncated = HomotopyCategory.homMk e.toTruncated := by
    rintro _ rfl b e he hab
    obtain rfl : e = a.map w := Edge.ext he
    exact hab.symm
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a' (g.map G') (carriedEdge h a)).2
    (hb.symm.trans (key hd b (carriedEdge h a) rfl ha))
  exact ⟨d, a, (isUniversalArrow_carriedEdge_iff h hz hw a).1 (ha'.of_isInvertibleEdge g hg s)⟩

end FurtherTheorems.PerfectTransforms
