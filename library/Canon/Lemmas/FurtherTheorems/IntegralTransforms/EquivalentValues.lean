import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.FullSubfamily
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Operators.PointwiseTensor
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Equivalent objects

Naturally equivalent functors have equivalent values, an equivalence is surjective on equivalence
classes of objects and injective there, and a set of objects closed under the ends of coCartesian
edges is closed under equivalences.

## Main results

* `FurtherTheorems.IntegralTransforms.exists_app_iso_of_isEquivalence`
* `FurtherTheorems.IntegralTransforms.nonempty_iso_of_isEquivalence`
* `FurtherTheorems.IntegralTransforms.mem_of_isPushforwardClosed`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat

namespace FurtherTheorems.IntegralTransforms

section Equivalence

variable {X Y : SSet.{u}} {f : X ⟶ Y}

/-- Each object of the target of an equivalence is equivalent to a value. -/
theorem exists_app_iso_of_isEquivalence (hf : IsEquivalence f) (y : Y _⦋0⦌) :
    ∃ x, Nonempty (hoObj (f.app _ x) ≅ hoObj y) := by
  have := isEquivalence_hoFunctor_map hf
  exact ⟨((hoFunctor.map f).toFunctor.objPreimage (hoObj y)).as.as,
    ⟨(hoFunctor.map f).toFunctor.objObjPreimageIso (hoObj y)⟩⟩

/-- Objects with equivalent values under an equivalence are equivalent. -/
theorem nonempty_iso_of_isEquivalence (hf : IsEquivalence f) {x x' : X _⦋0⦌}
    (i : hoObj (f.app _ x) ≅ hoObj (f.app _ x')) : Nonempty (hoObj x ≅ hoObj x') := by
  have := isEquivalence_hoFunctor_map hf
  exact ⟨(hoFunctor.map f).toFunctor.preimageIso i⟩

end Equivalence

/-- Pairs of equivalent objects are equivalent. -/
theorem nonempty_iso_pair {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y] {x x' : X _⦋0⦌}
    {y y' : Y _⦋0⦌} (i : hoObj x ≅ hoObj x') (j : hoObj y ≅ hoObj y') :
    Nonempty (hoObj (X := X ⊗ Y) (x, y) ≅ hoObj (X := X ⊗ Y) (x', y')) := by
  have := quasicategory_tensorObj X Y
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  obtain ⟨f, hf⟩ := exists_isInvertibleEdge_of_iso j
  have h : InfinityCat.IsInvertibleEdge (LocalizationExistence.pairEdge e f) :=
    Operators.isInvertibleEdge_of_fst_snd _ he hf
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 h)
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- Naturally equivalent functors have equivalent values. -/
theorem _root_.InfinityCat.AreNaturallyEquivalent.nonempty_hoObj_iso {X Y : SSet.{u}}
    [Quasicategory Y] {f g : X ⟶ Y} (h : AreNaturallyEquivalent f g) (x : X _⦋0⦌) :
    Nonempty (hoObj (f.app _ x) ≅ hoObj (g.app _ x)) := by
  obtain ⟨v, hv⟩ := h.exists_edge x
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1 hv)
  exact ⟨@asIso _ _ _ _ _ this⟩

/-- A set closed under pushforward is closed under equivalences. -/
theorem mem_of_isPushforwardClosed {X B : SSet.{u}} {q : X ⟶ B} [Quasicategory X] [Quasicategory B]
    (hq : InnerFibration q) {P : Set (X _⦋0⦌)} (hP : IsPushforwardClosed q P) {x y : X _⦋0⦌}
    (i : hoObj x ≅ hoObj y) (hx : x ∈ P) : y ∈ P := by
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i
  have h := hP e.edge
    (isCoCartesianEdge_of_isInvertibleEdge hq e ((isInvertibleEdge_iff_edge _).1 he))
  rw [e.src_eq, e.tgt_eq] at h
  exact h hx

end FurtherTheorems.IntegralTransforms
