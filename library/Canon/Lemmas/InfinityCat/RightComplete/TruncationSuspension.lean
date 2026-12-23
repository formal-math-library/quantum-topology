import Canon.Lemmas.InfinityCat.RightComplete.TruncationUniversal
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget
import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts

/-!
# Suspension shifts truncation edges

For a t-structure on a stable infinity-category, the suspension of an arrow is a truncation edge at
`k` exactly when the arrow is one at `k + 1`.

## Main results

* `InfinityCat.IsSuspension.mem_connectiveFrom_iff`: suspension raises degrees.
* `InfinityCat.isTruncationEdge_suspension_iff`: suspension shifts truncation edges.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- An equivalence of categories detects the maps that induce bijections on the maps from given
objects. -/
theorem bijective_comp_map_iff {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    [F.IsEquivalence] {W : Set B} (hW : ∀ {v w : B}, (v ≅ w) → v ∈ W → w ∈ W) {x y : A}
    (f : x ⟶ y) :
    (∀ w ∈ W, Function.Bijective fun g : w ⟶ F.obj x => g ≫ F.map f) ↔
      ∀ a, F.obj a ∈ W → Function.Bijective fun g : a ⟶ x => g ≫ f := by
  have key : ∀ a, (Function.Bijective fun g : F.obj a ⟶ F.obj x => g ≫ F.map f) ↔
      Function.Bijective fun g : a ⟶ x => g ≫ f := fun a => by
    rw [← Function.Bijective.of_comp_iff _ ⟨F.map_injective (X := a) (Y := x), F.map_surjective⟩,
      ← Function.Bijective.of_comp_iff' ⟨F.map_injective (X := a) (Y := y), F.map_surjective⟩]
    exact iff_of_eq (congrArg Function.Bijective (funext fun g => (F.map_comp g f).symm))
  refine ⟨fun h a ha => (key a).1 (h _ ha), fun h w hw => ?_⟩
  let i := F.objObjPreimageIso w
  have hi := (key _).2 (h (F.objPreimage w) (hW i.symm hw))
  refine ⟨fun g g' e => (cancel_epi i.hom).1 (hi.1 ?_), fun g => ?_⟩
  · simpa using e
  · obtain ⟨g', hg'⟩ := hi.2 (i.hom ≫ g)
    exact ⟨i.inv ≫ g', by simp [hg']⟩

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)}

/-- Suspension raises degrees by one. -/
theorem IsSuspension.mem_connectiveFrom_iff (hC : IsStableCategory C) {x y : C _⦋0⦌}
    (h : IsSuspension C x y) (n : ℤ) :
    y ∈ connectiveFrom C P (n + 1) ↔ x ∈ connectiveFrom C P n := by
  refine ⟨fun ⟨w, hw, hs⟩ => ⟨w, hw, ?_⟩, fun ⟨w, hw, hs⟩ => ⟨w, hw, ?_⟩⟩
  · have := SatakeTheory.DerivedFoundations.isShift_add hC hs
      (show IsShift C (-1) y x from ⟨y, h, ⟨Iso.refl _⟩⟩)
    rwa [add_neg_cancel_right] at this
  · exact SatakeTheory.DerivedFoundations.isShift_add hC hs
      (show IsShift C 1 x y from ⟨y, h, ⟨Iso.refl _⟩⟩)

/-- An equivalence detects the edges that induce bijections on the maps from given objects. -/
theorem IsEquivalence.bijective_comp_homMk_iff {T : SSet.{u}} {F : T ⟶ C} (hF : IsEquivalence F)
    {W : Set (C _⦋0⦌)} (hW : ∀ {v w : C _⦋0⦌}, Nonempty (hoObj v ≅ hoObj w) → v ∈ W → w ∈ W)
    {x y : T _⦋0⦌} (f : Edge x y) :
    (∀ w ∈ W, Function.Bijective fun g : hoObj w ⟶ hoObj (F.app _ x) =>
        g ≫ (Truncated.HomotopyCategory.homMk (f.map F).toTruncated :
          hoObj (F.app _ x) ⟶ hoObj (F.app _ y))) ↔
      ∀ t, F.app _ t ∈ W → Function.Bijective fun g : hoObj t ⟶ hoObj x =>
        g ≫ (Truncated.HomotopyCategory.homMk f.toTruncated : hoObj x ⟶ hoObj y) := by
  have := isEquivalence_hoFunctor_map hF
  have h := bijective_comp_map_iff (hoFunctor.map F).toFunctor (W := {w | w.as.as ∈ W})
    (fun i hv => hW ⟨i⟩ hv) (Truncated.HomotopyCategory.homMk f.toTruncated : hoObj x ⟶ hoObj y)
  refine Iff.trans ?_ (h.trans ?_)
  · exact ⟨fun H w hw => H w.as.as hw, fun H w hw => H (hoObj w) hw⟩
  · exact ⟨fun H t ht => H (hoObj t) ht, fun H t ht => H t.as.as ht⟩

/-- **Suspension shifts truncation edges.** -/
theorem isTruncationEdge_suspension_iff (h : IsTStructure C P Q) (k : ℤ)
    {s t : (suspensionDiagrams C : SSet.{u}) _⦋0⦌} (f : Edge s t) :
    IsTruncationEdge C P Q k (SSet.yonedaEquiv.symm (f.map ((suspensionDiagrams C).ι ≫
        SSet.evalAt C (unitSquareVertex 1 1))).edge) ↔
      IsTruncationEdge C P Q (k + 1) (SSet.yonedaEquiv.symm (f.map ((suspensionDiagrams C).ι ≫
        SSet.evalAt C (unitSquareVertex 0 0))).edge) := by
  have hC := h.isStableCategory
  have hiso : ∀ (n : ℤ) {v w : C _⦋0⦌}, Nonempty (hoObj v ≅ hoObj w) →
      v ∈ connectiveFrom C P n → w ∈ connectiveFrom C P n := fun n =>
    (FurtherTheory.isTStructure_degree h n).connective_of_iso
  have hmem : ∀ r : (suspensionDiagrams C : SSet.{u}) _⦋0⦌,
      ((suspensionDiagrams C).ι ≫ SSet.evalAt C (unitSquareVertex 1 1)).app _ r ∈
          connectiveFrom C P (-k) ↔
        ((suspensionDiagrams C).ι ≫ SSet.evalAt C (unitSquareVertex 0 0)).app _ r ∈
          connectiveFrom C P (-(k + 1)) := fun r => by
    have hr : IsSuspension C (((suspensionDiagrams C).ι ≫
        SSet.evalAt C (unitSquareVertex 0 0)).app _ r) (((suspensionDiagrams C).ι ≫
          SSet.evalAt C (unitSquareVertex 1 1)).app _ r) :=
      ⟨r.1, r.2, (evalAt_app_eq_homOfVertex_app _ _).symm, (evalAt_app_eq_homOfVertex_app _ _).symm⟩
    rw [← hr.mem_connectiveFrom_iff hC, neg_add, neg_add_cancel_right]
  rw [isTruncationEdge_iff_bijective h, isTruncationEdge_iff_bijective h,
    (isEquivalence_suspensionLastCorner hC).bijective_comp_homMk_iff (hiso _),
    (isEquivalence_suspensionFirstCorner_of_stable hC).bijective_comp_homMk_iff (hiso _), hmem]
  exact and_congr_right fun _ => forall_congr' fun r => imp_congr_left (hmem r)

end InfinityCat
