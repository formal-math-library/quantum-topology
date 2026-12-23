import Canon.Lemmas.InfinityCat.NerveQCat
import Canon.Lemmas.InfinityCat.RightComplete.ReindexTowers
import Canon.Lemmas.InfinityCat.RightComplete.TruncationTowers

/-!
# Capped towers

Capping the indices of a truncation tower `G` at zero gives the tower `k ↦ G (min k 0)` of the
covers of its terms by objects of degree at least zero, which is again a truncation tower.

## Main definitions and results

* `InfinityCat.capTo`: the transformation from the capped towers.
* `InfinityCat.capped_mem_truncationTowers`, `InfinityCat.isTruncationEdge_capTo`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- The smaller of an integer and zero. -/
def capIntegers : ULift.{u} ℤ ⥤ ULift.{u} ℤ :=
  Monotone.functor (f := fun k => ULift.up (min k.down 0)) fun _ _ h =>
    ULift.up_le.2 (min_le_min_right 0 (ULift.down_le.2 h))

/-- The smaller of an integer and zero maps to this integer. -/
def capTo : capIntegers.{u} ⟶ 𝟭 _ where
  app k := homOfLE (ULift.down_le.1 (min_le_left k.down 0))

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)
  {G : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌} (hG : G ∈ truncationTowers P Q)
include h hG

/-- A map of a truncation tower is a truncation edge at its first index, and at all larger ones if
it is an identity. -/
theorem isTruncationEdge_of_mem {i j : ULift.{u} ℤ} (hij : i ≤ j) {n : ℤ} (hn : i.down ≤ n)
    (hd : i.down = n ∨ i = j) : IsTruncationEdge C P Q n (orderEdge hij ≫ homOfVertex G) := by
  obtain rfl | rfl := hd
  · exact hG i.down j.down hij
  obtain ⟨R, hR⟩ := exists_isCoreflector_connectiveFrom h n
  have := h.isStableCategory.quasicategory
  rw [orderEdge_comp]
  refine (hR.isTruncationEdge_iff h ((nerve.edgeMk (homOfLE hij)).map (homOfVertex G))).2 ⟨?_, ?_⟩
  · have hi := hG i.down i.down le_rfl
    rw [orderEdge_comp] at hi
    exact SatakeTheory.DerivedFoundations.connectiveFrom_antitone h (neg_le_neg hn)
      ((isTruncationEdge_iff_bijective h _ ((nerve.edgeMk (homOfLE hij)).map (homOfVertex G))).1
        hi).1
  · exact ((isInvertibleEdge_edgeMk_of_isIso (𝟙 i)).map _).map _

/-- **A capped truncation tower is a truncation tower.** -/
theorem capped_mem_truncationTowers :
    (ι₀ ≫ reindexTransformation C capTo).app _ G ∈ truncationTowers P Q := fun k l hkl => by
  rw [ι₀_reindexTransformation, orderEdge_comp_reindex]
  refine isTruncationEdge_of_mem h hG _ (min_le_left k 0) ?_
  rcases le_total k 0 with hk | hk
  · exact .inl (min_eq_left hk)
  · exact .inr (ULift.ext _ _ ((min_eq_right hk).trans (min_eq_right (hk.trans hkl)).symm))

/-- **The terms of a capped truncation tower are the covers in degrees at least zero.** -/
theorem isTruncationEdge_capTo (k : (nerve (ULift.{u} ℤ)) _⦋0⦌) : IsTruncationEdge C P Q 0
    ((lift (SSet.const G) (𝟙 Δ[1]) ≫ reindexTransformation C capTo) ≫ SSet.evalAt C k) := by
  obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
  rw [reindexTransformation_component]
  refine isTruncationEdge_of_mem h hG _ (min_le_right k.down 0) ?_
  rcases le_total k.down 0 with hk | hk
  · exact .inr (ULift.ext _ _ (min_eq_left hk))
  · exact .inl (min_eq_right hk)

end InfinityCat
