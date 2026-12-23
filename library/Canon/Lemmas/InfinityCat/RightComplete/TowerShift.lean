import Canon.Lemmas.InfinityCat.RightComplete.ReindexTowers
import Canon.Lemmas.InfinityCat.RightComplete.TruncationSuspension
import Canon.Lemmas.InfinityCat.RightComplete.TruncationTowers
import Canon.Lemmas.InfinityCat.Stable.SuspensionOfDiagrams

/-!
# Shifted truncation towers

Shifting the terms of a tower by one place is an autoequivalence of the towers, with a
transformation to the identity.  A suspension of a tower `X` is a truncation tower exactly when the
shifted tower `k ↦ X (k - 1)` is one, and the transformation is then a coreflection at `X`.

## Main definitions and results

* `InfinityCat.lowerTo`: the transformation.
* `InfinityCat.IsSuspension.mem_truncationTowers_iff`: suspensions in the right completion.
* `InfinityCat.IsSuspension.isCoreflectionArrow_lowerTo`: the shifted tower as a coreflection.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- Adding an integer. -/
def shiftIntegers (n : ℤ) : ULift.{u} ℤ ⥤ ULift.{u} ℤ :=
  Monotone.functor (f := fun k => ULift.up (k.down + n)) fun _ _ h =>
    ULift.up_le.2 (add_le_add_left (ULift.down_le.2 h) n)

/-- An integer lowered by one maps to this integer. -/
def lowerTo : shiftIntegers.{u} (-1) ⟶ 𝟭 _ where
  app k := homOfLE (ULift.down_le.1 (show k.down + -1 ≤ k.down by omega))

/-- Opposite shifts cancel. -/
theorem nerveMap_shiftIntegers_comp {m n : ℤ} (h : m + n = 0) :
    nerveMap (shiftIntegers.{u} m) ≫ nerveMap (shiftIntegers n) = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
  refine CategoryTheory.Functor.ext (fun i => ULift.ext _ _ ?_) fun _ _ _ => Subsingleton.elim _ _
  change (x.obj i).down + m + n = (x.obj i).down
  omega

variable {C : SSet.{u}}

/-- Shifting towers by one place is an equivalence. -/
theorem isEquivalence_ι₀_lowerTo [Quasicategory C] :
    IsEquivalence (ι₀ ≫ reindexTransformation C lowerTo) := by
  have hpre : ∀ {m n : ℤ}, n + m = 0 → (MonoidalClosed.pre (nerveMap (shiftIntegers.{u} m))).app C ≫
      (MonoidalClosed.pre (nerveMap (shiftIntegers.{u} n))).app C = 𝟙 _ := fun h => by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, nerveMap_shiftIntegers_comp h,
      MonoidalClosed.pre_id]
    rfl
  have : IsIso ((MonoidalClosed.pre (nerveMap (shiftIntegers.{u} (-1)))).app C) :=
    ⟨(MonoidalClosed.pre (nerveMap (shiftIntegers.{u} 1))).app C, hpre (by omega), hpre (by omega)⟩
  rw [ι₀_reindexTransformation]
  exact isEquivalence_of_isIso _

variable {P Q : Set (C _⦋0⦌)} (h : IsTStructure C P Q)
include h

/-- The maps of a suspension of a tower are truncation edges one place before those of the tower. -/
theorem IsSuspension.isTruncationEdge_iff {I : Type u} [Preorder I]
    {x y : ((ihom (nerve I)).obj C) _⦋0⦌} (hxy : IsSuspension _ x y) (k : ℤ) {a b : I}
    (hab : a ≤ b) : IsTruncationEdge C P Q k (orderEdge hab ≫ homOfVertex y) ↔
      IsTruncationEdge C P Q (k + 1) (orderEdge hab ≫ homOfVertex x) := by
  obtain ⟨σ, hx, hy⟩ := hxy.exists_family h.isStableCategory
  rw [← hx, ← hy, orderEdge_comp, orderEdge_comp]
  exact isTruncationEdge_suspension_iff h k ((nerve.edgeMk (homOfLE hab)).map σ)

/-- **A suspension of a tower is a truncation tower exactly when the shifted tower is one.** -/
theorem IsSuspension.mem_truncationTowers_iff {x y : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌}
    (hxy : IsSuspension _ x y) : y ∈ truncationTowers P Q ↔
      (ι₀ ≫ reindexTransformation C lowerTo).app _ x ∈ truncationTowers P Q := by
  rw [ι₀_reindexTransformation]
  refine ⟨fun H k l hkl => ?_, fun H k l hkl => (hxy.isTruncationEdge_iff h k _).2 ?_⟩
  · rw [orderEdge_comp_reindex]
    have := (hxy.isTruncationEdge_iff h (k + -1) _).1 (H (k + -1) (l + -1) (by omega))
    rwa [neg_add_cancel_right] at this
  · have := H (k + 1) (l + 1) (by omega)
    rw [orderEdge_comp_reindex] at this
    convert this using 3
    all_goals exact ULift.ext _ _ (add_neg_cancel_right _ _).symm

/-- **The shifted tower is the coreflection of a tower whose suspension is a truncation tower.** -/
theorem IsSuspension.isCoreflectionArrow_lowerTo
    {x y : ((ihom (nerve (ULift.{u} ℤ))).obj C) _⦋0⦌} (hxy : IsSuspension _ x y)
    (hy : y ∈ truncationTowers P Q) : IsCoreflectionArrow (connectiveTowers P)
      (lift (SSet.const x) (𝟙 _) ≫ reindexTransformation C lowerTo) := by
  have := h.isStableCategory.quasicategory
  refine isCoreflectionArrow_of_evalAt (connectiveFrom_subset_of_edge h) fun k =>
    IsTruncationEdge.isCoreflectionArrow h ?_
  obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
  have hk := (hxy.isTruncationEdge_iff h (k.down + -1) _).1 (hy (k.down + -1) k.down (by omega))
  rw [neg_add_cancel_right] at hk
  exact (congrArg (IsTruncationEdge C P Q k.down) (reindexTransformation_component _ _ _)).mpr hk

end InfinityCat
