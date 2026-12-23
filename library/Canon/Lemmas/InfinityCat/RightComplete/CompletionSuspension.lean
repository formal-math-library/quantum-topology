import Canon.Lemmas.FurtherTheory.TStructure.Suspension
import Canon.Lemmas.InfinityCat.RightComplete.StableCompletion
import Canon.Lemmas.InfinityCat.Stable.SuspensionCorners

/-!
# Suspensions in the right completion

If `y` is a suspension of `x` in the right completion of a t-structure, then each term `y (k - 1)`
is a suspension of `x k`.

## Main results

* `InfinityCat.IsSuspension.evalAt_rightCompletion`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}} {P Q : Set (C _⦋0⦌)}

/-- A map carries isomorphic objects to isomorphic objects. -/
theorem nonempty_iso_hoObj_app {A B : SSet.{u}} (F : A ⟶ B) {x y : A _⦋0⦌}
    (i : Nonempty (hoObj x ≅ hoObj y)) : Nonempty (hoObj (F.app _ x) ≅ hoObj (F.app _ y)) :=
  i.map (hoFunctor.map F).toFunctor.mapIso

/-- The values of a suspension of a diagram are suspensions. -/
theorem IsSuspension.evalAt {K : SSet.{u}} (hC : IsStableCategory C) {x y : ((ihom K).obj C) _⦋0⦌}
    (h : IsSuspension _ x y) (k : K _⦋0⦌) :
    IsSuspension C ((SSet.evalAt C k).app _ x) ((SSet.evalAt C k).app _ y) := by
  obtain ⟨σ, hx, hy⟩ := h.exists_family hC
  rw [evalAt_app_eq_homOfVertex_app, evalAt_app_eq_homOfVertex_app, ← hx, ← hy]
  exact ⟨(σ.app _ k).1, (σ.app _ k).2, (evalAt_app_eq_homOfVertex_app _ _).symm,
    (evalAt_app_eq_homOfVertex_app _ _).symm⟩

variable (h : IsTStructure C P Q)
include h

/-- The coreflection of a null pullback square on a map of truncation towers is one of the right
completion. -/
theorem exists_coreflected_square_rightCompletion
    {T : (ihom (nerve (ULift.{u} ℤ))).obj C ⟶ (fullSubcomplex _ (connectiveTowers P) : SSet.{u})}
    (hT : IsCoreflector T) (z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (ihom (nerve (ULift.{u} ℤ))).obj C)
    (hz : IsZeroVertex _ (z.app _ (unitSquareVertex 0 1)))
    (hpb : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z))
    (m10 : z.app _ (unitSquareVertex 1 0) ∈ truncationTowers P Q)
    (m11 : z.app _ (unitSquareVertex 1 1) ∈ truncationTowers P Q) :
    ∃ w : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ (rightCompletion C P Q : SSet.{u}),
      (∀ a b, (w.app _ (unitSquareVertex a b)).1 = (T.app _ (z.app _ (unitSquareVertex a b))).1) ∧
      IsZeroVertex (rightCompletion C P Q : SSet.{u}) (w.app _ (unitSquareVertex 0 1)) ∧
      IsPullbackSquare ((unitSquareTriangle 0 1).map w) ((unitSquareTriangle 1 0).map w) := by
  have := h.isStableCategory.quasicategory
  choose R hR using exists_isCoreflector_connectiveFrom h
  obtain ⟨w, hw, h₁, h₂⟩ := hT.exists_coreflected_square (truncationTowers_subset h)
    (fun _ _ _ hg hb => mem_truncationTowers_of_isInvertibleEdge hR h hg hb)
    (exists_isZeroVertex_truncationTowers h) (app_mem_truncationTowers_of_isPullbackSquare h hT)
    z hz hpb m10 m11
  exact ⟨w, fun a b => congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ _ =>
    φ.app _ (unitSquareVertex a b)) hw, h₁, h₂⟩

/-- **Suspensions in the right completion, term by term.** -/
theorem IsSuspension.evalAt_rightCompletion
    {x y : (rightCompletion C P Q : SSet.{u}) _⦋0⦌} (hxy : IsSuspension _ x y)
    {k l : (nerve (ULift.{u} ℤ)) _⦋0⦌} (hkl : (nerveEquiv l).down + 1 = (nerveEquiv k).down) :
    IsSuspension C ((SSet.evalAt C k).app _ x.1) ((SSet.evalAt C l).app _ y.1) := by
  obtain ⟨k, rfl⟩ := nerveEquiv.symm.surjective k
  obtain rfl : l = nerveEquiv.symm ((shiftIntegers (-1)).obj k) :=
    nerveEquiv.injective (ULift.ext _ _ (eq_add_neg_of_add_eq hkl))
  have hC := h.isStableCategory
  have := hC.quasicategory
  have hF := isStableCategory_ihom (nerve (ULift.{u} ℤ)) hC
  have := hF.quasicategory
  have hD := isStableCategory_rightCompletion h
  have := hD.quasicategory
  have hi := SSet.isFullInclusion_infinityCat_fullSubcomplex (truncationTowers P Q)
  choose R hR using exists_isCoreflector_connectiveFrom h
  obtain ⟨T, hT⟩ := exists_isCoreflector_connectiveTowers h
  have hy := (vertex_mem_fullSubcomplex_iff _).1 y.2
  obtain ⟨x₀, hx₀⟩ := exists_isSuspension_to hF y.1
  obtain ⟨e, he⟩ := hT.exists_isInvertibleEdge
    (g := MapEdge.component (reindexTransformation C lowerTo) rfl
      (ι₁_reindexTransformation_id _) x₀)
    ((congrArg (IsCoreflectionArrow _) (Equiv.symm_apply_apply _ _)).mpr
      (hx₀.isCoreflectionArrow_lowerTo h hy))
  obtain ⟨G, hG, hG₀, hG₁⟩ := id hx₀
  obtain ⟨⟨h₀₁, hpb⟩, h₁₀⟩ := (mem_loopDiagrams_iff G).1
    ((loopDiagrams_eq_suspensionDiagrams hF).symm ▸ hG)
  have m₁₀ := mem_of_isZeroVertex
    (fun _ _ _ hg hb => mem_truncationTowers_of_isInvertibleEdge hR h hg hb)
    (exists_isZeroVertex_truncationTowers h) h₁₀
  obtain ⟨w, hw, hw₀₁, hwpb⟩ := exists_coreflected_square_rightCompletion h hT (homOfVertex G)
    h₀₁ hpb m₁₀ ((congrArg (· ∈ truncationTowers P Q) hG₁).mpr hy)
  have hsus := isSuspension_of_square w hw₀₁
    (hi.isZeroVertex_of_app ((congrArg (IsZeroVertex _) (hw 1 0)).mpr
      (hT.isZeroVertex_app (truncationTowers_subset h m₁₀) h₁₀)))
    ((hD.pullback_iff_pushout _ _ hw₀₁).1 hwpb)
  obtain ⟨i⟩ := (nonempty_iso_iff_of_isSuspension hD hsus hxy).2 (vertexIso_fullSubcomplex (by
    rw [hw, show (homOfVertex G).app _ (unitSquareVertex 1 1) = y.1 from hG₁]
    exact (hT.nonempty_iso (truncationTowers_subset h hy)).map Iso.symm))
  have := (CoreKan.isInvertibleEdge_iff_isIso _).1 he
  have i₁ : Nonempty (hoObj ((ι₀ ≫ reindexTransformation C lowerTo).app _ x₀) ≅ hoObj x.1) := by
    obtain ⟨j⟩ := nonempty_iso_hoObj_app (rightCompletion C P Q).ι ⟨i⟩
    exact ⟨@asIso _ _ _ _ _ this ≪≫ eqToIso (congrArg hoObj ((congrArg (fun v => (T.app _ v).1)
      hG₀.symm).trans (hw 0 0).symm)) ≪≫ j⟩
  obtain ⟨i₂⟩ := nonempty_iso_hoObj_app (SSet.evalAt C (nerveEquiv.symm k)) i₁
  exact FurtherTheory.isSuspension_of_iso (hx₀.evalAt hC _) (eqToIso (congrArg hoObj
    (evalAt_app_ι₀_reindexTransformation lowerTo k x₀).symm) ≪≫ i₂) (Iso.refl _)

end InfinityCat
