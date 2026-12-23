import Canon.InfinityCat.RightComplete
import Canon.Lemmas.FurtherTheory.InfinityCat.AdjointGeneration
import Canon.Lemmas.InfinityCat.RightComplete.CompletionFunctor
import Canon.Lemmas.InfinityCat.RightComplete.TowerCoproducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto
import Canon.Lemmas.SatakeTheory.Existence.Strata.RightExact

/-!
# A criterion for right completeness

Let a stable infinity-category with a t-structure have countable coproducts, and let its
coconnective part be closed under them.  If only zero objects have degree at most `n` for all `n`,
then the t-structure is right complete.

See more: Lurie, *Higher algebra*, Proposition 1.2.1.19.

## Main results

* `InfinityCat.isEquivalence_of_isEquivalenceBetween`: t-exact functors that are an equivalence of
  the connective parts.
* `InfinityCat.isRightComplete_of_separated`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Triangulated
open SatakeTheory (StableHomotopy)

namespace InfinityCat

open DiscreteDiagram (sset)

variable {C D : SSet.{u}} {P Q : Set (C _⦋0⦌)} {P' Q' : Set (D _⦋0⦌)}

/-- A separated t-structure whose coconnective part is closed under countable coproducts, on the
homotopy category. -/
theorem exists_tStructure_of_separated (hC : IsStableCategory C) (h : IsTStructure C P Q)
    (H : ∀ p : sset (ULift.{u} ℕ) ⟶ C, ∃ c x, ι₀ ≫ c = p ∧ IsColimitCocone c x ∧
      ((∀ n, p.app _ n ∈ Q) → x ∈ Q))
    (hsep : ∀ x, (∀ n : ℤ, x ∈ coconnectiveUpTo C Q n) → IsZeroVertex C x) :
    ∃ t : TStructure (StableHomotopy hC), (∀ X, t.le 0 X ↔ X.as.as ∈ P) ∧
      (∀ X, t.ge 0 X ↔ X.as.as ∈ Q) ∧ (∀ X, (∀ n, t.IsGE X n) → Limits.IsZero X) ∧
        Limits.HasCoproductsOfShape ℕ (StableHomotopy hC) ∧
          (t.ge 0).IsClosedUnderColimitsOfShape (Discrete ℕ) := by
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have hadd := additive_shiftFunctor_hoFunctor hC
  let φ := suspensionShiftIso hC
  let := cofiberPretriangulated hC φ
  obtain ⟨t, ht, ht'⟩ := h.exists_homotopy_tStructure (φ := φ) fun T => Iff.rfl
  obtain rfl : {x | t.ge 0 (hoObj x)} = Q := Set.ext ht'
  refine ⟨t, fun X => ht X.as.as, fun X => ht' X.as.as, fun X hX => ?_,
    RightCompleteness.hasCoproductsOfShape_nat_and_isClosed (t.ge 0) H⟩
  refine isZero_hoObj (hsep X.as.as fun n => ?_)
  have := coconnectiveUpTo_neg_ge_eq φ hC t (-n)
  rw [neg_neg] at this
  exact this ▸ (hX (-n)).ge

/-- **A t-exact functor that is an equivalence of the connective parts is an equivalence** if both
t-structures are separated and have coconnective parts closed under countable coproducts. -/
theorem isEquivalence_of_isEquivalenceBetween (h : IsTStructure C P Q) (h' : IsTStructure D P' Q')
    (H : ∀ p : sset (ULift.{u} ℕ) ⟶ C, ∃ c x, ι₀ ≫ c = p ∧ IsColimitCocone c x ∧
      ((∀ n, p.app _ n ∈ Q) → x ∈ Q))
    (H' : ∀ p : sset (ULift.{u} ℕ) ⟶ D, ∃ c x, ι₀ ≫ c = p ∧ IsColimitCocone c x ∧
      ((∀ n, p.app _ n ∈ Q') → x ∈ Q'))
    (hsep : ∀ x, (∀ n : ℤ, x ∈ coconnectiveUpTo C Q n) → IsZeroVertex C x)
    (hsep' : ∀ x, (∀ n : ℤ, x ∈ coconnectiveUpTo D Q' n) → IsZeroVertex D x)
    {F : C ⟶ D} (hF : SSet.IsRightExact F) (hFt : IsTExact F P Q P' Q')
    (hFe : IsEquivalenceBetween F P P') : IsEquivalence F := by
  have hC := h.isStableCategory
  have hD := h'.isStableCategory
  have := hC.quasicategory
  have := hD.quasicategory
  obtain ⟨t, hP, hQ, hs, _, _⟩ := exists_tStructure_of_separated hC h H hsep
  obtain ⟨t', hP', hQ', hs', _, _⟩ := exists_tStructure_of_separated hD h' H' hsep'
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_of_isRightExact hC hD hF
  have e := SatakeTheory.OneLabel.isEquivalenceOnto_of_isEquivalenceBetween hFe
  have := RightCompleteness.isEquivalence_of_le_zero t t' (StableHomotopy.map hC hD F) hs hs'
    (fun X hX => (hP' _).2 (hFt.1 _ ((hP X).1 hX))) (fun X hX => (hQ' _).2 (hFt.2 _ ((hQ X).1 hX)))
    (fun X Y hX hY => e.bijective ((hP X).1 hX) ((hP Y).1 hY)) fun Z hZ =>
      (e.exists_iso ((hP' Z).1 hZ)).imp fun X => .imp_left (hP X).2
  exact isEquivalence_of_homotopyCategory (C := ⟨C, inferInstance⟩) (D := ⟨D, inferInstance⟩)
    (ObjectProperty.homMk F)
    (fun n => hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hC) _)
    (fun n => (isRightExact_iff_isColimitCocone F).1 hF _) this

variable (h : IsTStructure C P Q)
include h

/-- Degrees in the right completion are taken term by term. -/
theorem mem_connectiveFrom_termMembers_iff {W : Set (C _⦋0⦌)}
    (hW : ∀ {x y : C _⦋0⦌}, Nonempty (hoObj x ≅ hoObj y) → x ∈ W → y ∈ W) {n : ℤ}
    {x : (rightCompletion C P Q : SSet.{u}) _⦋0⦌} :
    x ∈ connectiveFrom _ (termMembers P Q W) n ↔ x ∈ termMembers P Q (connectiveFrom C W n) := by
  have hC := h.isStableCategory
  have hD := isStableCategory_rightCompletion h
  have key {x y : (rightCompletion C P Q : SSet.{u}) _⦋0⦌} (hxy : IsSuspension _ x y) (n : ℤ) :
      y ∈ termMembers P Q (connectiveFrom C W (n + 1)) ↔
        x ∈ termMembers P Q (connectiveFrom C W n) :=
    ⟨fun H k => ((hxy.evalAt_rightCompletion h
        (l := nerveEquiv.symm (ULift.up ((nerveEquiv k).down - 1))) (sub_add_cancel _ _)
        ).mem_connectiveFrom_iff hC n).1 (H _),
      fun H l => ((hxy.evalAt_rightCompletion h
        (k := nerveEquiv.symm (ULift.up ((nerveEquiv l).down + 1))) rfl
        ).mem_connectiveFrom_iff hC n).2 (H _)⟩
  induction n using Int.induction_on generalizing x with
  | zero =>
    exact (mem_connectiveFrom_zero_iff (W := termMembers P Q W) (fun i hx k => hW
      (nonempty_iso_hoObj_app ((rightCompletion C P Q).ι ≫ SSet.evalAt C k) i) (hx k)) rfl).trans
        (forall_congr' fun k => (mem_connectiveFrom_zero_iff hW rfl).symm)
  | succ n ih =>
    obtain ⟨y, hy⟩ := exists_isSuspension_to hD x
    exact (hy.mem_connectiveFrom_iff hD n).trans (ih.trans (key hy n).symm)
  | pred n ih =>
    obtain ⟨y, hy⟩ := exists_isSuspension hD x
    have := (hy.mem_connectiveFrom_iff hD (P := termMembers P Q W) (-n - 1)).symm.trans
      ((sub_add_cancel (-n : ℤ) 1).symm ▸ ih)
    exact this.trans (key hy _)

/-- **Right completeness** of a separated t-structure whose coconnective part is closed under
countable coproducts. -/
theorem isRightComplete_of_separated (hC : HasColimitsOfShape (sset (ULift.{u} ℕ)) C)
    (hQ : ∀ (c : sset (ULift.{u} ℕ) ⊗ Δ[1] ⟶ C) (x : C _⦋0⦌), IsColimitCocone c x →
      (∀ n, (ι₀ ≫ c).app _ n ∈ Q) → x ∈ Q)
    (hsep : ∀ x, (∀ n : ℤ, x ∈ coconnectiveUpTo C Q n) → IsZeroVertex C x) :
    IsRightComplete C P Q := by
  have := h.isStableCategory.quasicategory
  obtain ⟨F, hF⟩ := exists_isCoverFunctor h
  refine ⟨h, F, hF, isEquivalence_of_isEquivalenceBetween h (isTStructure_rightCompletion h)
    (fun p => ?_) (RightCompleteness.exists_isColimitCocone_rightCompletion h hC hQ) hsep
    (fun x hx => ?_) (hF.isRightExact h) (hF.isTExact h) (hF.isEquivalenceBetween h)⟩
  · obtain ⟨c, x, h₀, hx⟩ := hC p
    exact ⟨c, x, h₀, hx, fun hp => hQ c x hx (h₀ ▸ hp)⟩
  · exact (isFullInclusion_infinityCat_fullSubcomplex _).isZeroVertex_of_app
      (isZeroVertex_of_evalAt fun k => hsep _ fun n =>
        (mem_connectiveFrom_termMembers_iff h h.coconnective_of_iso).1 (hx n) k)

end InfinityCat
