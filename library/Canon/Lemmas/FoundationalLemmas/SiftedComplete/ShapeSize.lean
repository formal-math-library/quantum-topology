import Canon.InfinityCat.SiftedComplete
import Canon.Lemmas.InfinityCat.MeetFamiliesColimit
import Canon.Lemmas.InfinityCat.MeetFamiliesFrame
import Canon.Lemmas.InfinityCat.OrdinalDualNat
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.SSet.NerveSmall
import Mathlib.Order.Bounds.OrderIso

/-!
# The size and the kind of the shapes of sifted-completeness

A linear order with the minimum as tensor product is compatible with the colimits of a shape as
soon as it has the least upper bounds of the diagrams of that shape. So the natural numbers in
reverse order are sifted-complete and have no colimit of the empty shape, and the ordinals below
the next universe, followed by the natural numbers in reverse order, have the small colimits of
the lowest universe and are not sifted-complete in the next one.

## Main results

* `isCompatibleWithColimitsOfShape_meetFam_of_isLUB`: the criterion for linear orders.
* `isSiftedComplete_and_not_hasColimitsOfShape_bot_natDual`: sifted-complete categories need not
  have all small colimits.
* `not_isSiftedComplete_and_compatible_small_zero`: the shapes cannot be restricted to the
  countable ones, nor to those of a lower universe.
-/

namespace FoundationalLemmas.SiftedComplete

open CategoryTheory SSet Simplicial InfinityCat Opposite

universe u

/-- A linear order with the minimum as tensor product is compatible with the colimits of a shape
as soon as every diagram of this shape has a least upper bound. -/
theorem isCompatibleWithColimitsOfShape_meetFam_of_isLUB {L : Type u} [LinearOrder L]
    [OrderTop L] {K : SSet.{u}}
    (h : ∀ p : K ⟶ nerve L, ∃ x, IsLUB (Set.range fun k : K _⦋0⦌ => nerveEquiv (p.app _ k)) x) :
    IsCompatibleWithColimitsOfShape K (𝟙 _) (MeetFam.proj L) := by
  refine (isCompatibleWithColimitsOfShape_id_iff K _).2
    ⟨HasColimitsOfShape.of_iso MeetFam.underlyingIso.symm ((hasColimitsOfShape_nerve_iff K).2 h),
      fun n i W G hG => ?_⟩
  rw [MeetFam.eq_of_isTensorFunctor hG]
  refine PreservesColimitsOfShape.iso_comp_iso MeetFam.underlyingIso MeetFam.underlyingIso.symm
    ((preservesColimitsOfShape_nerveMap_iff _ (MeetFam.monotone_inf_right _) K).2
      fun d x hx => ⟨?_, fun y hy => le_of_not_gt fun hlt => ?_⟩)
  · rintro _ ⟨k, rfl⟩
    exact inf_le_inf_right _ (hx.1 ⟨k, rfl⟩)
  · obtain ⟨_, ⟨k, rfl⟩, hk⟩ := (lt_isLUB_iff hx).1 (lt_inf_iff.1 hlt).1
    exact (lt_inf_iff.2 ⟨hk, (lt_inf_iff.1 hlt).2⟩).not_ge (hy ⟨k, rfl⟩)

/-- The natural numbers in reverse order, with the minimum as tensor product, are sifted-complete:
a diagram with a vertex has a greatest value. They have no colimit of the empty shape, which is
small, as they have no least element. -/
theorem isSiftedComplete_and_not_hasColimitsOfShape_bot_natDual :
    IsSiftedComplete (MeetFam.proj (ULift.{u + 1} ℕ)ᵒᵈ) ∧
      (∀ m, Small.{u} (((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1}).obj m)) ∧
      ¬ HasColimitsOfShape ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
        (underlying (MeetFam.proj (ULift.{u + 1} ℕ)ᵒᵈ) : SSet.{u + 1}) := by
  classical
  refine ⟨⟨MeetFam.isSymmetricMonoidal_proj _, fun K _ hK =>
    isCompatibleWithColimitsOfShape_meetFam_of_isLUB fun p => ?_⟩, fun _ => inferInstance,
    fun hc => ?_⟩
  · obtain ⟨k₀⟩ := hK.1
    have hn : ∃ n : ℕ, ∃ k : K _⦋0⦌, (OrderDual.ofDual (nerveEquiv (p.app _ k))).down = n :=
      ⟨_, k₀, rfl⟩
    obtain ⟨k, hk⟩ := Nat.find_spec hn
    refine ⟨nerveEquiv (p.app _ k), IsGreatest.isLUB ⟨⟨k, rfl⟩, ?_⟩⟩
    rintro _ ⟨j, rfl⟩
    exact hk.le.trans (Nat.find_min' hn ⟨j, rfl⟩)
  · have := (hasColimitsOfShape_nerve_iff _).1 (hc.of_iso MeetFam.underlyingIso)
    obtain ⟨x, hx⟩ := this ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex).ι ≫
      const (nerveEquiv.symm (⊤ : (ULift.{u + 1} ℕ)ᵒᵈ)))
    have h₁ : x ≤ OrderDual.toDual ⟨(OrderDual.ofDual x).down + 1⟩ :=
      hx.2 (by rintro _ ⟨k, rfl⟩; exact k.2.elim)
    exact Nat.not_succ_le_self _ h₁

/-- The small ordinals, lifted, followed by the natural numbers in reverse order, with the minimum
as tensor product, are compatible with the colimits of all shapes that are small in the lowest
universe, the countable ones included, and are not sifted-complete: the chain of these ordinals
is a small sifted shape without colimit. -/
theorem not_isSiftedComplete_and_compatible_small_zero :
    IsSymmetricMonoidal (MeetFam.proj (ULift.{2} Ordinal.{0} ⊕ₗ ℕᵒᵈ)) ∧
      (∀ K : SSet.{2}, (∀ m, Small.{0} (K.obj m)) →
        IsCompatibleWithColimitsOfShape K (𝟙 _)
          (MeetFam.proj (ULift.{2} Ordinal.{0} ⊕ₗ ℕᵒᵈ))) ∧
      ¬ IsSiftedComplete (MeetFam.proj (ULift.{2} Ordinal.{0} ⊕ₗ ℕᵒᵈ)) := by
  let e : ULift.{2} Ordinal.{0} ⊕ₗ ℕᵒᵈ ≃o Ordinal.{0} ⊕ₗ ℕᵒᵈ :=
    OrderIso.sumLexCongr ⟨Equiv.ulift, Iff.rfl⟩ (OrderIso.refl _)
  refine ⟨MeetFam.isSymmetricMonoidal_proj _, fun K hK =>
    isCompatibleWithColimitsOfShape_meetFam_of_isLUB fun p => ?_, fun h => ?_⟩
  · have := hK (op ⦋0⦌)
    obtain ⟨x, hx⟩ := exists_isLUB_range_ordinal.{0}
      fun k : K _⦋0⦌ => e (nerveEquiv (p.app _ k))
    refine ⟨e.symm x, (OrderIso.isLUB_image e).1 ?_⟩
    rw [← Set.range_comp]
    exact hx
  · have hs : ∀ m, Small.{1} ((nerve (ULift.{2} Ordinal.{0})).obj m) :=
      fun m => SSet.small_nerve_obj _ m
    have hc := ((isCompatibleWithColimitsOfShape_id_iff _ _).1
      (h.compatible _ hs (isSifted_nerve_of_semilatticeSup _))).1.of_iso MeetFam.underlyingIso
    have hmono : Monotone fun o : ULift.{2} Ordinal.{0} =>
        (toLex (Sum.inl o) : ULift.{2} Ordinal.{0} ⊕ₗ ℕᵒᵈ) :=
      fun _ _ hle => Sum.Lex.inl_le_inl_iff.2 hle
    obtain ⟨y, hy⟩ := (hasColimitsOfShape_nerve_iff _).1 hc (nerveMap hmono.functor)
    obtain ⟨o | n, rfl⟩ := toLex.surjective y
    · exact (Order.lt_succ o.down).not_ge
        (show (⟨Order.succ o.down⟩ : ULift.{2} Ordinal.{0}) ≤ o from
          Sum.Lex.inl_le_inl_iff.1 (hy.1 ⟨nerveEquiv.symm ⟨Order.succ o.down⟩, rfl⟩))
    · exact Nat.not_succ_le_self (OrderDual.ofDual n) (OrderDual.ofDual_le_ofDual.2
        (Sum.Lex.inr_le_inr_iff.1 ((isLUB_le_iff hy
          (b := toLex (Sum.inr (OrderDual.toDual (OrderDual.ofDual n + 1))))).2 (by
            rintro _ ⟨k, rfl⟩
            exact Sum.Lex.inl_le_inr _ _))))

end FoundationalLemmas.SiftedComplete
