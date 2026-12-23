import Canon.InfinityCat.DeltaOfSymmetric
import Canon.InfinityCat.GoodMonoidal
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CutBaseChange
import Canon.Lemmas.InfinityCat.MeetFamiliesGood
import Canon.Lemmas.InfinityCat.MeetFamiliesGoodMonoidal
import Canon.Lemmas.InfinityCat.RightAnodyne
import Canon.Lemmas.InfinityCat.SiftedDirected
import Mathlib.Data.Sum.Order

/-!
# Preservation of sifted colimits does not give goodness

In the linear order of the natural numbers followed by the natural numbers in reverse order the
increasing sequence of the first copy has no least upper bound, and the minimum carries every
least upper bound of a directed family of pairs to the least upper bound of the minima.  So with
the minimum as tensor product it is a monoidal infinity-category whose tensor products preserve
all small sifted colimits that exist and which is not good.

## Main results

* `FoundationalLemmas.GoodDelta.isLUB_inf_of_directed`: the minimum and directed suprema.
* `FoundationalLemmas.GoodDelta.preserves_and_not_isGoodMonoidal_chain`: the example.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat InfinityCat.MeetFam

namespace FoundationalLemmas.GoodDelta

/-- In a linear order the minimum of the components of a least upper bound of a directed family
of pairs is the least upper bound of the minima. -/
theorem isLUB_inf_of_directed {L : Type*} [LinearOrder L] {ι : Type*} (f : ι → OrderPair L)
    (hf : ∀ a b, ∃ j, f a ≤ f j ∧ f b ≤ f j) {x : OrderPair L} (hx : IsLUB (Set.range f) x) :
    IsLUB (Set.range fun i => (f i).fst ⊓ (f i).snd) (x.fst ⊓ x.snd) := by
  refine ⟨?_, fun y hy => le_of_not_gt fun hlt => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact inf_le_inf (hx.1 ⟨i, rfl⟩).1 (hx.1 ⟨i, rfl⟩).2
  obtain ⟨h₁, h₂⟩ := lt_inf_iff.1 hlt
  obtain ⟨i, hi⟩ : ∃ i, y < (f i).fst := by
    by_contra! h
    exact h₁.not_ge (hx.2 (show (⟨y, x.snd⟩ : OrderPair L) ∈ upperBounds _ from
      by rintro _ ⟨k, rfl⟩; exact ⟨h k, (hx.1 ⟨k, rfl⟩).2⟩)).1
  obtain ⟨j, hj⟩ : ∃ j, y < (f j).snd := by
    by_contra! h
    exact h₂.not_ge (hx.2 (show (⟨x.fst, y⟩ : OrderPair L) ∈ upperBounds _ from
      by rintro _ ⟨k, rfl⟩; exact ⟨(hx.1 ⟨k, rfl⟩).1, h k⟩)).2
  obtain ⟨k, hik, hjk⟩ := hf i j
  exact (lt_inf_iff.2 ⟨hi.trans_le hik.1, hj.trans_le hjk.2⟩).not_ge (hy ⟨k, rfl⟩)

/-- The natural numbers followed by the natural numbers in reverse order, with the minimum as
tensor product: every tensor product preserves the small sifted colimits, and one of them does
not exist, so this monoidal infinity-category is not good. -/
theorem preserves_and_not_isGoodMonoidal_chain {V : SSet.{u + 1}} {p : V ⟶ NDelta.{u + 1} 1}
    (h : IsDeltaOfSymmetric (MeetFam.proj (ULift.{u + 1} ℕ ⊕ₗ ℕᵒᵈ)) p) :
    IsDeltaMonoidal 1 p ∧
      (∀ K : SSet.{u + 1}, (∀ m, Small.{u} (K.obj m)) → IsSifted K →
        ∀ T, IsMonoidalProduct p T → PreservesColimitsOfShape K T) ∧
      ¬ IsGoodMonoidal p := by
  obtain ⟨t, sq⟩ := h
  refine ⟨isDeltaMonoidal_of_isPullback_cut sq (MeetFam.isSymmetricMonoidal_proj _),
    fun K _ hs T hT => (preservesColimitsOfShape_iff_of_isMonoidalProduct sq
      NDelta.cutsTwo_cut hT K).2 fun d x hx =>
        isLUB_inf_of_directed (fun k : K _⦋0⦌ => nerveEquiv (d.app _ k))
          (hs.exists_le_le _ fun e => nerve_le_of_edge d e) hx, fun hg => ?_⟩
  have hmono : Monotone fun a : ULift.{u + 1} ℕ =>
      (toLex (Sum.inl a) : ULift.{u + 1} ℕ ⊕ₗ ℕᵒᵈ) := fun _ _ hle =>
    Sum.Lex.inl_le_inl_iff.2 hle
  obtain ⟨y, hy⟩ := (hasColimitsOfShape_nerve_iff _).1
    (((hg.2 _ small_nerve_nat_obj (isSifted_nerve_of_semilatticeSup _)).1).of_iso
      (deltaIso sq (NDelta.cut_corolla 1))) (nerveMap hmono.functor)
  have hb : ∀ a, toLex (Sum.inl a) ≤ y := fun a => hy.1 ⟨nerveEquiv.symm a, rfl⟩
  obtain ⟨⟨a⟩ | ⟨k⟩, rfl⟩ := toLex.surjective y
  · exact Nat.not_succ_le_self a.down
      (show (⟨a.down + 1⟩ : ULift.{u + 1} ℕ) ≤ a from Sum.Lex.inl_le_inl_iff.1 (hb _))
  · have hub : toLex (Sum.inr (OrderDual.toDual (k + 1))) ∈ upperBounds
        (Set.range fun s => nerveEquiv ((nerveMap hmono.functor).app (op ⦋0⦌) s)) := by
      rintro _ ⟨s, rfl⟩
      exact Sum.Lex.inl_le_inr _ _
    exact Nat.not_succ_le_self k
      (OrderDual.ofDual_le_ofDual.2 (Sum.Lex.inr_le_inr_iff.1 (hy.2 hub)))

end FoundationalLemmas.GoodDelta
