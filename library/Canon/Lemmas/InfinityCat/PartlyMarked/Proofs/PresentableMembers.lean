/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.InfinityCat.PresentablyMonoidal
import Canon.Lemmas.InfinityCat.CommutativeModules.UnderlyingColimits
import Canon.Lemmas.InfinityCat.PartlyMarked.Members
import Canon.Lemmas.InfinityCat.PartlyMarked.PairFamily
import Canon.Lemmas.InfinityCat.PartlyMarked.Proofs.PresentableLift

/-!
# The members of the family of a pair of modules are presentable

The members of the family of a pair of presentable modules over a presentably symmetric monoidal
infinity-category are the underlying infinity-categories of the algebra and of the two modules.  So
they are presentable.

## Main results

* `InfinityCat.IsPresentableCommutativeModule.exists_isPresentable_fibre`: the underlying
  infinity-category of a presentable module is presentable.
* `InfinityCat.PairFamily.isPresentable_member`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- The underlying infinity-category of a presentable module is presentable. -/
theorem IsPresentableCommutativeModule.exists_isPresentable_fibre {V M : SSet.{u}}
    {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
    (hM : IsPresentableCommutativeModule.{w} q s r) :
    ∃ _ : Quasicategory (fibre s (NMarked.pt 0) : SSet.{u}),
      IsPresentable.{w} (fibre s (NMarked.pt 0) : SSet.{u}) := by
  obtain ⟨h, -, ⟨_, hP⟩, -⟩ := hM
  let r' := commutativeModuleRestrictionToMonoidal q s r h.comp_eq
  have hsq : IsPullback (pullback.fst s NMarked.cut) (r' ≫ associativeMonoidal q) s
      NMarked.cut := by
    rw [show r' ≫ associativeMonoidal q = pullback.snd s NMarked.cut from pullback.lift_snd _ _ _]
    exact IsPullback.of_hasPullback _ _
  have hv : NMarked.cut.{u}.app _ (NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌) = NMarked.pt 0 :=
    ComposableArrows.ext₀ rfl
  obtain ⟨e, -⟩ := PartlyMarked.exists_fibreIso hsq hv
  have := h.isCoCartesianFibration.1
  have := quasicategory_fibre s (NMarked.pt 0)
  exact ⟨inferInstance, (isEquivalence_of_isIso e.hom).isPresentable_iff.1 hP⟩

namespace PairFamily

variable {V N M : SSet.{u}} {q : V ⟶ NFin.{u}} {sN : N ⟶ NMarked.{u} Unit} {rN : N ⟶ V}
  {sM : M ⟶ NMarked.{u} Unit} {rM : M ⟶ V} (F : PairFamily q sN rN sM rM)

/-- A fibre of the family that is one of a presentable part is presentable. -/
theorem exists_isPresentable_of_isPullback {X S : SSet.{u}} {t : X ⟶ F.total} {p : X ⟶ S}
    {g : S ⟶ nerve (PartlyMarked.{u} (Fin 2))} (sq : IsPullback t p F.proj g) {s : S _⦋0⦌}
    {d : PartlyMarked.{u} (Fin 2)} (hs : g.app _ s = nerveEquiv.symm d)
    (h : ∃ _ : Quasicategory (fibre p s : SSet.{u}), IsPresentable.{w} (fibre p s : SSet.{u})) :
    ∃ _ : Quasicategory (fibre F.proj (nerveEquiv.symm d) : SSet.{u}),
      IsPresentable.{w} (fibre F.proj (nerveEquiv.symm d) : SSet.{u}) := by
  obtain ⟨_, h⟩ := h
  obtain ⟨e, -⟩ := PartlyMarked.exists_fibreIso sq hs
  have := F.isCoCartesianFibration.1
  have := quasicategory_fibre F.proj (nerveEquiv.symm d)
  exact ⟨this, (isEquivalence_of_isIso e.hom).isPresentable_iff.1 h⟩

/-- The members are presentable. -/
theorem isPresentable_member
    (hq : ∃ h, SymmetricMonoidalInfinityCategory.IsPresentablySymmetricMonoidal.{w} ⟨V, q, h⟩)
    (hN : IsPresentableCommutativeModule.{w} q sN rN)
    (hM : IsPresentableCommutativeModule.{w} q sM rM) (c : Option (Fin 2)) :
    ∃ _ : Quasicategory (PartlyMarked.member F.proj c),
      IsPresentable.{w} (PartlyMarked.member F.proj c) := by
  rcases c with _ | a
  · obtain ⟨_, h, -⟩ := hq
    exact F.exists_isPresentable_of_isPullback F.isPullback_ofAlgebra (s := NFin.pt 1)
      (ComposableArrows.ext₀ rfl) h
  · fin_cases a
    · exact F.exists_isPresentable_of_isPullback F.isPullback_ofFst (s := NMarked.pt 0)
        (ComposableArrows.ext₀ rfl) hN.exists_isPresentable_fibre
    · exact F.exists_isPresentable_of_isPullback F.isPullback_ofSnd (s := NMarked.pt 0)
        (ComposableArrows.ext₀ rfl) hM.exists_isPresentable_fibre

end PairFamily

end InfinityCat
