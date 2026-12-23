import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.CommutativeModuleRightAdjoint

/-!
# Linear functors that are equivalences

A linear functor of modules over a symmetric monoidal infinity-category whose underlying functor is
an equivalence is an equivalence on every fibre by Segal's condition, hence an equivalence.

See more: Lurie, *Higher algebra*, Section 4.5.1, and *Higher topos theory*, 3.3.1.5.

## Main results

* `InfinityCat.IsCommutativeModule.isEquivalence_of_underlying`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat.IsCommutativeModule

variable {V M N : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {s' : N ⟶ NMarked.{u} Unit} {r' : N ⟶ V}

/-- A linear functor of modules whose underlying functor is an equivalence is an equivalence. -/
theorem isEquivalence_of_underlying (h : IsCommutativeModule q s r)
    (h' : IsCommutativeModule q s' r') {F : M ⟶ N} (hFr : F ≫ r' = r) (hFs : F ≫ s' = s)
    (hF : ∀ e, IsCoCartesianEdge s e → IsCoCartesianEdge s' (F.app _ e))
    (h₀ : IsEquivalence (fibreMap F hFs (NMarked.pt 0))) : IsEquivalence F := by
  subst hFs
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  refine isEquivalence_of_fibrewise h'.isCoCartesianFibration h.isCoCartesianFibration hF
    fun x => ?_
  obtain ⟨n, rfl⟩ := NMarked.exists_pt_eq x
  obtain ⟨T, hT, hE⟩ := h.exists_segal_swap n
  obtain ⟨T', hT', hE'⟩ := h'.exists_segal_swap n
  have := h₀.2.1
  have := (h.isCoCartesianFibration_algebraOver Unit).1
  have := quasicategory_fibre (pullback.snd q (NMarked.collapse : NMarked.{u} Unit ⟶ NFin.{u}))
    (NMarked.pt n)
  have hp : fibreMap F rfl (NMarked.pt n) ≫
      fibreMap h'.toAlgebraOver h'.toAlgebraOver_snd (NMarked.pt n) =
        fibreMap h.toAlgebraOver h.toAlgebraOver_snd (NMarked.pt n) := by
    rw [← cancel_mono (fibre (pullback.snd q NMarked.collapse) (NMarked.pt n)).ι]
    simp only [fibreMap, Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc,
      h.comp_toAlgebraOver h' hFr rfl]
  refine IsEquivalence.of_comp_right hE'
    ((hE.comp (h₀.whiskerRight _)).of_areNaturallyEquivalent ?_)
  rw [lift_whiskerRight, comp_lift, hp]
  have H : AreNaturallyEquivalent (fibreMap F rfl (NMarked.pt n) ≫ T')
      (T ≫ fibreMap F (rfl : F ≫ s' = F ≫ s') (NMarked.pt 0)) :=
    hT.areNaturallyEquivalent_fibreMap h'.isCoCartesianFibration F rfl hF hT'
  exact H.symm.lift_left _

end InfinityCat.IsCommutativeModule
