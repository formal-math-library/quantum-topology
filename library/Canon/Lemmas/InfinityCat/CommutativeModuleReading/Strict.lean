import Canon.InfinityCat.CommutativeModule
import Canon.Lemmas.InfinityCat.EquivalencePullback
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.InverseOverBase

/-!
# Functors to a module that agree strictly on the algebra

An object of a module over a symmetric monoidal infinity-category `q` has a family of objects of `q`
as a part.  If a functor to a module has the family that is wanted only up to natural equivalence,
then a functor equivalent to it has this family strictly.

## Main results

* `InfinityCat.IsCommutativeModule.exists_comp_eq`: a functor to a module can be corrected so that
  it has a given family of objects of the algebra.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {V T W : SSet.{u}} {q : V ⟶ NFin.{u}} {s : T ⟶ NMarked.{u} Unit} {r : T ⟶ V}

/-- If the part in the algebra of a functor `P` to a module is naturally equivalent to `r'`, then a
functor that is naturally equivalent to `P` over the marked sets has the part `r'`. -/
theorem IsCommutativeModule.exists_comp_eq (h : IsCommutativeModule q s r) {P : W ⟶ T}
    {r' : W ⟶ V} (hP : AreNaturallyEquivalentOver q (P ≫ r) r') :
    ∃ P' : W ⟶ T, P' ≫ r = r' ∧ P' ≫ s = P ≫ s ∧ AreNaturallyEquivalentOver s P P' := by
  have := h.isCoCartesianFibration.1
  have := hP.innerFibration
  obtain ⟨H, h₀, h₁, hq, hH⟩ := hP.exists_invertibleTransformation
  have hw : H ≫ q = (fst W Δ[1] ≫ P ≫ s) ≫ NMarked.collapse := by
    rw [hq, Category.assoc, Category.assoc, Category.assoc, h.comp_eq]
  let K : W ⊗ Δ[1] ⟶ pullback q NMarked.collapse := pullback.lift H (fst _ _ ≫ P ≫ s) hw
  have hK : IsInvertibleTransformation K := fun w => by
    refine isInvertibleEdge_of_isPullback (IsPullback.of_hasPullback q NMarked.collapse) _ ?_
      (s := (P ≫ s).app _ w) ?_
    · refine isInvertibleEdge_of_edge_eq (f := Edge.mk' _) ?_ (hH w)
      refine Eq.trans ?_ (yonedaEquiv_comp _ _)
      rw [Category.assoc, pullback.lift_fst]
      rfl
    · refine (yonedaEquiv_comp _ _).symm.trans ?_
      rw [Category.assoc, pullback.lift_snd]
      exact component_fst_comp (P ≫ s) w
  obtain ⟨G, hG₀, hG, hGi⟩ := h.isIsofibration.exists_lift_transformation P K (pullback.hom_ext
    (by rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, h₀])
    (by rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, ι₀_fst_assoc])) hK
  have hGr : G ≫ r = H := by
    simpa only [K, Category.assoc, pullback.lift_fst] using congrArg (· ≫ pullback.fst _ _) hG
  have hGs : G ≫ s = fst _ _ ≫ P ≫ s := by
    simpa only [K, Category.assoc, pullback.lift_snd] using congrArg (· ≫ pullback.snd _ _) hG
  refine ⟨ι₁ ≫ G, ?_, ?_, areNaturallyEquivalentOver_of_transformation G hG₀ rfl hGs hGi⟩
  · rw [Category.assoc, hGr, h₁]
  · rw [Category.assoc, hGs, ι₁_fst_assoc]

end InfinityCat
