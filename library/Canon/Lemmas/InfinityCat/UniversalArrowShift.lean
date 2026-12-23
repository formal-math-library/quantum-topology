import Canon.Lemmas.CategoryTheory.UniversalArrowShift
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.InfinityCat.Stable.UniversalOfHomotopyBijective
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.InfinityCat.UniversalArrowInitial

/-!
# Universal arrows out of shifts

A functor of stable infinity-categories that preserves small colimits has a universal arrow out
of every shift of an object that has one, to the shift of its target.

## Main results

* `InfinityCat.IsUniversalArrow.exists_of_isShift`: the universal arrow out of the shift.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace InfinityCat

variable {C D : SSet.{u}}

/-- **A universal arrow out of a shift.** -/
theorem IsUniversalArrow.exists_of_isShift [UnivLE.{w, u}] [Quasicategory C] [Quasicategory D]
    (hD : IsStableCategory D) (hC : IsStableCategory C) {G : D ⟶ C}
    (hG : SSet.PreservesSmallColimits.{w} G) {x y : C _⦋0⦌} {d : D _⦋0⦌}
    {e : Edge x (G.app _ d)} (he : IsUniversalArrow G e) {n : ℤ} (h : IsShift C n x y) :
    ∃ (d' : D _⦋0⦌) (e' : Edge y (G.app _ d')), IsShift D n d d' ∧ IsUniversalArrow G e' := by
  let := suspensionHasShift hD
  let := suspensionHasShift hC
  have hG₀ : ∀ z, IsZeroVertex D z → IsZeroVertex C (G.app _ z) := fun _ hz =>
    isZeroVertex_app_of_preservesSmallColimits hG hC.exists_zero hz
  have hG₂ := (preservesSmallColimits_iff G).1 hG (Λ[2, 0] : SSet.{u}) fun _ => inferInstance
  obtain ⟨ε, -⟩ := exists_shiftOneIso hG₂ hG₀ (suspensionShiftIso hD) (suspensionShiftIso hC)
    hD.exists_zero (hasColimitsOfShape_of_hasFiniteColimits (hasFiniteColimits_of_stable hD) _)
  let M := (hoFunctor.map G).toFunctor
  let : M.CommShift ℤ := Functor.CommShift.ofOne ε
  let η : hoObj x ⟶ M.obj (hoObj d) := HomotopyCategory.homMk e.toTruncated
  have hη : M.IsUniversalArrowTo η := fun W => by
    obtain ⟨v, rfl⟩ := HomotopyCategory.mk_surjective W
    exact he.bijective_homMk v
  obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hC) hC n x y).1 h
  obtain ⟨d', hd'⟩ :=
    HomotopyCategory.mk_surjective ((shiftFunctor (hoFunctor.obj D) n).obj (hoObj d))
  let j : (hoObj d)⟦n⟧ ≅ hoObj d' := eqToIso hd'.symm
  let ξ : hoObj y ⟶ M.obj (hoObj d') :=
    a.inv ≫ (η⟦n⟧' ≫ (M.commShiftIso n).inv.app _) ≫ M.map j.hom
  have hξ : M.IsUniversalArrowTo ξ :=
    (Functor.IsUniversalArrowTo.precomp_iff _ _).2
      ((Functor.IsUniversalArrowTo.postcomp_iff j.hom _).2 (hη.shift n))
  obtain ⟨e', he'⟩ := TwoCells.exists_homMk_eq (E := C) (x := y) (y := G.app _ d') ξ
  refine ⟨d', e', (isShift_iff (suspensionShiftIso hD) hD n d d').2 ⟨j⟩,
    underObjects.isUniversalArrow_of_isStronglyInitial
      (isStronglyInitial_underObjects_of_homMk hD hC G hG₀
        (fun w hw => isPushoutSquare_comp_of_preserves hG₂ hw) e' (fun z δ => ?_)
        (fun f hf => ?_) (underObjects.base_ofEdge _) ?_)⟩
  · obtain ⟨g, hg⟩ := (hξ (hoObj z)).surjective (HomotopyCategory.homMk δ.toTruncated)
    obtain ⟨f, hf⟩ := TwoCells.exists_homMk_eq g
    refine ⟨f, Eq.trans ?_ hg⟩
    exact congrArg₂ (· ≫ ·) he'
      ((Truncated.mapHomotopyCategory_homMk _ _).symm.trans (congrArg M.map hf))
  · have h₁ : ξ ≫ M.map (HomotopyCategory.homMk f.toTruncated) = ξ := by
      refine Eq.trans ?_ (hf.trans he')
      exact (congrArg₂ (· ≫ ·) he'.symm (Truncated.mapHomotopyCategory_homMk _ _))
    have h₂ : HomotopyCategory.homMk f.toTruncated = 𝟙 _ :=
      (hξ _).injective (h₁.trans ((Category.comp_id _).symm.trans
        (congrArg (ξ ≫ ·) (M.map_id _).symm)))
    rw [h₂]
    infer_instance
  · rw [SSet.yonedaEquiv_symm_zero]
    refine (congrArg (_ ≫ ·) (underObjects.homotopy_const_ofEdge e' _)).trans ?_
    rw [lift_snd_assoc, Category.id_comp]

end InfinityCat

end
