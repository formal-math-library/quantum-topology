import Canon.Lemmas.InfinityCat.CatTransfer.HomotopicDiagrams
import Canon.Lemmas.InfinityCat.ModuleCategory.Uniqueness
import Canon.Lemmas.FurtherNotions.AssociatedMap.Cylinder

/-!
# Constant families amount to identities

A coCartesian fibration over a cylinder `K × Δ¹` that is pulled back from `K` amounts to the
identity map.

## Main results

* `InfinityCat.isAssociatedMap_id`
* `InfinityCat.isAssociatedMap_id_of_isClassifyingEquivalence`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits
open FurtherNotions.AssociatedMap (isAssociatedMap_of_arrows isEquivalence_fibreMapOver_of_isPullback)

namespace InfinityCat

variable {K D : SSet.{u}} [Quasicategory K] {q : D ⟶ K}

/-- **A constant family amounts to the identity.** -/
theorem isAssociatedMap_id (hq : IsCoCartesianFibration q) {E : SSet.{u}} {a : E ⟶ D}
    {P : E ⟶ K ⊗ Δ[1]} (sq : IsPullback a P q (fst _ _)) : IsAssociatedMap P q (𝟙 D) := by
  have hP := hq.of_isPullback sq
  have := hq.1
  have := hP.1
  have hs : IsCoCartesianFibration (𝟙 D ≫ q) := (Category.id_comp q).symm ▸ hq
  let κ : D ⊗ Δ[1] ⟶ E := sq.lift (fst _ _) ((𝟙 D ≫ q) ▷ Δ[1]) (by
    rw [whiskerRight_fst, Category.id_comp])
  have hκ : κ ≫ P = (𝟙 D ≫ q) ▷ Δ[1] := sq.lift_snd _ _ _
  have hκa : κ ≫ a = fst _ _ := sq.lift_fst _ _ _
  have hedge : ∀ (e : D _⦋1⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌), IsCoCartesianEdge (𝟙 D ≫ q) e →
      IsCoCartesianEdge P (κ.app _ (e, t)) := fun e t he =>
    (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq sq _).1 ((congrArg _
      (congrArg (fun φ : D ⊗ Δ[1] ⟶ D => φ.app _ (e, t)) hκa)).mpr (Category.id_comp q ▸ he))
  have key : ∀ {ι : ∀ X : SSet.{u}, X ⟶ X ⊗ Δ[1]} (_ : ∀ X, ι X ≫ fst _ _ = 𝟙 X) {s : D ⟶ K}
      (_ : s = q) (h : (ι D ≫ κ) ≫ P = s ≫ ι K) (k : K _⦋0⦌),
        IsEquivalence (fibreMapOver (ι K) (ι D ≫ κ) h k) := by
    rintro ι hι s rfl h k
    have sq' : IsPullback (ι D ≫ κ) s P (ι K) := by
      refine IsPullback.of_right ?_ h sq
      rw [Category.assoc, hκa, hι, hι]
      exact IsPullback.id_horiz s
    have e := isEquivalence_fibreMapOver_of_isPullback sq' (CatTransfer.isEquivalenceOver_refl P)
      (h := by rw [Category.comp_id, sq'.w]) k
    simpa only [Category.comp_id] using e
  refine isAssociatedMap_of_arrows hP hq hs (κ := κ) (h := ι₁ ≫ κ) hκ hedge
    (key (ι := fun _ => ι₀) ι₀_fst (Category.id_comp q) _)
    (by rw [Category.assoc, hκ, ι₁_comp, Category.id_comp])
    (fun e he => hedge e _ ((Category.id_comp q).symm ▸ he))
    (key (ι := fun _ => ι₁) ι₁_fst rfl _) ?_
  rw [Category.id_comp]
  exact CatTransfer.areNaturallyEquivalentOver_rfl _

/-- A constant diagram amounts to the identity of the infinity-category that it classifies. -/
theorem isAssociatedMap_id_of_isClassifyingEquivalence
    {φ : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {c : catElements φ ⟶ D}
    (h : IsClassifyingEquivalence φ q c) : IsAssociatedMap
      (catElements.proj (SSet.uliftFunctor.{u + 1, u}.map (fst K Δ[1]) ≫ φ)) q (𝟙 D) := by
  obtain ⟨e, -, he⟩ := h.2.exists_baseChange (isCoCartesianFibration_catElementsProj _) h.1
    (isPullback_elementsPull CatObj.forget (fst K Δ[1]) φ)
    (IsPullback.of_hasPullback q (fst K Δ[1]))
  exact (isAssociatedMap_id h.1 (IsPullback.of_hasPullback _ _)).of_isEquivalenceOver he
    (isCoCartesianFibration_catElementsProj _)

end InfinityCat
