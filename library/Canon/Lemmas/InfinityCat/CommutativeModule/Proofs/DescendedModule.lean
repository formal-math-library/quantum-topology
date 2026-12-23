import Canon.Lemmas.InfinityCat.CatTransfer.DescendedFamily
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.CommutativeModule.Proofs.AbsorbedTransport
import Canon.Lemmas.InfinityCat.CommutativeModule.Proofs.FirstVertexPullback
import Canon.Lemmas.InfinityCat.IsofibrationReplacement
import Canon.Lemmas.FurtherNotions.AssociatedMap.Cylinder
import Canon.Models.FurtherTheory.FirstVertex.Localization

/-!
# The family over the marked sets that absorbed objects come from

Let `M` be left tensored over the monoidal infinity-category underlying `q : V ⟶ N(Fin_*)`.  The
pairs of a family of objects of `V` and of an object of `M` over the products to which they are
absorbed depend on the first marked set of a chain alone.  So they come from a coCartesian fibration
over the marked sets, with a map to `V`.

## Main results

* `InfinityCat.ModuleExistence.exists_descended`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CobordismGeneral.FirstVertex MonoidalClosed FurtherNotions

namespace InfinityCat.ModuleExistence

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {r : M ⟶ associativeMonoidalTotal q}

variable (q r) in
/-- The family of objects that act, over the first marked set of the chain. -/
noncomputable def familyOverMarked :
    absorbedObjects q r ⟶ pullback q (NMarked.collapse (ι := Unit)) :=
  pullback.lift (absorbedObjects.family q r)
    (absorbedObjects.proj q r ≫ firstVertex (NMarked.{u} Unit)) (by
      rw [Category.assoc, coCartesianArrowsOver.start_comp, Category.assoc, map_arrowEnd,
        ← Category.assoc absorptionArrows, absorptionArrows_start, Category.assoc, Category.assoc])

/-- **The descended module.**  Families with an object over the products to which they are absorbed
come from a family over the marked sets. -/
theorem exists_descended (hq : IsSymmetricMonoidal q)
    (hr : IsLeftTensored (associativeMonoidal q) r) :
    ∃ (N : SSet.{u}) (S : N ⟶ pullback q (NMarked.collapse (ι := Unit)))
      (Φ : absorbedObjects q r ⟶ N)
      (hΦ : Φ ≫ S ≫ pullback.snd _ _ = absorbedObjects.proj q r ≫ firstVertex (NMarked.{u} Unit)),
      InfinityCat.IsIsofibration S ∧ IsCoCartesianFibration (S ≫ pullback.snd _ _) ∧
      (∀ e : N _⦋1⦌, IsCoCartesianEdge (S ≫ pullback.snd _ _) e →
        IsCoCartesianEdge (pullback.snd _ _) (S.app _ e)) ∧
      (∀ e : absorbedObjects q r _⦋1⦌, IsCoCartesianEdge (absorbedObjects.proj q r) e →
        IsCoCartesianEdge (S ≫ pullback.snd _ _) (Φ.app _ e)) ∧
      (∀ c, IsEquivalence (fibreMapOver (firstVertex (NMarked.{u} Unit)) Φ hΦ c)) ∧
      AreNaturallyEquivalentOver (pullback.snd _ _) (Φ ≫ S) (familyOverMarked q r) := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (nerve (NMarked.{u} Unit).Elements) := inferInstance
  have hE := absorbedObjects.isCoCartesianFibration_proj hq hr
  obtain ⟨M₀, s₀, P, a, p, Ψ, hs₀, sq, hΨ⟩ := exists_descended_coCartesianFibration
    (isLocalizationAt_firstVertex (NMarked.{u} Unit)) hE
    (fun σ hσ F hF => absorbedObjects.isEquivalence_of_fixesFirst hq hr σ hσ F hF)
  have sqT := IsPullback.of_hasPullback q (NMarked.collapse (ι := Unit))
  have hρ := hq.1.of_isPullback sqT
  have hP := hs₀.of_isPullback sq
  have := hP.1
  have := hE.1
  have := hs₀.1
  have := hρ.1
  obtain ⟨hΨp, hΨc, g, hg, hgc, h₁, h₂⟩ := CatTransfer.exists_inverse_preserving hP hE hΨ
  -- the map to the algebra
  have hfam : familyOverMarked q r ≫ pullback.snd _ _ =
      absorbedObjects.proj q r ≫ firstVertex (NMarked.{u} Unit) := pullback.lift_snd _ _ _
  have hfamc : ∀ e : absorbedObjects q r _⦋1⦌, IsCoCartesianEdge (absorbedObjects.proj q r) e →
      IsCoCartesianEdge (pullback.snd q NMarked.collapse) ((familyOverMarked q r).app _ e) :=
    fun e he => by
      refine IsCoCartesianEdge.of_isPullback sqT ?_
      rw [← NatTrans.comp_app_apply, familyOverMarked, pullback.lift_fst]
      exact ((absorbedObjects.isCoCartesianEdge_proj_iff hq hr e).1 he).1
  obtain ⟨R₀, hR₀, hR₀c, hR₀Ψ⟩ := exists_map_of_firstVertex hs₀ hρ sq
    (Θ := Ψ ≫ familyOverMarked q r) (by rw [Category.assoc, hfam, ← Category.assoc, hΨp, sq.w])
    (fun e he => hfamc _ (hΨc e he))
  obtain ⟨N, w, S, hwS, hw, hS, hN, hNc⟩ := exists_isIsofibration_over hs₀ hρ hR₀ hR₀c
  have := hN.1
  obtain ⟨hwN, hwc, -⟩ := CatTransfer.exists_inverse_preserving hs₀ hN hw
  have haw : (a ≫ w) ≫ S ≫ pullback.snd _ _ = p ≫ firstVertex (NMarked.{u} Unit) := by
    rw [Category.assoc, hwN, sq.w]
  refine ⟨N, S, g ≫ a ≫ w, by rw [Category.assoc, haw, ← Category.assoc, hg], hS, hN, hNc,
    fun e he => hwc _ ((Straightening.isCoCartesianEdge_app_iff_of_isPullback hs₀ sq _).2
      (hgc e he)), fun c => ?_, ?_⟩
  · have h₃ := AssociatedMap.isEquivalence_fibreMapOver_of_isPullback sq hw (h := haw) c
    have hge : IsEquivalenceOver (absorbedObjects.proj q r) p g := ⟨hg, Ψ, hΨp,
      CatTransfer.areNaturallyEquivalentOver_symm hE h₂,
      CatTransfer.areNaturallyEquivalentOver_symm hP h₁⟩
    refine (congrArg IsEquivalence ((cancel_mono (fibre _ _).ι).1 ?_)).mp
      ((hge.isEquivalence_fibreMap c).comp h₃)
    rw [Category.assoc, fibreMapOver_ι, fibreMapOver_ι, Straightening.fibreMap_ι_assoc]
  · have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_left g hR₀Ψ
    have h₄ := h₂.comp_of_comm (q := pullback.snd q NMarked.collapse) (familyOverMarked q r)
      (firstVertex (NMarked.{u} Unit)) hfam
    rw [Category.assoc, Category.id_comp] at h₄
    refine CatTransfer.areNaturallyEquivalentOver_trans hρ ?_ h₄
    rwa [Category.assoc, Category.assoc, hwS]

end InfinityCat.ModuleExistence
