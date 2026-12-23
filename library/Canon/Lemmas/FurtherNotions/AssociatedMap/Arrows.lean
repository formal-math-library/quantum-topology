import Canon.InfinityCat.EnvelopingAlgebra.ModuleCategory
import Canon.Lemmas.InfinityCat.CartesianEquivalenceOver
import Canon.Lemmas.InfinityCat.CatElements.Classifier
import Canon.Lemmas.InfinityCat.CoCartesianArrowsOver.Fibre
import Canon.Lemmas.InfinityCat.ModuleUnit.PromotedLiftsFibre

/-!
# A criterion for associated maps

Let `P : E ⟶ K × Δ¹` be a coCartesian fibration.  A map `r : X ⟶ Y` of coCartesian fibrations over
`K` is associated to `P` as soon as the two parts of `E` are equivalent to `X` and `Y` and each
object `x` of `X` has, naturally in `x`, a coCartesian edge over `{k} × Δ¹` that starts at `x` and
ends at `r x`.

## Main results

* `FurtherNotions.AssociatedMap.isAssociatedMap_of_arrows`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed InfinityCat

namespace FurtherNotions.AssociatedMap

variable {K E X Y : SSet.{u}} {P : E ⟶ K ⊗ Δ[1]} {q : Y ⟶ K} {r : X ⟶ Y}

/-- The edge `{k} × Δ¹` of the cylinder, for all `k`. -/
noncomputable abbrev cylinderEdges (K : SSet.{u}) : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (K ⊗ Δ[1]) :=
  curry (β_ Δ[1] K).hom

/-- The edges of the cylinder start in the first end. -/
theorem cylinderEdges_arrowEnd_zero : cylinderEdges K ≫ arrowEnd (K ⊗ Δ[1]) 0 = ι₀ := by
  rw [curry_arrowEnd]
  rfl

/-- The edges of the cylinder end in the last end. -/
theorem cylinderEdges_arrowEnd_one : cylinderEdges K ≫ arrowEnd (K ⊗ Δ[1]) 1 = ι₁ := by
  rw [curry_arrowEnd]
  rfl

variable (P) in
/-- The last part is the restriction to the last end. -/
theorem isPullback_lastPart : IsPullback (lastPart P).ι (lastPart.proj P) P ι₁ := by
  refine IsPullback.mk' ?_ (fun Z a b h₁ h₂ => (cancel_mono _).1 h₁) fun Z a b h => ?_
  · refine CartesianMonoidalCategory.hom_ext _ _ rfl ?_
    rw [Category.assoc, fibre_ι_comp]
    rfl
  · refine ⟨Subcomplex.lift a (range_le_fibre _ _ _ ?_), Subcomplex.lift_ι _ _, ?_⟩
    · rw [reassoc_of% h]
      rfl
    · rw [← Category.assoc, Subcomplex.lift_ι, reassoc_of% h, ι₁_fst, Category.comp_id]

/-- A map over a map of bases is an equivalence on a fibre for any name of the map of bases. -/
theorem isEquivalence_fibreMapOver_congr {A B S T : SSet.{u}} {a : A ⟶ S} {b : B ⟶ T}
    {g g' : S ⟶ T} (hg : g = g') {F : A ⟶ B} {h : F ≫ b = a ≫ g} {h' : F ≫ b = a ≫ g'} {s : S _⦋0⦌}
    (hF : IsEquivalence (fibreMapOver g F h s)) : IsEquivalence (fibreMapOver g' F h' s) := by
  subst hg
  exact hF

/-- **Associated maps from coCartesian edges.**  Let `κ` send an object `x` of `X` over `k` to a
coCartesian edge over `{k} × Δ¹`, compatibly with an equivalence of `X` with the first part of `E`,
and let `h` be an equivalence of `Y` with the last part.  If the edges end at the images of `r x`,
the map `r` is associated to `P`. -/
theorem isAssociatedMap_of_arrows [Quasicategory K] (hP : IsCoCartesianFibration P)
    (hq : IsCoCartesianFibration q) (hs : IsCoCartesianFibration (r ≫ q)) {κ : X ⊗ Δ[1] ⟶ E}
    (hκ : κ ≫ P = (r ≫ q) ▷ Δ[1])
    (hκc : ∀ (e : X _⦋1⦌) (t : (Δ[1] : SSet.{u}) _⦋1⦌), IsCoCartesianEdge (r ≫ q) e →
      IsCoCartesianEdge P (κ.app _ (e, t)))
    (hκ₀ : ∀ k, IsEquivalence (fibreMapOver ι₀ (ι₀ ≫ κ)
      (show (ι₀ ≫ κ) ≫ P = (r ≫ q) ≫ ι₀ by rw [Category.assoc, hκ, ι₀_comp]) k))
    {h : Y ⟶ E} (hh : h ≫ P = q ≫ ι₁)
    (hhc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge P (h.app _ e))
    (hh₁ : ∀ k, IsEquivalence (fibreMapOver ι₁ h hh k))
    (hκh : AreNaturallyEquivalentOver P (ι₁ ≫ κ) (r ≫ h)) : IsAssociatedMap P q r := by
  -- the objects of `X` give coCartesian edges
  have hsrc : ∀ i : Fin 2, lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 X) ≫ (β_ Δ[1] X).hom =
      lift (𝟙 X) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := fun i =>
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  obtain ⟨c, hc, hca⟩ := coCartesianArrowsOver.exists_lift (p := P) (g := cylinderEdges K) (r ≫ q)
    ((β_ Δ[1] X).hom ≫ κ) (by
      rw [Category.assoc, hκ, uncurry_natural_left, uncurry_curry]
      exact (BraidedCategory.braiding_naturality_right Δ[1] (r ≫ q)).symm) (fun x => by
      rw [SSet.yonedaEquiv_comp, NatTrans.comp_app_apply]
      exact hκc ((SSet.const x : Δ[1] ⟶ X).app _ (SSet.yonedaEquiv (𝟙 Δ[1]))) _
        ((InfinityCat.const_app_edge x _).symm ▸ isCoCartesianEdge_σ hs.1 x))
  have hcs : c ≫ coCartesianArrowsOver.start P (cylinderEdges K) = ι₀ ≫ κ := by
    rw [coCartesianArrowsOver.start, ← Category.assoc, hca, curry_arrowEnd, reassoc_of% hsrc 0]
    rfl
  have hcf : c ≫ coCartesianArrowsOver.finish P (cylinderEdges K) = ι₁ ≫ κ := by
    rw [coCartesianArrowsOver.finish, ← Category.assoc, hca, curry_arrowEnd, reassoc_of% hsrc 1]
    rfl
  have hA := coCartesianArrowsOver.isCoCartesianFibration_proj (g := cylinderEdges K) hP
  have hceq : IsEquivalenceOver (r ≫ q) (coCartesianArrowsOver.proj P (cylinderEdges K)) c := by
    refine isEquivalenceOver_of_fibreMap hA hs hc (fun e he => ?_) fun k => ?_
    · refine coCartesianArrowsOver.isCoCartesianEdge_proj_of_start hP ?_
      rw [← NatTrans.comp_app_apply, hcs]
      exact hκc e _ he
    · refine (coCartesianArrowsOver.isEquivalence_startFibre hP k).of_comp_right ?_
      have h₀ := isEquivalence_fibreMapOver_congr cylinderEdges_arrowEnd_zero.symm
        (h' := by rw [Category.assoc, hκ, ι₀_comp, cylinderEdges_arrowEnd_zero]) (hκ₀ k)
      refine (congrArg IsEquivalence ((cancel_mono (fibre P _).ι).1 ?_)).mp h₀
      rw [fibreMapOver_ι, Category.assoc, fibreMapOver_ι, ← hcs]
      rfl
  -- the objects of `Y` are those of the last part
  have sq := isPullback_lastPart P
  have hL := hP.of_isPullback sq
  let h' : Y ⟶ (lastPart P : SSet.{u}) := sq.lift h q hh
  have hheq : IsEquivalenceOver q (lastPart.proj P) h' := by
    refine isEquivalenceOver_of_fibreMap hL hq (sq.lift_snd _ _ _) (fun e he => ?_) fun k => ?_
    · refine (Straightening.isCoCartesianEdge_app_iff_of_isPullback hP sq _).1 ?_
      rw [← NatTrans.comp_app_apply, sq.lift_fst]
      exact hhc e he
    · have : Quasicategory (fibre (lastPart.proj P) k : SSet.{u}) :=
        have := hL.1
        quasicategory_fibre _ k
      refine (isEquivalence_of_isIso (fibreIsoOfIsPullback sq k).hom).of_comp_right ?_
      refine (congrArg IsEquivalence ((cancel_mono (fibre P _).ι).1 ?_)).mp (hh₁ k)
      rw [fibreMapOver_ι, Category.assoc, fibreIsoOfIsPullback_hom_ι,
        Straightening.fibreMap_ι_assoc, sq.lift_fst]
  obtain ⟨-, -, m, hm, -, hm₁, hm₂⟩ := CatTransfer.exists_inverse_preserving hs hA hceq
  obtain ⟨-, -, t, ht, -, ht₁, ht₂⟩ := CatTransfer.exists_inverse_preserving hq hL hheq
  have := hA.1
  have := hq.1
  have := hL.1
  have hct : (c ≫ transportArrows.target P) ≫ (lastPart P).ι = ι₁ ≫ κ := hcf
  have hpr : transportArrows.target P ≫ lastPart.proj P = transportArrows.proj P := by
    refine Eq.trans (congrArg (· ≫ fst K Δ[1])
      (coCartesianArrowsOver.finish_comp (p := P) (g := cylinderEdges K))) ?_
    rw [Category.assoc, cylinderEdges_arrowEnd_one, ι₁_fst, Category.comp_id]
  have hκh' : AreNaturallyEquivalentOver (lastPart.proj P) (c ≫ transportArrows.target P)
      (r ≫ h') :=
    AreNaturallyEquivalentOver.baseChangeOver sq hP hκh (i := 𝟙 _)
      (by rw [hct, Category.id_comp])
      (by rw [Category.assoc, sq.lift_fst, Category.id_comp])
      (by rw [Category.assoc, sq.lift_snd, Category.assoc, hpr, hc])
  have h₁ := CatTransfer.areNaturallyEquivalentOver_comp_left (m ≫ r) ht₁
  have h₂ := CatTransfer.areNaturallyEquivalentOver_comp_left m
    (CatTransfer.areNaturallyEquivalentOver_comp_right t ht
      (CatTransfer.areNaturallyEquivalentOver_symm hL hκh'))
  have h₃ := CatTransfer.areNaturallyEquivalentOver_comp_right (r := q)
    (transportArrows.target P ≫ t) (by rw [Category.assoc, ht, hpr]) hm₂
  simp only [Category.assoc, Category.comp_id, Category.id_comp] at h₁ h₂ h₃
  exact ⟨m, t, ⟨hm, c, hc, CatTransfer.areNaturallyEquivalentOver_symm hA hm₂,
    CatTransfer.areNaturallyEquivalentOver_symm hs hm₁⟩, ⟨ht, h', sq.lift_snd _ _ _,
    CatTransfer.areNaturallyEquivalentOver_symm hL ht₂,
    CatTransfer.areNaturallyEquivalentOver_symm hq ht₁⟩,
    CatTransfer.areNaturallyEquivalentOver_trans hq h₁
      (CatTransfer.areNaturallyEquivalentOver_trans hq h₂ h₃)⟩

end FurtherNotions.AssociatedMap
