import Canon.Lemmas.AdditionalLemmas.PBordSegal.SharpPullback
import Canon.Lemmas.HigherCat.MonoWeakEquivalence

/-!
# Maps that are products over every simplex

A map of simplicial sets that is a product over every simplex of its target is sharp, so that every
fibre product with it is a homotopy fibre product.

## Main results

* `HigherCat.isSharp_of_isPullback_tensor`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace HigherCat

open AdditionalLemmas.PBordSegal Published2.SharpMap

variable {X B : SSet.{u}} {q : X ⟶ B}

/-- The product with a simplicial set, as a base change. -/
theorem isPullback_whiskerLeft_snd (H : SSet.{u}) {A A' : SSet.{u}} (v : A ⟶ A') :
    IsPullback (H ◁ v) (snd H A) (snd H A') v := by
  refine IsPullback.of_right ?_ (whiskerLeft_snd _ _)
    (IsPullback.of_is_product' (tensorProductIsBinaryProduct H A') terminalIsTerminal)
  rw [whiskerLeft_fst, terminalIsTerminal.comp_from]
  exact IsPullback.of_is_product' (tensorProductIsBinaryProduct H A) terminalIsTerminal

/-- **A map that is a product over every simplex is sharp.** -/
theorem isSharp_of_isPullback_tensor (h : ∀ ⦃n : ℕ⦄ (b : Δ[n] ⟶ B),
    ∃ (H : SSet.{u}) (e : H ⊗ Δ[n] ⟶ X), IsPullback e (snd H Δ[n]) q b) : IsSharp q := by
  refine isSharp_of_vertex fun n b v F T t ρ k r sq sq' => ?_
  obtain ⟨H, e, he⟩ := h b
  have hv : IsWeakEquivalence v := isWeakEquivalence_vertex_of_fibration
    (q := 𝟙 (Δ[n] : SSet.{u})) (b := 𝟙 _) (v := v)
    (IsPullback.of_vert_isIso (fst := 𝟙 _) (snd := 𝟙 _) ⟨rfl⟩)
    (IsPullback.of_vert_isIso (snd := 𝟙 _) ⟨(Category.comp_id v).trans (Category.id_comp v).symm⟩)
  let i := sq.isoIsPullback _ _ he
  have hi : i.hom ≫ snd H Δ[n] = ρ := sq.isoIsPullback_hom_snd _ _ he
  have sq₂ : IsPullback (k ≫ i.hom) r (snd H Δ[n]) v :=
    sq'.of_iso (Iso.refl _) i (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp [hi]) (by simp)
  let j := sq₂.isoIsPullback _ _ (isPullback_whiskerLeft_snd H v)
  have hj : j.hom ≫ H ◁ v = k ≫ i.hom :=
    sq₂.isoIsPullback_hom_fst _ _ (isPullback_whiskerLeft_snd H v)
  exact .of_comp_right (isWeakEquivalence_of_isIso i.hom)
    (hj ▸ (isWeakEquivalence_of_isIso j.hom).comp (hv.tensor_left H))

end HigherCat
