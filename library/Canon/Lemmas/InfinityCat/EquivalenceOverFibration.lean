import Canon.Lemmas.FoundationalLemmas.CoCartesianUpToEquivalence.Transfer
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus

/-!
# CoCartesian fibrations along equivalences over the base

An inner fibration over a quasicategory that is equivalent over it to a coCartesian fibration is a
coCartesian fibration: a coCartesian lift is moved along the equivalence, and its source is
corrected in the fibre.

So equivalences over the base out of a coCartesian fibration compose and have inverses.

## Main results

* `InfinityCat.IsEquivalenceOver.isCoCartesianFibration`
* `InfinityCat.IsEquivalenceOver.comp`
* `InfinityCat.IsEquivalenceOver.exists_inverse`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

variable {X Y S : SSet.{u}} [Quasicategory S] {p : X ⟶ S} {q : Y ⟶ S} {e : X ⟶ Y}

/-- **The target of an equivalence over the base** out of a coCartesian fibration is one. -/
theorem IsEquivalenceOver.isCoCartesianFibration (h : IsEquivalenceOver p q e)
    (hp : IsCoCartesianFibration p) : IsCoCartesianFibration q := by
  have := hp.1
  have hq : InnerFibration q := h.2.choose_spec.2.2.innerFibration
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have he : IsEquivalence e := h.isEquivalence
  obtain ⟨rfl, g, hg, -, hge⟩ := h
  obtain ⟨H, h₀, h₁, hHq, hH⟩ :=
    (LanglandsSpectral.areNaturallyEquivalentOver_symm hge).exists_invertibleTransformation
  refine ⟨hq, fun y f hf => ?_⟩
  -- the lift of the edge at the image of `y`, moved back
  obtain ⟨b, hb, hbf, hbc⟩ := hp.2 (g.app _ y) f (by
    rw [hf, ← NatTrans.comp_app_apply g, hg])
  let c := SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H)
  have hc₁ : Y.δ 1 c = y := by
    rw [δ_one_component, h₀]
    rfl
  have hc₀ : Y.δ 0 c = e.app _ (g.app _ y) := by
    rw [δ_zero_component, h₁]
    rfl
  obtain ⟨σ, hσ₂, hσ₀, hσ⟩ := exists_triangle_over q c (e.app _ b)
    (by rw [hc₀, ← δ_naturality_apply, hb]) (S.σ 0 f)
    (by
      rw [app_component_eq hHq y]
      exact (δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide) f).trans
        (congrArg (S.σ 0) hf))
    ((δ_comp_σ_self_apply (i := (0 : Fin 2)) f).trans hbf.symm)
  refine ⟨Y.δ 1 σ, ?_, ?_, IsCoCartesianEdge.long_of_triangle hq σ ?_ ?_⟩
  · exact (δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).trans ((congrArg (Y.δ 1) hσ₂).trans hc₁)
  · rw [δ_naturality_apply, hσ]
    exact δ_comp_σ_succ_apply (i := (0 : Fin 2)) f
  · rw [hσ₂]
    exact isCoCartesianEdge_of_isInvertibleEdge hq (Edge.mk' c)
      ((isInvertibleEdge_iff_edge _).1 (hH y))
  · rw [hσ₀]
    exact (FoundationalLemmas.isCoCartesianEdge_app_iff he b).2 hbc

/-- Equivalences over the base out of a coCartesian fibration compose. -/
theorem IsEquivalenceOver.comp {Z : SSet.{u}} {r : Z ⟶ S} {e' : Y ⟶ Z}
    (h : IsEquivalenceOver p q e) (h' : IsEquivalenceOver q r e') (hp : IsCoCartesianFibration p) :
    IsEquivalenceOver p r (e ≫ e') := by
  have hq := h.isCoCartesianFibration hp
  have hr := h'.isCoCartesianFibration hq
  have := hp.1
  have := hq.1
  have := hr.1
  have : Quasicategory X := quasicategory_of_innerFibration p
  have : Quasicategory Y := quasicategory_of_innerFibration q
  have : Quasicategory Z := quasicategory_of_innerFibration r
  exact (h.isEquivalence.comp h'.isEquivalence).isEquivalenceOver hp hr
    (by rw [Category.assoc, h'.1, h.1])

/-- An equivalence over the base out of a coCartesian fibration has an inverse that is one. -/
theorem IsEquivalenceOver.exists_inverse (h : IsEquivalenceOver p q e)
    (hp : IsCoCartesianFibration p) :
    ∃ g : Y ⟶ X, IsEquivalenceOver q p g ∧ AreNaturallyEquivalentOver p (𝟙 X) (e ≫ g) ∧
      AreNaturallyEquivalentOver q (𝟙 Y) (g ≫ e) := by
  have hq := h.isCoCartesianFibration hp
  obtain ⟨he, g, hg, h₁, h₂⟩ := h
  have h₂' := CatTransfer.areNaturallyEquivalentOver_symm hq h₂
  exact ⟨g, ⟨hg, e, he, h₂', CatTransfer.areNaturallyEquivalentOver_symm hp h₁⟩, h₁, h₂'⟩

end InfinityCat
