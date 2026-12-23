import Canon.Lemmas.InfinityCat.BarExistence.Proofs.FibrationUniversal

/-!
# Restriction along a functor that corresponds to another one

If a functor corresponds to another one along equivalences of the sources and of the targets, then
restriction along it is an equivalence between classes of functors as soon as restriction along the
other one is.

## Main results

* `InfinityCat.isEquivalenceBetween_pre_of_square`
-/

universe w u

open CategoryTheory MonoidalCategory Simplicial Opposite SSet
open MonoidalClosed (pre)

noncomputable section

namespace InfinityCat

open BarExistence BarRealization

/-- Restriction along a functor `Q` is an equivalence between the functors that preserve small
colimits and a class of functors, if `Q` corresponds along equivalences to a functor `i` with this
property. -/
theorem isEquivalenceBetween_pre_of_square {W Z F T E : SSet.{u}} [Quasicategory E] {t : W ⟶ Z}
    (ht : IsEquivalence t) {i : W ⟶ F} {e : F ⟶ T} (he : IsEquivalence e) {Q : Z ⟶ T}
    (h : AreNaturallyEquivalent (t ≫ Q) (i ≫ e)) {c : (Z ⟶ E) → Prop} {c' : (W ⟶ E) → Prop}
    (hc : ∀ G, c G ↔ c' (t ≫ G))
    (hc' : ∀ {F G : W ⟶ E}, AreNaturallyEquivalent F G → c' F → c' G)
    (hi : IsEquivalenceBetween ((pre i).app E) (cocontinuousMaps.{w} F E)
      {G | c' (homOfVertex G)}) :
    IsEquivalenceBetween ((pre Q).app E) (cocontinuousMaps.{w} T E) {G | c (homOfVertex G)} := by
  have hcZ {F G : Z ⟶ E} (hFG : AreNaturallyEquivalent F G) (hF : c F) : c G :=
    (hc G).2 (hc' (hFG.comp_left t) ((hc F).1 hF))
  obtain ⟨_, _, s, h₁, h₂⟩ := id ht
  have hs : IsEquivalence s := ⟨inferInstance, inferInstance, t, h₂.symm, h₁.symm⟩
  have hsc (G : W ⟶ E) : c' G ↔ c (s ≫ G) := by
    have hG := h₁.comp_right G
    rw [Category.id_comp, Category.assoc] at hG
    exact ⟨fun hG' => (hc _).2 (hc' hG hG'), fun hG' => hc' hG.symm ((hc _).1 hG')⟩
  have := he.2.1
  have hQ : AreNaturallyEquivalent (s ≫ i ≫ e) Q := by
    have hQ' := h₂.comp_right Q
    rw [Category.id_comp, Category.assoc] at hQ'
    exact (h.comp_left s).symm.trans hQ'
  refine FurtherTheorems.SmallTensor.isEquivalenceBetween_of_areNaturallyEquivalent
    (hQ.pre (E := E)) (fun a b hab ha => ?_) (isEquivalenceBetween_pre_comp
      (isEquivalenceBetween_pre_comp (isEquivalenceBetween_pre he
        (fun G => (preservesSmallColimits_isEquivalence_comp_iff he G).symm) fun hFG hF => ?_) hi)
        (isEquivalenceBetween_pre hs hsc hcZ))
  · refine hcZ (areNaturallyEquivalent_iff_vertexIso.2 ?_) ha
    have e (v : ((ihom Z).obj E) _⦋0⦌) : homVertexEquiv Z E (homOfVertex v) = v :=
      SSet.diagramVertex_homOfVertex_eq v
    rwa [e, e]
  · exact (FoundationalLemmas.PrL.preservesSmallColimits_iff_of_areNaturallyEquivalent hFG).1 hF

end InfinityCat
