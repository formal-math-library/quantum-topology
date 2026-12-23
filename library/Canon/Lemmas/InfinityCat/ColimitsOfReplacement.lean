import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.RelativeTensor.Invariance
import Canon.Lemmas.InfinityCat.ReplacementAdjunction

/-!
# Colimits in a localisation with local replacements

Let `W ≤ W'` be classes of maps in one category, and `c : 𝟭 ⟶ C` a replacement with components in
`W'` such that `C` carries `W'` into `W` and `c` is in `W` at replaced objects.  Then the
localisation at `W'` is a reflective subcategory of that at `W`, so it has the colimits that this
one has (Lurie, *Higher topos theory*, 5.2.7.4).

## Main results

* `InfinityCat.hasColimitsOfShape_of_replacement`.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat

variable {A : Type u} [Category.{v} A]

open CobordismGeneral.Localisation in
/-- **A localisation with local replacements has the colimits of the finer one.** -/
theorem hasColimitsOfShape_of_replacement {W W' : MorphismProperty A} [W.ContainsIdentities]
    {LA LB : SSet.QCat.{max u v}} {i : nerveQCat A ⟶ LA} {j : nerveQCat A ⟶ LB}
    (hi : IsLocalizationAt (nerveEdges W) i.hom) (hj : IsLocalizationAt (nerveEdges W') j.hom)
    {C : A ⥤ A} (c : 𝟭 A ⟶ C) (hW : W ≤ W') (hC : ∀ ⦃x y : A⦄ (f : x ⟶ y), W' f → W (C.map f))
    (hc : ∀ a, W' (c.app a)) (hcC : ∀ a, W (c.app (C.obj a))) {K : SSet.{max u v}}
    (hK : HasColimitsOfShape K LA.obj) : HasColimitsOfShape K LB.obj := by
  obtain ⟨L, R, hL, hR, ⟨adj⟩⟩ := exists_adjunction_of_replacements (R := 𝟭 A) (M := 𝟭 A) hi hj
    Adjunction.id (𝟙 _) (𝟙 _) c (fun a => W.id_mem a) (fun a => W.id_mem a) hc
    (fun x y f hf => hW _ hf) (fun x y f hf => hC f hf) (fun a => hW _ (W.id_mem a))
    (fun a => hW _ (W.id_mem a)) hcC
  have : Quasicategory LB.obj := LB.property
  have : Quasicategory LA.obj := LA.property
  have hid : AreNaturallyEquivalent (R.hom ≫ L.hom) (𝟙 LB.obj) := by
    refine areNaturallyEquivalent_of_natEquiv (natEquiv_of_comp hj LB.property ?_)
    have e₁ := natEquiv_comp_right (areNaturallyEquivalent_iff_natEquiv.1 hR) L.hom
    have e₂ := natEquiv_comp_left (nerveMap (C ⋙ 𝟭 A))
      (areNaturallyEquivalent_iff_natEquiv.1 hL)
    have e₃ := natEquiv_nerveMap_comp_of_app (loc := j.hom) hj.1 c hc
    exact natEquiv_trans e₁ (natEquiv_trans e₂ (natEquiv_symm e₃))
  intro q
  obtain ⟨h, x, hh₀, hh⟩ := hK (q ≫ R.hom)
  have hhL : IsColimitCocone (h ≫ L.hom) (L.hom.app _ x) := adj.isColimitCocone_comp hh
  have hq : AreNaturallyEquivalent (ι₀ ≫ h ≫ L.hom) q := by
    rw [← Category.assoc, hh₀, Category.assoc]
    have := hid.comp_left q
    rwa [Category.comp_id] at this
  obtain ⟨h', x', h'₀, hh', -⟩ := hhL.exists_of_areNaturallyEquivalent hq
  exact ⟨h', x', h'₀, hh'⟩

end InfinityCat
