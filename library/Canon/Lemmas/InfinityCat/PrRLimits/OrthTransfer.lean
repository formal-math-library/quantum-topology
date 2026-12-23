import Canon.Lemmas.InfinityCat.LocalObjects.Cone
import Canon.Lemmas.InfinityCat.RelativeCylinderLift

/-!
# Orthogonality to fat slices along a projection

For a map `p : C ⟶ D`, cocones under a diagram in `C` with vertex `z` are lifts of cocones in `D`
with vertex `p z` when the diagram has values initial over `p`, or `z` is final over `p`.  So a
map of diagrams that is orthogonal to the fat slice over `p z` is then orthogonal to the fat
slice over `z`.  In particular an edge over a degenerate edge is orthogonal to the slice over a
vertex that is final over `p`: this is how terminal arrows give local objects.

## Main results

* `InfinityCat.IsOrth.altSliceOver_of_isInitialOver`.
* `InfinityCat.IsOrth.altSliceOver_of_isFinalOver`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {C D W : SSet.{u}} {p : C ⟶ D} {z : C _⦋0⦌} {w : W ⟶ C} {S : W.Subcomplex}

/-- Orthogonality passes from the fat slice over `p z` to that over `z` as soon as cylinders
from families of values of the diagram to `z` lift along `p` relative to simplicial subsets. -/
theorem IsOrth.altSliceOver_of_lift
    (hlift : ∀ ⦃N : SSet.{u}⦄ (U : (N ⊗ W).Subcomplex) (G : (U : SSet.{u}) ⊗ Δ[1] ⟶ C)
      (v : (N ⊗ W) ⊗ Δ[1] ⟶ D), ι₀ ≫ G = U.ι ≫ snd N W ≫ w → ι₁ ≫ G = U.ι ≫ SSet.const z →
      G ≫ p = U.ι ▷ Δ[1] ≫ v → (snd N W ≫ w) ≫ p = ι₀ ≫ v → SSet.const z ≫ p = ι₁ ≫ v →
      ∃ F : (N ⊗ W) ⊗ Δ[1] ⟶ C, U.ι ▷ Δ[1] ≫ F = G ∧ ι₀ ≫ F = snd N W ≫ w ∧
        ι₁ ≫ F = SSet.const z)
    (h : IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm (p.app _ z) : Δ[0] ⟶ D)) (w ≫ p) S.ι) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) w S.ι := by
  intro N M g₁ g₂ h₁ h₂ hc
  -- the two families in the base
  obtain ⟨g₁', hg₁', hg₁''⟩ := exists_lift_of_cocone (z := p.app _ z) (snd _ _ ≫ S.ι ≫ w ≫ p)
    ((g₁ ▷ Δ[1] ≫ altSliceOver.cocone z) ≫ p)
    (by rw [Category.assoc, ι₀_comp_assoc, reassoc_of% altSliceOver.ι₀_cocone, reassoc_of% h₁])
    (by rw [Category.assoc, ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_cocone, const_comp,
      comp_const])
  obtain ⟨g₂', hg₂', hg₂''⟩ := exists_lift_of_cocone (z := p.app _ z) (snd _ _ ≫ w ≫ p)
    ((g₂ ▷ Δ[1] ≫ altSliceOver.cocone z) ≫ p)
    (by rw [Category.assoc, ι₀_comp_assoc, reassoc_of% altSliceOver.ι₀_cocone, reassoc_of% h₂])
    (by rw [Category.assoc, ι₁_comp_assoc, reassoc_of% altSliceOver.ι₁_cocone, const_comp,
      comp_const])
  obtain ⟨g', hg'₁, hg'₂, hg'⟩ := h M g₁' g₂' hg₁'' hg₂'' (altSliceOver.hom_ext_cocone (by
    rw [comp_whiskerRight_assoc, comp_whiskerRight_assoc, hg₁', hg₂']
    simp only [← Category.assoc, ← comp_whiskerRight, hc]))
  -- the family in `C` on the union, and its lift
  obtain ⟨g, hgι₁, hgι₂⟩ := exists_desc_unionProd_of_eq M S g₁ g₂ hc
  have hgw : g ≫ altSliceOver.forget _ = (M.unionProd S).ι ≫ snd N W ≫ w :=
    (Subcomplex.unionProd.isPushout M S).hom_ext
      (by rw [reassoc_of% hgι₁, h₁, Subcomplex.unionProd.ι₁_ι_assoc, whiskerLeft_snd_assoc])
      (by rw [reassoc_of% hgι₂, h₂, Subcomplex.unionProd.ι₂_ι_assoc, whiskerRight_snd_assoc])
  have hGp : (g ▷ Δ[1] ≫ altSliceOver.cocone z) ≫ p =
      (M.unionProd S).ι ▷ Δ[1] ≫ g' ▷ Δ[1] ≫ altSliceOver.cocone (p.app _ z) :=
    ((Subcomplex.unionProd.isPushout M S).map (tensorRight (Δ[1] : SSet.{u}))).hom_ext
      (by
        change Subcomplex.unionProd.ι₁ M S ▷ Δ[1] ≫ _ = Subcomplex.unionProd.ι₁ M S ▷ Δ[1] ≫ _
        simp only [Category.assoc, ← comp_whiskerRight_assoc, hgι₁, Subcomplex.unionProd.ι₁_ι_assoc,
          hg'₁]
        rw [hg₁', Category.assoc])
      (by
        change Subcomplex.unionProd.ι₂ M S ▷ Δ[1] ≫ _ = Subcomplex.unionProd.ι₂ M S ▷ Δ[1] ≫ _
        simp only [Category.assoc, ← comp_whiskerRight_assoc, hgι₂, Subcomplex.unionProd.ι₂_ι_assoc,
          hg'₂]
        rw [hg₂', Category.assoc])
  obtain ⟨F, hF, hF₀, hF₁⟩ := hlift (M.unionProd S) (g ▷ Δ[1] ≫ altSliceOver.cocone z)
    (g' ▷ Δ[1] ≫ altSliceOver.cocone (p.app _ z))
    (by rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hgw])
    (by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, comp_const, comp_const]) hGp
    (by rw [ι₀_comp_assoc, altSliceOver.ι₀_cocone, hg', Category.assoc])
    (by rw [ι₁_comp_assoc, altSliceOver.ι₁_cocone, const_comp, comp_const])
  obtain ⟨f, hf, hfw⟩ := exists_lift_of_cocone (snd N W ≫ w) F hF₀ hF₁
  refine ⟨f, altSliceOver.hom_ext_cocone ?_, altSliceOver.hom_ext_cocone ?_, hfw⟩
  · rw [comp_whiskerRight_assoc, hf, ← hgι₁, comp_whiskerRight_assoc, ← hF,
      ← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₁_ι]
  · rw [comp_whiskerRight_assoc, hf, ← hgι₂, comp_whiskerRight_assoc, ← hF,
      ← comp_whiskerRight_assoc, Subcomplex.unionProd.ι₂_ι]

/-- For a diagram with values initial over `p`, orthogonality passes from the fat slice over
`p z` to that over `z`. -/
theorem IsOrth.altSliceOver_of_isInitialOver (hw : ∀ k, IsInitialOver p (w.app _ k))
    (h : IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm (p.app _ z) : Δ[0] ⟶ D)) (w ≫ p) S.ι) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) w S.ι :=
  IsOrth.altSliceOver_of_lift (fun _ U G v h₀ h₁ hG h₀' h₁' => by
    obtain ⟨F, hF, hF₀, hF₁, -⟩ := IsInitialOver.exists_cylinder_lift U G h₀ h₁ v hG h₀' h₁'
      fun _ _ _ => hw _
    exact ⟨F, hF, hF₀, hF₁⟩) h

/-- For a vertex `z` final over `p`, orthogonality passes from the fat slice over `p z` to that
over `z`. -/
theorem IsOrth.altSliceOver_of_isFinalOver (hz : IsFinalOver p z)
    (h : IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm (p.app _ z) : Δ[0] ⟶ D)) (w ≫ p) S.ι) :
    IsOrth (altSliceOver.forget (SSet.yonedaEquiv.symm z : Δ[0] ⟶ C)) w S.ι :=
  IsOrth.altSliceOver_of_lift (fun _ U G v h₀ h₁ hG h₀' h₁' => by
    obtain ⟨F, hF, hF₀, hF₁, -⟩ := IsFinalOver.exists_cylinder_lift U G h₀ h₁ v hG h₀' h₁'
      fun _ _ _ => by rwa [SSet.const_app_vertex]
    exact ⟨F, hF, hF₀, hF₁⟩) h

end InfinityCat
