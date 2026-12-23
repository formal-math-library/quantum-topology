import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good
import Canon.InfinityCat.RelativeTensorProduct
import Canon.Lemmas.InfinityCat.Monadicity.EquivalentDiagrams

/-!
# The bar diagram of a pair of modules and the two-sided bar construction

A pair of modules over a common algebra has a two-sided bar construction, a simplicial object of
the total space, which an active pushforward carries into the underlying quasicategory.  The bar
diagram of the pair is indexed by more maps into `[2]`: all cellular maps which preserve both end
points.  Restricted to the maps with values `(0, 1, …, 1, 2)` it is the pushed-forward two-sided
bar construction, and this restriction has the same colimits.  So the relative tensor products of
the two modules are the colimits of the bar diagram.

## Main results

* `Published2.Links.BarDiagram.exists_isActivePushforward`
* `Published2.Links.BarDiagram.isRelativeTensorProduct_iff`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory InfinityCat
open HigherCat.Bridge (diagramBase)
open Canon (NerveSection MultiSimplex EnMonoidalQuasicategory)

namespace Published2.Links.BarDiagram

/-- The two-sided bar construction of a pair of modules has an active pushforward to the
underlying quasicategory, and every such pushforward is, up to equivalence, the restriction of
the bar diagram to the maps `[a + 2] ⟶ [2]` with values `(0, 1, …, 1, 2)`. -/
theorem exists_isActivePushforward {F : (MultiSimplex 1)ᵒᵖ ⥤ SSet.{u}}
    [∀ c, Quasicategory (F.obj c)] (s : NerveSection cellularChains F) :
    (∃ (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 (diagramBase F) : SSet.{u}))
      (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ Canon.relativeNerve F), IsActivePushforward (diagramBase F) G ∧
        ι₀ ≫ G = NDelta.bar ≫ cellAlg s ∧ ι₁ ≫ G = d ≫ (deltaUnderlying 1 (diagramBase F)).ι) ∧
    ∀ (d : NDelta.{u} 1 ⟶ (deltaUnderlying 1 (diagramBase F) : SSet.{u}))
      (G : NDelta.{u} 1 ⊗ Δ[1] ⟶ Canon.relativeNerve F), IsActivePushforward (diagramBase F) G →
        ι₀ ≫ G = NDelta.bar ≫ cellAlg s → ι₁ ≫ G = d ≫ (deltaUnderlying 1 (diagramBase F)).ι →
          AreEquivalentMaps (barChains ≫ Canon.barDiagram s)
            (d ≫ (fibreValueIso F (MultiSimplex.one 1)).hom) :=
  ⟨isCoCartesianFibration_diagramBase.exists_isActivePushforward_bar (cellAlg s)
    (cellAlg_diagramBase s), fun d G hG h₀ h₁ => areEquivalentMaps_barDiagram s d G hG h₀ h₁⟩

/-- A vertex is a colimit of a diagram on the bar index exactly when it is one of the restriction
of the diagram along the two-sided bar construction. -/
theorem exists_isColimitCocone_barChains_iff {X : SSet.{u}} [Quasicategory X]
    (F : SSet.uliftFunctor.{u, 0}.obj (nerve (MultiSimplex.BarIndex MultiSimplex.longEdge)ᵒᵖ) ⟶ X)
    (z : X _⦋0⦌) :
    (∃ k, ι₀ ≫ k = barChains.{u} ≫ F ∧ IsColimitCocone k z) ↔
      ∃ k, ι₀ ≫ k = F ∧ IsColimitCocone k z := by
  refine ⟨fun ⟨k, hk, hc⟩ => ?_, fun ⟨k, hk, hc⟩ => ?_⟩
  · have hk₁ : ι₁ ≫ k = const z := hc.1
    let k' := simplicesIso.{u}.inv ▷ Δ[1] ≫ k
    have hk'₁ : ι₁ ≫ k' = const z := by rw [ι₁_comp_assoc, hk₁, comp_const]
    have hc' : IsColimitCylinder k' z :=
      (IsColimitCylinder.precomp_iff_rightAnodyne hk₁ _ (rightAnodyne.of_isIso _)).2
        (isColimitCocone_iff_isColimitCylinder.1 hc)
    obtain ⟨K', hK₀, -, hK⟩ := exists_cylinder_extension_final _
      isWeakEquivalence_nerve_barSimplices F (k' := k') (z := z)
      (by rw [ι₀_comp_assoc, hk, barChains, Category.assoc, Iso.inv_hom_id_assoc]) hk'₁
    refine ⟨K', hK₀, isColimitCocone_iff_isColimitCylinder.2 ?_⟩
    have h := hK (𝟙 X) (by rwa [Category.comp_id])
    rwa [Category.comp_id] at h
  · exact ⟨_, by rw [ι₀_comp_assoc, hk], isColimitCocone_iff_isColimitCylinder.2
      ((isColimitCylinder_barChains_iff hc.1).2 (isColimitCocone_iff_isColimitCylinder.1 hc))⟩

/-- In a monoidal quasicategory, a vertex is a relative tensor product of a pair of modules
exactly when it is the vertex of a colimit cocone under the bar diagram of the pair. -/
theorem isRelativeTensorProduct_iff (D : EnMonoidalQuasicategory.{u} 1)
    (s : NerveSection cellularChains D.diagram) (hs : s.PreservesCocartesian (MultiSimplex.inert 1))
    (x : (nerveUnderlying D) _⦋0⦌) :
    IsRelativeTensorProduct (diagramBase D.diagram) (cellAlg s) x ↔
      ∃ k, ι₀ ≫ k = Canon.barDiagram s ∧ IsColimitCocone k ((underlyingIso D).hom.app _ x) := by
  have hq : ∀ c, Quasicategory (D.diagram.obj c) := D.isQuasicategory
  let e := underlyingIso D
  refine (Iff.trans ?_ (exists_isColimitCocone_barChains_iff _ _))
  constructor
  · rintro ⟨-, -, d, G, h, hG, h₀, h₁, e₀, hh⟩
    have hh' : IsColimitCocone (h ≫ e.hom) (e.hom.app _ x) :=
      isColimitCocone_iff_isColimitCylinder.2 ((isColimitCylinder_comp_iso_iff e hh.1).2
        (isColimitCocone_iff_isColimitCylinder.1 hh))
    refine hh'.exists_of_areNaturallyEquivalent_of_apex ?_
    rw [← Category.assoc, e₀]
    exact areNaturallyEquivalent_of_areEquivalentMaps
      (areEquivalentMaps_barDiagram s d G hG h₀ h₁).symm
  · rintro ⟨k, hk, hc⟩
    obtain ⟨⟨d, G, hG, h₀, h₁⟩, hall⟩ := exists_isActivePushforward s
    obtain ⟨h, hh, hhc⟩ := hc.exists_of_areNaturallyEquivalent_of_apex
      (p' := d ≫ e.hom) (by
        rw [hk]
        exact areNaturallyEquivalent_of_areEquivalentMaps (hall d G hG h₀ h₁))
    refine ⟨isDeltaMonoidal_diagramBase D, (isDeltaAlg_cellAlg_iff s).2 hs, d, G, h ≫ e.inv, hG,
      h₀, h₁, ?_, ?_⟩
    · rw [← Category.assoc, hh, Category.assoc, e.hom_inv_id, Category.comp_id]
    · have := isColimitCocone_iff_isColimitCylinder.2 ((isColimitCylinder_comp_iso_iff e.symm
        hhc.1).2 (isColimitCocone_iff_isColimitCylinder.1 hhc))
      have hx : e.symm.hom.app _ (e.hom.app _ x) = x := by
        show (e.hom ≫ e.inv).app _ x = x
        rw [e.hom_inv_id]
        rfl
      rwa [hx] at this

end Published2.Links.BarDiagram
