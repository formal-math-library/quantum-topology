import Canon.Lemmas.Ocneanu.DeformationGauge
import Canon.Published.TensorCat.GaugeTransform

/-!
# Formal gauge transformations in two versions

The structure maps of a monoidal functor `F` between formal deformations of `C`, whose underlying
functor is the identity, can be written as maps `F X ⊗ F Y ⟶ F (X ⊗ Y)` or as their inverses
`F (X ⊗ Y) ⟶ F X ⊗ F Y`. The gauges `TensorCat.FormalGauge` are given by the former and the gauge
transformations `Published.TensorCat.FormalGauge` by the latter. Taking inverses is a bijection
between the two which respects their composition and their action on formal deformations.

## Main definitions

* `Published.Links.GaugeTransform.equiv`: the bijection.

## Main results

* `Published.Links.GaugeTransform.existsUnique_equiv`: the bijection is the only one that inverts
  the structure maps.
* `Published.Links.GaugeTransform.equiv_trans`: it respects composites.
* `Published.Links.GaugeTransform.gauge_eq`: it respects the gauge transforms of a deformation.
* `Published.Links.GaugeTransform.gaugeAssoc_eq`: it respects their associators.
-/

open CategoryTheory MonoidalCategory TensorCat

namespace Published.Links.GaugeTransform

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- The gauge transformation whose structure maps are inverse to the automorphisms of a gauge. -/
def equiv : FormalGauge C ≃ Published.TensorCat.FormalGauge C where
  toFun G :=
    { tensor X Y := (G.μ X Y).symm
      tensor_zero X Y := FormalExt.iso_inv_zero_of_hom_zero _ (G.μ_zero X Y)
      tensor_naturality f g := by
        rw [Iso.symm_hom, Iso.symm_hom, Iso.eq_inv_comp, ← Category.assoc, ← G.μ_naturality,
          Category.assoc, Iso.hom_inv_id, Category.comp_id]
      unit := G.ε.symm
      unit_zero := FormalExt.iso_inv_zero_of_hom_zero _ G.ε_zero }
  invFun g :=
    { μ X Y := g.symm.tensor X Y
      ε := g.symm.unit
      μ_zero := g.symm.tensor_zero
      ε_zero := g.symm.unit_zero
      μ_naturality := g.symm.tensor_naturality }
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Formal gauges.** There is exactly one bijection of the gauges `TensorCat.FormalGauge` with the
gauge transformations `Published.TensorCat.FormalGauge` that inverts the structure maps at the
tensor products and at the unit object, namely `Published.Links.GaugeTransform.equiv`. -/
theorem existsUnique_equiv : ∃! e : FormalGauge C ≃ Published.TensorCat.FormalGauge C,
    ∀ G, (∀ X Y, (e G).tensor X Y = (G.μ X Y).symm) ∧ (e G).unit = G.ε.symm := by
  refine ⟨equiv, fun G => ⟨fun X Y => rfl, rfl⟩, fun e he => Equiv.ext fun G => ?_⟩
  exact Published.TensorCat.FormalGauge.ext (funext₂ (he G).1) (he G).2

/-- **Composites of gauges.** The composite `TensorCat.FormalGauge.trans` of two gauges is the
composite `Published.TensorCat.FormalGauge.trans` of the corresponding gauge transformations. -/
theorem equiv_trans (G G' : FormalGauge C) : equiv (G.trans G') = (equiv G).trans (equiv G') :=
  rfl

variable [MonoidalPreadditive C] (D : FormalDeformation C) (G : FormalGauge C)

/-- **Associators of gauge transforms.** The associator `TensorCat.FormalDeformation.gaugeAssoc` of
the transform of a deformation `D` by a gauge is the associator of the transform
`Published.TensorCat.FormalGauge.transform` of `D` by the corresponding gauge transformation. -/
theorem gaugeAssoc_eq : D.gaugeAssoc G = ((equiv G).transform D).assoc := by
  funext X Y Z
  ext1
  exact Category.assoc _ _ _

/-- **Gauge transforms.** The transform `TensorCat.FormalDeformation.gauge` of a deformation by a
gauge is its transform `Published.TensorCat.FormalGauge.transform` by the corresponding gauge
transformation. -/
theorem gauge_eq : D.gauge G = (equiv G).transform D := by
  have hl : (D.gauge G).leftUnitor = ((equiv G).transform D).leftUnitor := by
    funext X
    ext1
    exact (Category.assoc _ _ _).symm
  have hr : (D.gauge G).rightUnitor = ((equiv G).transform D).rightUnitor := by
    funext X
    ext1
    exact (Category.assoc _ _ _).symm
  have ha : (D.gauge G).assoc = ((equiv G).transform D).assoc := gaugeAssoc_eq D G
  revert ha hl hr
  generalize D.gauge G = D₁
  generalize (equiv G).transform D = D₂
  cases D₁
  cases D₂
  rintro rfl rfl rfl
  rfl

end Published.Links.GaugeTransform
