/-
The model of a stabilised Heegaard diagram is a stabilisation, and its generators.
-/
import Canon.Lemmas.FloerAnalysis.Stab.ModelSplit
import Canon.Lemmas.FloerAnalysis.Stab.ModelStabilisation
import Canon.Lemmas.Links2.Proofs.HeegaardStabilisation.AtPoint
import Canon.Published2.HeegaardStabilisation.Generators

/-!
# The model of a stabilised Heegaard diagram

The proofs on Floer homology stabilise a Heegaard diagram by a model: they glue a torus with two
circles to the surface along an annulus of a coordinate disc.  The model is a stabilisation at the
centre of the disc in the official sense, and its generators correspond to the old ones in the
official way.

## Main results

* `Published2.Links.HeegaardStabilisation.exists_isSumMap_modelDiagram`: off the disc the map that
  forms the sum is the inclusion of the surface in the model.
* `Published2.Links.HeegaardStabilisation.isStabilisationAt_modelDiagram`: the model.
* `Published2.Links.HeegaardStabilisation.modelGenerator_eq`: its generators.
-/

open Set Metric Function HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open Published2.HeegaardStabilisation

namespace Published2.Links.HeegaardStabilisation

variable {D : PointedDiagram} {z : Set D.Surface} {c : BoundaryCoordinates D.Surface 1}
  (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source
    (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))

/-- When the coordinate disc contains no further point, a diffeomorphism exhibits the model as a
stabilisation at the centre of the disc, and is the inclusion in the model off the disc. -/
theorem exists_isSumMap_modelDiagram (hz : Disjoint (c.coord 0).source z) :
    ∃ f, IsSumMap D z (modelDiagram D c hc hdis) (oldMap c '' z) (c.point 0) f ∧
      EqOn f (oldMap c) (c.coord 0).sourceᶜ := by
  obtain ⟨f, hf, hold⟩ := Stab.exists_isStabilisationMap_modelDiagram D c hc hdis
  refine ⟨f, isSumMap_iff.2 ⟨hf, disjoint_left.1 hz (c.point_mem 0), ?_,
    EqOn.image_eq fun x hx => hold (disjoint_right.1 hz hx)⟩, hold⟩
  refine (EqOn.image_eq ?_).trans (range_comp (oldMap c) D.w).symm
  rintro _ ⟨m, rfl⟩
  exact hold ((notMem_coord_source D c hdis).2.2 m)

/-- **The model of the proofs is a stabilisation** of the diagram, at the centre of its coordinate
disc, in the official sense.  The disc contains no further point. -/
theorem isStabilisationAt_modelDiagram (hz : Disjoint (c.coord 0).source z) :
    IsStabilisationAt D z (modelDiagram D c hc hdis) (oldMap c '' z) (c.point 0) :=
  isStabilisationAt_iff.1 (Stab.isStabilisation_modelDiagram D c hc hdis hz)

variable {hc hdis} {z' : Set (modelDiagram D c hc hdis).Surface} {p : D.Surface}

/-- The new circle of a family of the model is the one that does not come from the surface. -/
private theorem range_eq_newMap {γ : Fin D.d → Circle → D.Surface} {δ : Circle → AngleTorus}
    (hγ : ∀ i t, γ i t ∉ (c.coord 0).source)
    (hd : Pairwise (Disjoint on range ∘ modelCircles D c γ δ)) {f : D.Surface → ModelSurface c}
    (h : EqOn f (oldMap c) (c.coord 0).sourceᶜ) {A : Set (ModelSurface c)}
    (hA : range (range ∘ modelCircles D c γ δ) = insert A (range fun i => range (f ∘ γ i))) :
    A = range (newMap c ∘ δ) := by
  have hl : modelCircles D c γ δ (Fin.last _) = newMap c ∘ δ := Fin.snoc_last ..
  obtain ha | ⟨i, hi⟩ := hA ▸ mem_range_self (f := range ∘ modelCircles D c γ δ) (Fin.last _)
  · rw [← ha, Function.comp_apply, hl]
  · have he : f ∘ γ i = modelCircles D c γ δ i.castSucc := by
      rw [modelCircles, Fin.snoc_castSucc]
      exact funext fun t => h (hγ i t)
    have h2 : Disjoint (range (modelCircles D c γ δ i.castSucc)) _ := hd (Fin.castSucc_lt_last i).ne
    rw [← he, show range (f ∘ γ i) = _ from hi] at h2
    exact absurd (disjoint_self.1 h2) (range_nonempty _).ne_empty

variable {f : OpenPartialHomeomorph D.Surface (modelDiagram D c hc hdis).Surface}

/-- The new circles of the model cross in the torus. -/
theorem crossing_modelDiagram (hf : IsSumMap D z (modelDiagram D c hc hdis) z' p f)
    (h : EqOn f (oldMap c) (c.coord 0).sourceᶜ) :
    crossing hf = newMap c (AngleTorus.mk 1 1) := by
  obtain ⟨a, b, -, ht, hl, hu⟩ := hf.exists_circles
  have ha := range_eq_newMap (notMem_coord_source D c hdis).1
    (modelDiagram D c hc hdis).lower_disjoint h hl
  refine (hf.exists_crossing.choose_spec.subset ⟨⟨?_, ?_⟩, fun hmem => ?_⟩).symm
  · exact mem_iUnion.2 ⟨a, ha ▸ ⟨1, rfl⟩⟩
  · exact mem_iUnion.2 ⟨b, range_eq_newMap (notMem_coord_source D c hdis).2.1
      (modelDiagram D c hc hdis).upper_disjoint h hu ▸ ⟨1, rfl⟩⟩
  · exact (ht ▸ hmem :) (.inl (ha ▸ ⟨1, rfl⟩))

/-- **The generators of the model of the proofs correspond to the old ones in the official way**,
for each diffeomorphism that exhibits the model as a stabilisation and is the inclusion in the model
off the disc. -/
theorem modelGenerator_eq (hf : IsSumMap D z (modelDiagram D c hc hdis) z' p f)
    (h : EqOn f (oldMap c) (c.coord 0).sourceᶜ) :
    modelGenerator hc hdis = generatorEquiv hf := by
  refine Equiv.ext fun x => Subtype.ext (SymmetricProductSpace.ext ?_)
  refine (points_gluePoint _).trans (congrArg₂ Multiset.cons (crossing_modelDiagram hf h).symm
    (Multiset.map_congr rfl fun u hu => ?_))
  obtain ⟨q, hq, hqx⟩ := x.2.1
  obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 (hqx ▸ hu)
  obtain ⟨t, ht⟩ := hq k
  exact (h (ht ▸ (notMem_coord_source D c hdis).1 k t)).symm

end Published2.Links.HeegaardStabilisation
