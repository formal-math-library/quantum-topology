import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing
import Canon.Lemmas.LanglandsStatement.Hecke.PuncturedAt
import Mathlib.Algebra.Field.Rat
import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# A disc around two points punctured at one of them

On the disc around points with some of them punctured, the graph of a punctured point is removed
and a value of a point that is the value of no punctured point is kept.  So the disc around two
separate points, punctured at one, is neither empty nor the whole disc.

## Main results

* `LanglandsTheory.puncturedAt_ne_top`: a puncture removes something.
* `LanglandsTheory.puncturedAt_ne_bot`: a separate point that is not punctured is kept.
* `LanglandsTheory.isProper_twoPoints`: the scheme of two rational points is proper.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite ClassicalLanglands
  LanglandsStatement

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  (D : PuncturedDiscData X)

/-- A value of a point of the tuple comes from the first neighbourhood of the graphs. -/
theorem exists_neighbourhood_eq_graph (q : {q // q ∈ D.points})
    (t : (testScheme D.algebra).left) :
    ∃ z, (graphsIdeal D.tuple ^ (0 + 1)).subschemeι z =
      (pullback.lift (D.tuple q).left (𝟙 _)
        ((Over.w (D.tuple q)).trans (Category.id_comp _).symm) :
        (testScheme D.algebra).left ⟶ pullback X.hom (testScheme D.algebra).hom) t := by
  refine Set.mem_range.1 ?_
  rw [Scheme.IdealSheafData.range_subschemeι, Scheme.IdealSheafData.support_pow_succ,
    support_graphsIdeal]
  exact Set.mem_iUnion.2 ⟨q, t, rfl⟩

/-- Puncturing a point with a value removes something from the disc. -/
theorem puncturedAt_ne_top (p : testScheme D.algebra ⟶ X) (hp : p ∈ D.punctured)
    [Nonempty (testScheme D.algebra).left] :
    puncturedAt D.tuple D.puncturedLabels ≠ ⊤ := fun h => by
  obtain ⟨t⟩ := ‹Nonempty (testScheme D.algebra).left›
  let q : {q // q ∈ D.points} := ⟨p, D.punctured_subset hp⟩
  obtain ⟨z, hz⟩ := exists_neighbourhood_eq_graph D q t
  exact h.ge (show neighbourhoodToDisc D.tuple 0 z ∈ ⊤ from trivial) <| Set.mem_iUnion₂.2
    ⟨q, hp, (mem_zeroLocus_pointDiscIdeal_iff D.tuple q _).2 ⟨z, rfl, t, hz.symm⟩⟩

/-- A value of a point that is the value of no punctured point stays in the disc. -/
theorem puncturedAt_ne_bot (q : testScheme D.algebra ⟶ X) (hq : q ∈ D.points)
    (t : (testScheme D.algebra).left) (ht : ∀ p ∈ D.punctured, p.left t ≠ q.left t) :
    puncturedAt D.tuple D.puncturedLabels ≠ ⊥ := fun h => by
  obtain ⟨z, hz⟩ := exists_neighbourhood_eq_graph D ⟨q, hq⟩ t
  have hmem : neighbourhoodToDisc D.tuple 0 z ∈ puncturedAt D.tuple D.puncturedLabels := by
    intro hz'
    obtain ⟨j, hj, hz'⟩ := Set.mem_iUnion₂.1 hz'
    obtain ⟨z', e, s, hs⟩ := (mem_zeroLocus_pointDiscIdeal_iff D.tuple j _).1 hz'
    have hinj : Function.Injective (neighbourhoodToDisc D.tuple 0) :=
      (PrimeSpectrum.comap_injective_of_surjective _ (surjective_discRestrict D.tuple 0)).comp
        ((graphsNeighbourhood D.tuple).obj 0).isoSpec.hom.homeomorph.injective
    rw [hinj e, hz] at hs
    have hst : s = t := by
      have := congrArg (pullback.snd X.hom (testScheme D.algebra).hom) hs
      rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_snd,
        pullback.lift_snd] at this
    have := congrArg (pullback.fst X.hom (testScheme D.algebra).hom) hs
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, pullback.lift_fst,
      pullback.lift_fst, hst] at this
    exact ht j.1 hj this
  rw [h] at hmem
  exact hmem

/-- The scheme of two rational points is proper. -/
theorem isProper_twoPoints :
    IsProper (testScheme (CommAlgCat.of ℚ (ℚ × ℚ))).hom := by
  have : IsFinite (testScheme (CommAlgCat.of ℚ (ℚ × ℚ))).hom := by
    change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ))))
    exact (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)
  infer_instance

end LanglandsTheory

end
