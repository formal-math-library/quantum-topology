/-
The stabilisation of framed bordisms, in the proofs and officially.
-/
import Canon.CobordismLow.Powers.Proofs.Continuous
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Stabilise.FramingSquare

/-!
# The stabilisation of framed bordisms

The stabilisation of the proofs takes a continuous family of framed `n`-dimensional bordisms to its
product with the unit interval.  The official one, a map `ι` with
`HigherBord.PBordFrGamma.IsStabilisation ι`, does the same for families that vary smoothly over the
extended simplices.  The natural map `CobordismLow.toContinuousBord` restricts the latter families
to the former; it is a bijection of the framed bordisms without parameters and a weak equivalence
(`Published2.Links.HigherBordism.framedComparison_agrees`).

## Main results

* `Published2.Links.HigherBordism.stabilisation_agrees`: the stabilisations correspond.
-/

open CategoryTheory HigherCat HigherBord CobordismLow CobordismGeneral.Slices

namespace Published2.Links.HigherBordism

/-- The official stabilisation is the product with the open unit interval. -/
theorem eq_stabilisationMap {n : ℕ}
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (h : PBordFrGamma.IsStabilisation ι) :
    ι = PBordFrGamma.stabilisationMap n := by
  ext m L l p
  obtain ⟨h1, h2, h3⟩ := h m L.unop l.unop.len p
  obtain ⟨k1, k2, k3⟩ := PBordFrGamma.isStabilisation_stabilisationMap n m L.unop l.unop.len p
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => (h3 β).trans (k3 β).symm))
  refine Fin.lastCases ?_ (fun i => (h1 i).trans (k1 i).symm) i
  exact IntSimplex.ext (funext fun j => funext fun s => (h2 j s).1.trans (k2 j s).1.symm)
    (funext fun j => funext fun s => (h2 j s).2.trans (k2 j s).2.symm)

/-- **The stabilisations correspond**: for every `n`, the natural map from the official framed
bordisms to those of the proofs carries the official stabilisation to the one of the proofs. -/
theorem stabilisation_agrees {n : ℕ}
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (h : PBordFrGamma.IsStabilisation ι) :
    Functor.uncurry.map ι ≫ toContinuousBord (n + 1) =
      Functor.whiskerLeft (forgetLast n) (toContinuousBord n) ≫
        FusionFieldTheory.Rotation.stabilisation n := by
  obtain rfl := eq_stabilisationMap h
  refine NatTrans.ext (funext fun d => SSet.hom_ext fun L =>
    ConcreteCategory.hom_ext _ _ fun p => ?_)
  exact FusionFieldTheory.Stabilise.toOfDim_prodInterval (k := fun i => (d.2.unop i).len)
    (a := L.unop) p

end Published2.Links.HigherBordism
