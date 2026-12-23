import Canon.Lemmas.Links2.Proofs.FiniteGauge.TheoryFunctor
import Canon.Published2.FiniteGauge.Theory

/-!
# Dijkgraaf–Witten theory as a topological quantum field theory

The monoidal structure `FiniteGauge.dwCore` and the theory `FiniteGauge.dwTQFT` of the proofs, for a
cocycle given as a function of three group elements, are the official ones in dimension two.

## Main statements

* `Published2.Links.FiniteGauge.isMonoidal_theoryFunctorIso`: the identification of the functors
  respects the monoidal structures.
* `Published2.Links.FiniteGauge.theoryIso`: the isomorphism of the theories.
-/

open CategoryTheory BordismB groupCohomology

noncomputable section

namespace Published2.Links.FiniteGauge

variable {G : Type} [Group G] [Finite G] {α : G → G → G → Circle} (hα : IsMulCocycle₃B α)

/-- **The monoidal structure of the proofs is the official one**: the identification of the two
functors is a monoidal natural transformation. -/
theorem isMonoidal_theoryFunctorIso :
    letI := (Published2.FiniteGauge.theoryMonoidal (fun g : Fin 3 → G => α (g 0) (g 1) (g 2))
      hα.isMulCocycleOf).toMonoidal
    letI := (_root_.FiniteGauge.dwCore α hα).toMonoidal
    NatTrans.IsMonoidal (theoryFunctorIso hα).hom := by
  let := (Published2.FiniteGauge.theoryMonoidal (fun g : Fin 3 → G => α (g 0) (g 1) (g 2))
    hα.isMulCocycleOf).toMonoidal
  let := (_root_.FiniteGauge.dwCore α hα).toMonoidal
  exact
    { unit := ModuleCat.hom_ext (LinearMap.ext fun z => (dwUnitIso_hom_apply hα z).symm)
      tensor := fun _ _ => ModuleCat.hom_ext (LinearMap.ext fun t =>
        (dwTensorIso_hom_apply hα t).symm) }

/-- **The theory of the proofs is the official one**: the two topological quantum field theories are
isomorphic, by the identifications of the state spaces. -/
def theoryIso :
    Published2.FiniteGauge.theory (fun g : Fin 3 → G => α (g 0) (g 1) (g 2)) hα.isMulCocycleOf ≅
      _root_.FiniteGauge.dwTQFT α hα :=
  InducedCategory.isoMk (@LaxMonoidalFunctor.isoMk _ _ _ _ _ _ _ _ (theoryFunctorIso hα)
    (isMonoidal_theoryFunctorIso hα))

end Published2.Links.FiniteGauge
