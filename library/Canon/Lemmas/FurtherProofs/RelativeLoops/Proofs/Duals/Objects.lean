import Canon.BraidedDualizability.TensExistence.Proofs.Homotopy.Duals
import Canon.CobordismLurie.AnyUniverse.Proofs.Reflect.Gamma
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.ExactPairing
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Planes
import Canon.Lemmas.FurtherProofs.RelativeLoops.Proofs.Duals.Repointed

/-!
# Objects of the relative loops have duals

Let `φ` be a map from a homotopy discrete diagram of integers to the objects of a symmetric monoidal
complete fold Segal space `D` with adjoints for its 1-morphisms. An object of the relative loops is
a 1-morphism of `D` between two of these objects. They are invertible for the tensor product, so
its left adjoint gives a dual.

## Main results

* `FurtherProofs.RelativeLoops.isSymmetricMonoidal_repointedRow`
* `FurtherProofs.RelativeLoops.admitsAdjoints_one_deloopingSpace_relativeLoops`
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace FurtherProofs.RelativeLoops

open HigherCat NUpleSimplicialSpace WittPowers BraidedDualizability.FramedPart HigherCat.Bridge

variable {n : ℕ} {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 2)}
  (hD : IsSymmetricMonoidalComplete D) (hA : AdmitsAdjoints 1 (D.obj (1 : ℕ)))
  {Q : SegalGamma ⥤ SSet.{0}} (kQ : ∀ m, SSet.KanComplex (Q.obj m))
  (μ : Q ⟶ integerTuples ⋙ discrete) (hμ : ∀ m, IsWeakEquivalence (μ.app m))
  (φ : Q ⟶ coreGamma D)

include hD kQ μ hμ in
/-- The repointed 1-morphisms form a symmetric monoidal fold Segal space. -/
theorem isSymmetricMonoidal_repointedRow : IsSymmetricMonoidal (repointedRow φ) :=
  CobordismLurie.AnyUniverse.isSymmetricMonoidal_of_iso (asIso (rowMap φ)).symm
    (isSymmetricMonoidalComplete_arrowsGamma hD (kanComplex_pairs kQ)
      (isWeakEquivalence_segal_tensor kQ
        (isWeakEquivalence_segal_of_mark kQ μ hμ bijective_integerTuples)) _ _).1

/-- A symmetric monoidal fold Segal space whose objects have duals in the category of its objects
and components of 1-morphisms has duals of objects. -/
theorem admitsAdjoints_one_of_exactPairing {m : ℕ}
    {T : SegalGamma ⥤ NUpleSimplicialSpace.{u} (m + 1)} (hT : IsSymmetricMonoidal T)
    {P : SegalGamma ⥤ Cat.{u, u}} (hP : SegalDiagram P)
    (e : P = BraidedDualizability.hoPointsDiagram hT)
    (h : letI := hP.monoidalCategory
      ∀ x : gammaLevel P 1, ∃ y, Nonempty (ExactPairing y x)) :
    AdmitsAdjoints 1 (deloopingSpace T) := by
  subst e
  refine BraidedDualizability.admitsAdjoints_one_deloopingSpace hT fun x => ?_
  let := hP.monoidalCategory
  let := hP.symmetricCategory
  obtain ⟨y, ⟨hy⟩⟩ := h x
  exact ⟨y, ⟨BraidedCategory.exactPairing_swap _ _⟩⟩

include hD hA kQ hμ in
/-- **The objects of the relative loops have duals.** -/
theorem admitsAdjoints_one_deloopingSpace_relativeLoops :
    AdmitsAdjoints 1 (deloopingSpace (relativeLoops φ)) := by
  have hT := isSymmetricMonoidal_repointedRow hD kQ μ hμ φ
  refine CobordismLurie.AnyUniverse.admitsAdjoints_of_iso
    ((deloopingSpaceFunctor _).mapIso (asIso (rowMap φ)))
    (admitsAdjoints_one_of_exactPairing hT
      (segalDiagram_simplexDiagram_repointedPlanes (splitObjects φ) μ hD.1 kQ hμ 1) rfl ?_)
  intro x
  have := kQ (1 : ℕ)
  obtain ⟨l, hl⟩ := exists_isAdjointPair_repointedPlanes (splitObjects φ) (hD.2 (1 : ℕ)) hA x.point
  exact exists_exactPairing
    (isPinned_repointedPlanes (splitObjects φ) μ hD.1 kQ hμ)
    (segalDiagram_simplexDiagram_repointedPlanes (splitObjects φ) μ hD.1 kQ hμ)
    (hasInverse_repointedPlanes (splitObjects φ) μ hD.1 kQ hμ) hl

end FurtherProofs.RelativeLoops
