import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.StackInvariance
import Canon.Lemmas.FurtherNotions.LocallyFiniteScheme.Proofs.Cover

/-!
# Finitary points of affine opens

An affine open is the spectrum of the algebra of its initial point. So its points are finitary when
that spectrum is locally almost of finite type.

## Main results

* `FurtherNotions.LocallyFiniteScheme.exists_spec_isEquivalence`
* `FurtherNotions.LocallyFiniteScheme.isFinitaryAt_of_isAffineSubprestack`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open LanglandsSpectral (fullPart leftFibrations_fullPart)
open SSet SSet.Eventual

noncomputable section

namespace FurtherNotions.LocallyFiniteScheme

open DerivedGeometry DerivedGeometry.animatedAlgebras DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- A prestack with a strongly initial point is equivalent to the spectrum of its algebra. -/
theorem exists_spec_isEquivalence {Z : Prestack k} {w : Z.points _⦋0⦌}
    (hw : InfinityCat.IsStronglyInitial w) :
    ∃ e : Spec (Z.proj.app _ w) ⟶ Z, InfinityCat.IsEquivalence (Hom.points e) := by
  have := animatedAlgebras.quasicategory k
  have hi : InfinityCat.IsStronglyInitial (Spec.identityPoint (Z.proj.app _ w)) :=
    InfinityCat.HomInitial.isStronglyInitial_identity _
  obtain ⟨f, hf, hfw⟩ := Z.property.exists_map_of_isStronglyInitial (Spec (Z.proj.app _ w)).proj
    hi w (Spec.proj_identityPoint _).symm
  refine ⟨ObjectProperty.homMk (Over.homMk f hf), ?_⟩
  exact (Spec (Z.proj.app _ w)).property.isEquivalence_of_isStronglyInitial Z.property f hf hi
    (by rwa [hfw])

variable {Y : Prestack k} {n : ℕ} {P : Set (Y.points _⦋0⦌)}

/-- **The points of an affine open over an algebra with a preserving spectrum are finitary.** -/
theorem isFinitaryAt_of_isAffineSubprestack
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
    {w : (InfinityCat.fullSubcomplex Y.points P : SSet.{u + 1}) _⦋0⦌}
    (hw : InfinityCat.IsStronglyInitial w)
    (hA : IsLocallyAlmostOfFiniteType (Spec (Y.proj.app _ w.1))) {y : Y.points _⦋0⦌} (hy : y ∈ P) :
    IsFinitaryAt n Y.proj y := by
  let Z : Prestack k :=
    ⟨fullPart Y.obj P, leftFibrations_fullPart Y.property fun _ _ d => hP.mem_of_edge d⟩
  obtain ⟨e, he⟩ := exists_spec_isEquivalence (Z := Z) hw
  have hZ := LanglandsSpectral.isLocallyAlmostOfFiniteType_of_isEquivalence e he hA
  exact isFinitaryAt_of_part hP ⟨y, (InfinityCat.vertex_mem_fullSubcomplex_iff _).2 hy⟩
    (preservesFilteredColimitsOfTruncated_iff.1 (hZ.2 n) _)

end FurtherNotions.LocallyFiniteScheme
