import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.PullbackOfEquivalence
import Canon.Lemmas.DerivedGeometry.ReducedPoints.FibreProductPoints
import Canon.Lemmas.DerivedGeometry.ReducedPoints.LaftPoints
import Canon.Lemmas.DerivedGeometry.SmoothPoints.Equivalence
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.EquivalenceTransfer

/-!
# Quasi-smooth stacks are invariant under equivalences

An equivalence of prestacks over animated algebras is a weak equivalence on the points of each
algebra, so it keeps convergence and preservation of filtered colimits of truncated algebras.  Its
inverse carries the affines smooth over the target to affines smooth over the source with the same
algebras, so it keeps quasi-smoothness.

## Main results

* `LanglandsSpectral.isLocallyAlmostOfFiniteType_of_isEquivalence`
* `LanglandsSpectral.isQuasiSmoothStack_of_isEquivalence`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open DerivedGeometry DerivedGeometry.Prestack InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] {X Y : Prestack k}

/-- An equivalence of prestacks has an inverse that is an equivalence. -/
theorem exists_inverse_of_isEquivalence (e : X ⟶ Y)
    (he : InfinityCat.IsEquivalence (Hom.points e)) :
    ∃ g : Y ⟶ X, InfinityCat.IsEquivalence (Hom.points g) := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory X.obj.left := quasicategory_of_leftFibrations X.property
  have : Quasicategory Y.obj.left := quasicategory_of_leftFibrations Y.property
  obtain ⟨-, g, hg, h₁, h₂⟩ := he.isEquivalenceOver
    (SSet.leftFibrations.isCoCartesianFibration X.property)
    (SSet.leftFibrations.isCoCartesianFibration Y.property) (Over.w e.hom)
  exact ⟨ObjectProperty.homMk (Over.homMk g hg), inferInstance, inferInstance, Hom.points e,
    (AreNaturallyEquivalentOver.areNaturallyEquivalent h₂).symm,
    (AreNaturallyEquivalentOver.areNaturallyEquivalent h₁).symm⟩

/-- **An equivalence carries prestacks locally almost of finite type to such prestacks.** -/
theorem isLocallyAlmostOfFiniteType_of_isEquivalence (e : X ⟶ Y)
    (he : InfinityCat.IsEquivalence (Hom.points e)) (hX : IsLocallyAlmostOfFiniteType X) :
    IsLocallyAlmostOfFiniteType Y := by
  obtain ⟨g, hg⟩ := exists_inverse_of_isEquivalence e he
  refine ⟨fun T hT => (isLocalAlong_iff_of_isEquivalence e he _).1 (hX.1 T hT), fun n => ?_⟩
  intro J _ _ h x hh
  let K : SSet.{u + 1} := nerve (AsSmall.{u + 1} J)
  let h' : K ⊗ Δ[1] ⟶ animatedAlgebras k := h ≫ (animatedAlgebras.truncated n).ι
  let h₀ := snd (Δ[0] : SSet.{u + 1}) K ▷ Δ[1] ≫ h'
  refine (Ulift.isWeakEquivalence_iff_higherCat _).2
    ((isWeakEquivalence_fst_iff_pointsAtStart Y h' rfl).1 ?_)
  exact Eventual.isWeakEquivalence_start_of_fibrewise (h₀ := h₀) Y.property X.property
    (Hom.points g) (Hom.points_proj g) (fun b => isWeakEquivalence_fibre_of_isEquivalence g hg b)
    (isWeakEquivalence_fst_of_pointsAtStart X h' rfl
      ((Ulift.isWeakEquivalence_iff_higherCat _).1 (hX.2 n J h x hh)))

/-- **An equivalence carries quasi-smooth stacks to quasi-smooth stacks**, for Artin stacks with
affine diagonal. -/
theorem isQuasiSmoothStack_of_isEquivalence (e : X ⟶ Y)
    (he : InfinityCat.IsEquivalence (Hom.points e)) (hA : IsArtinStack X)
    (hX : IsQuasiSmoothStack X) : IsQuasiSmoothStack Y := by
  obtain ⟨g, hg⟩ := exists_inverse_of_isEquivalence e he
  refine (isArtinStack_of_equivalence e he hA).isQuasiSmoothStack_iff.2
    ⟨isLocallyAlmostOfFiniteType_of_isEquivalence e he hX.2.1, fun y => ?_⟩
  have h : (smoothPoints.algebra X).app _ ((smoothPointsMap g hg).app _ y) =
      (smoothPoints.algebra Y).app _ y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (dgPointsMap_algebra g) _) y.1
  exact h ▸ hX.isQuasiSmoothAlgebra ((smoothPointsMap g hg).app _ y)

end LanglandsSpectral
