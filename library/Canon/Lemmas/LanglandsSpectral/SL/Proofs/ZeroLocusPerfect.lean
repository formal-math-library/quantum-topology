import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.Lemmas.DerivedGeometry.ProperPushforward.DiagonalAffine
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AffineOverPerfect

/-!
# A zero locus over a perfect stack is perfect

A stack equivalent to a fibre product `X ×_V U` of Artin stacks is a perfect Artin stack when `X`
is one and `U ⟶ V` is affine: the projection to `X` is then affine.  Local systems are such a
fibre product over an open part of the stack of bundles.

See more: Ben-Zvi–Francis–Nadler, *Integral transforms and Drinfeld centers*, Proposition 3.21.

## Main results

* `LanglandsSpectral.isAffineMorphism_dgPointsMap`: affine on points gives affine on dg points.
* `LanglandsSpectral.isPerfectArtinStack_of_fibreProduct`: the theorem.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k]

/-- A left fibration that is affine on points is affine on dg points. -/
theorem isAffineMorphism_dgPointsMap {X Y : Prestack k} (f : X ⟶ Y)
    (hl : SSet.leftFibrations (Hom.points f)) (hf : IsAffineMorphism (Hom.points f)) :
    IsAffineMorphism (dgPointsMap f) := by
  have hY := isEquivalence_dgPoints_fst (isEquivalence_toAnimated k) Y
  have := hY.1
  have := hY.2.1
  exact hf.of_isPullback_equivalence hl hY (isPullback_dgPointsMap f)

/-- **A stack equivalent to a fibre product of Artin stacks over a perfect one along an affine map
is perfect.** -/
theorem isPerfectArtinStack_of_fibreProduct {L X U V : Prestack k}
    (s : X ⟶ V) (g : U ⟶ V) (hX : IsPerfectArtinStack X) (hU : IsArtinStack U)
    (hV : IsArtinStack V)
    (hg : IsAffineMorphism (Hom.points (pathReplacement.proj g)))
    (G : L ⟶ fibreProduct s g) (hG : InfinityCat.IsEquivalence (Hom.points G)) :
    IsPerfectArtinStack L := by
  have := animatedAlgebras.quasicategory k
  have : Quasicategory L.obj.left := quasicategory_of_leftFibrations L.property
  have : Quasicategory (fibreProduct s g).obj.left :=
    quasicategory_of_leftFibrations (fibreProduct s g).property
  have sq := isPullback_points_toPathReplacement s g
  have hsl := pathReplacement.leftFibrations_points g
  have hl : SSet.leftFibrations (Hom.points (fibreProduct.fst s g)) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.{u + 1}.rlp) sq hsl
  have haff : IsAffineMorphism (Hom.points (fibreProduct.fst s g)) :=
    hg.of_isPullback_over hsl V.property
      (show SSet.leftFibrations (Hom.points s ≫ V.proj) by
        rw [Hom.points_proj]
        exact X.property) sq
  have hfp : IsPerfectArtinStack (fibreProduct s g) :=
    ⟨isArtinStack_fibreProduct s g hX.1 hU hV, qcoh_perfect_of_isAffineMorphism
      (fibreProduct.fst s g) (leftFibrations_dgPointsMap _ hl)
        (isAffineMorphism_dgPointsMap _ hl haff) hX⟩
  obtain ⟨-, r, hr, h₁, h₂⟩ := hG.isEquivalenceOver
    (SSet.leftFibrations.isCoCartesianFibration L.property)
    (SSet.leftFibrations.isCoCartesianFibration (fibreProduct s g).property) (Over.w G.hom)
  exact isPerfectArtinStack_of_equivalence
    (ObjectProperty.homMk (Over.homMk r hr) : fibreProduct s g ⟶ L)
    ⟨inferInstance, inferInstance, Hom.points G, h₂.areNaturallyEquivalent.symm,
      h₁.areNaturallyEquivalent.symm⟩ hfp

end LanglandsSpectral

end
