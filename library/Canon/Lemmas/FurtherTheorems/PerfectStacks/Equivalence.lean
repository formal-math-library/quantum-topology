import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.SimplicialModules.PathReplacementPullback
import Canon.Lemmas.FurtherTheory.AnimatedColimits.Colimits
import Canon.Lemmas.FurtherTheory.DerivedGeometry.PerfectStackTransfer

/-!
# Affine diagonals up to equivalence, and the diagonals of affine derived schemes

Over every commutative ring a prestack equivalent to one with affine diagonal has affine diagonal,
and affine derived schemes have affine diagonal.

## Main results

* `hasAffineDiagonal_iff_of_isPointwiseEquivalence`: having an affine diagonal is invariant under
  equivalences.
* `hasAffineDiagonal_of_isStronglyInitial`: a prestack with an initial point has affine diagonal.
-/

namespace FurtherTheorems.PerfectStacks

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k]

/-- Animated algebras have pushouts. -/
theorem hasPushouts : InfinityCat.HasColimitsOfShape
    (Limits.pushout InfinityCat.intervalZero.{u + 1} InfinityCat.intervalZero.{u + 1})
    (animatedAlgebras k) :=
  FurtherTheory.AnimatedColimits.hasColimitsOfShape k
    (small_obj_pushout _ _ (small_obj_stdSimplex 1) (small_obj_stdSimplex 1))

/-- Affine derived schemes, the prestacks with an initial point, have affine diagonal. -/
theorem hasAffineDiagonal_of_isStronglyInitial {U : Prestack k} {x : U.points _⦋0⦌}
    (hx : IsStronglyInitial x) : HasAffineDiagonal U.proj := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations U.property
  have hid : leftFibrations (𝟙 (animatedAlgebras k : SSet.{u + 1})) :=
    MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _
  refine (hasAffineDiagonal_iff U.property).2 (isAffineMorphism_diagonal_of_affine hasPushouts hid
    U.property (isAffineMorphism_of_isStronglyInitial hasPushouts _ hid ?_ ⟨x, hx⟩
      ⟨_, animatedAlgebras.isStronglyInitial_ofAlgebra⟩))
  rw [Category.comp_id]
  exact U.property

/-- Having an affine diagonal is invariant under equivalences. -/
theorem hasAffineDiagonal_iff_of_isPointwiseEquivalence {W Z : Prestack k} {a : W ⟶ Z}
    (ha : IsPointwiseEquivalence a) : HasAffineDiagonal W.proj ↔ HasAffineDiagonal Z.proj := by
  have := animatedAlgebras.quasicategory k
  have he := FurtherTheory.isEquivalence_of_pointwise ha
  obtain ⟨b, hb⟩ := FurtherTheory.exists_inverse a he
  exact ⟨FurtherTheory.hasAffineDiagonal_of_equivalence Z.property W.property (Hom.points_proj b) hb,
    FurtherTheory.hasAffineDiagonal_of_equivalence W.property Z.property (Hom.points_proj a) he⟩

/-- A map of prestacks that is an equivalence on points is one over each algebra. -/
theorem isPointwiseEquivalence_of_isEquivalence {W Z : Prestack k} (e : W ⟶ Z)
    (he : InfinityCat.IsEquivalence (Hom.points e)) : IsPointwiseEquivalence e := by
  have := animatedAlgebras.quasicategory k
  have h : IsPointwiseEquivalence (pathReplacement.incl e ≫ pathReplacement.proj e) :=
    (isPointwiseEquivalence_of_section (pathReplacement.incl_snd e)
      (pathFibreProduct.trivialFibrations_snd_id e.hom Z.property)).comp
        (isPointwiseEquivalence_of_rlp
          (pathFibreProduct.rlp_monomorphisms_fst_id_of_isEquivalenceOver W.property Z.property
            e.hom (he.isEquivalenceOver (SSet.leftFibrations.isCoCartesianFibration W.property)
              (SSet.leftFibrations.isCoCartesianFibration Z.property) (Hom.points_proj e))))
  rwa [pathReplacement.incl_proj] at h

/-- The fibre product of an affine derived scheme over a prestack with that prestack is affine. -/
theorem exists_isStronglyInitial_fibreProduct_id {Y : Prestack k} {A : (animatedAlgebras k) _⦋0⦌}
    (u : Spec A ⟶ Y) :
    ∃ x : (Prestack.fibreProduct u (𝟙 Y)).points _⦋0⦌, IsStronglyInitial x :=
  (exists_isStronglyInitial_iff_of_trivialFibration
    ((isPointwiseEquivalence_id Y).rlp_monomorphisms_fst u)).2
      ⟨_, AffineOpenPoints.isStronglyInitial_identityPoint A⟩

end FurtherTheorems.PerfectStacks
