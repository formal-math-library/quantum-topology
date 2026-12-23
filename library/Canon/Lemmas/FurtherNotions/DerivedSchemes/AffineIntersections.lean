import Canon.DerivedGeometry.Prestack
import Canon.DerivedGeometry.ZariskiOpen
import Canon.Lemmas.DerivedGeometry.AffineMorphism.OpenIntersection
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.BaseChange.AffineSlices
import Canon.Lemmas.FurtherTheory.AnimatedColimits.Colimits

/-!
# Affines in a prestack with affine diagonal

Over any ground ring, the affines over a prestack with affine diagonal are affine over it, and
affine parts meet in affine parts.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.2, 3.1.

## Main results

* `FurtherNotions.isAffineMorphism_forget`
* `FurtherNotions.isAffineSubprestack_inter`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry

namespace FurtherNotions

variable {k : Type u} [CommRing k]

/-- Animated algebras have pushouts. -/
theorem hasPushouts_animatedAlgebras : InfinityCat.HasColimitsOfShape
    (pushout InfinityCat.intervalZero.{u + 1} InfinityCat.intervalZero.{u + 1})
    (animatedAlgebras k) :=
  FurtherTheory.AnimatedColimits.hasColimitsOfShape k
    (small_obj_pushout _ _ (small_obj_stdSimplex 1) (small_obj_stdSimplex 1))

/-- Animated algebras have binary coproducts. -/
theorem exists_isStronglyInitial_slices (s a : (animatedAlgebras k) _⦋0⦌) :
    ∃ w : (pullback (altSlice.forget (SSet.const s : Δ[0] ⟶ animatedAlgebras k))
      (altSlice.forget (SSet.const a : Δ[0] ⟶ animatedAlgebras k))) _⦋0⦌, IsStronglyInitial w := by
  have := animatedAlgebras.quasicategory k
  have ha := altSlice.leftFibrations_forget (SSet.const a : Δ[0] ⟶ animatedAlgebras k)
  obtain ⟨i, hi, -⟩ := exists_slice_vertex s
  have h := isAffineMorphism_of_isStronglyInitial hasPushouts_animatedAlgebras
    (altSlice.forget (SSet.const a : Δ[0] ⟶ animatedAlgebras k)) (q := 𝟙 _)
    (MorphismProperty.id_mem leftHornInclusions.{u + 1}.rlp _) (by rwa [Category.comp_id])
    ((exists_slice_vertex a).imp fun _ h ↦ h.1) ⟨_, animatedAlgebras.isStronglyInitial_ofAlgebra⟩
  exact h.exists_isStronglyInitial_pullback (altSlice.leftFibrations_forget _) hi

variable {X : Prestack k} (hX : HasAffineDiagonal X.proj)
include hX

/-- **The affines over a prestack with affine diagonal are affine over it.** -/
theorem isAffineMorphism_forget (y : X.points _⦋0⦌) :
    IsAffineMorphism (altSlice.forget (SSet.const y : Δ[0] ⟶ X.points)) :=
  have := animatedAlgebras.quasicategory k
  isAffineMorphism_forget_of_hasAffineDiagonal X.property hX exists_isStronglyInitial_slices y

/-- **With an affine diagonal, affine parts meet in affine parts.** -/
theorem isAffineSubprestack_inter {P Q : Set (X.points _⦋0⦌)}
    (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) (hQ : ∀ x y, Edge x y → x ∈ Q → y ∈ Q)
    (hPa : IsAffineSubprestack P) (hQa : IsAffineSubprestack Q) : IsAffineSubprestack (P ∩ Q) :=
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  let ⟨_, hc⟩ := hPa
  let ⟨_, hd⟩ := hQa
  exists_isStronglyInitial_inter (isAffineMorphism_forget hX) hP hc hQ hd

end FurtherNotions
