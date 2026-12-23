import Canon.DerivedGeometry.CoherentSheaves
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.SmoothStack
import Canon.Lemmas.DerivedGeometry.AffineOpenBaseChange
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Diagonal
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.MappingPrestack.ZariskiGluing
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasCover
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SmoothEdgeBaseChange
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence

/-!
# Smooth covers of base changes

Let Zariski opens cover the source of a map of prestacks such that the map is affine with smooth
base changes on each of them.  Then they cover each base change of the map to an affine scheme, and
are affine opens of it smooth over that scheme.  Affine schemes smooth over the opens are smooth over
that scheme too.

## Main results

* `FurtherNotions.exists_smooth_cover_baseChange`
* `FurtherNotions.exists_isAffineMorphismWith_toPoint`: smooth affine opens over the point.
* `FurtherNotions.isSmooth_slicePointEdge`: composites.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry CartesianMonoidalCategory

noncomputable section

namespace FurtherNotions

variable {k : Type u} [CommRing k] {V X : Prestack k} {ι : Type u}

/-- **A cover on which a map is affine and smooth covers its base changes to affine schemes.** -/
theorem exists_smooth_cover_baseChange {f : V ⟶ X} {P : ι → Set (V.points _⦋0⦌)}
    (hP : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) V.proj (P i) ∧
      IsAffineMorphismWith X.proj {e | animatedAlgebras.IsSmooth e}
        ((InfinityCat.fullSubcomplex V.points (P i)).ι ≫ Prestack.Hom.points f))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) V.proj x) → ∃ i, x ∈ P i)
    (x : X.points _⦋0⦌) :
    ∃ (ι : Type u)
        (P : ι → Set ((pointFibreProduct (Prestack.Hom.points f) x : SSet.{u + 1}) _⦋0⦌)),
      (∀ i, IsZariskiOpen (animatedAlgebras.piZero k)
          ((pointFibreProduct (Prestack.Hom.points f) x).ι ≫ fst _ _ ≫ V.proj) (P i) ∧
        ∃ c : (InfinityCat.fullSubcomplex
          (pointFibreProduct (Prestack.Hom.points f) x : SSet.{u + 1}) (P i) : SSet.{u + 1}) _⦋0⦌,
          InfinityCat.IsStronglyInitial c ∧
            animatedAlgebras.IsSmooth (X.proj.app _ (pointFibreProduct.edge c.1))) ∧
      ∀ v, IsField (pointRing (animatedAlgebras.piZero k)
        ((pointFibreProduct (Prestack.Hom.points f) x).ι ≫ fst _ _ ≫ V.proj) v) → ∃ i, v ∈ P i :=
  ⟨ι, fun i => {v | v.1.1 ∈ P i}, fun i => ⟨by
      have h := (hP i).1.preimage (animatedAlgebras.piZero k)
        ((pointFibreProduct (Prestack.Hom.points f) x).ι ≫ fst _ _)
      rwa [Category.assoc] at h,
    exists_isStronglyInitial_preimage
      (S := {e | animatedAlgebras.IsSmooth (X.proj.app _ e)}) ((hP i).2.exists_initial x)⟩,
    fun v hv => hcov v.1.1 hv⟩

/-- **A prestack is affine and smooth over the point on its smooth affine opens.** -/
theorem exists_isAffineMorphismWith_toPoint [Algebra ℚ k] {y : ι → V.points _⦋0⦌}
    (hy : ∀ i, V.IsAffineOpenPoint (y i) ∧
      animatedAlgebras.IsSmoothOverBase (V.proj.app _ (y i)))
    (hcov : ∀ x, IsField (pointRing (animatedAlgebras.piZero k) V.proj x) →
      ∃ i, Nonempty (SSet.Edge (y i) x)) :
    ∃ P : ι → Set (V.points _⦋0⦌),
      (∀ i, IsZariskiOpen (animatedAlgebras.piZero k) V.proj (P i) ∧
        IsAffineMorphismWith (Prestack.point k).proj {e | animatedAlgebras.IsSmooth e}
          ((InfinityCat.fullSubcomplex V.points (P i)).ι ≫
            Prestack.Hom.points (Prestack.toPoint V))) ∧
      ∀ x, IsField (pointRing (animatedAlgebras.piZero k) V.proj x) → ∃ i, x ∈ P i := by
  choose hy hs using hy
  choose P hPo hyP hi using hy
  choose e he using hs
  refine ⟨P, fun i => ⟨hPo i, isAffineMorphismWith_of_isSmooth
    (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) (Prestack.point k).property
    (MorphismProperty.comp_mem leftHornInclusions.{u + 1}.rlp _ _
      (InfinityCat.leftFibrations_fullSubcomplex_ι _ fun _ _ => (hPo i).mem_of_edge) V.property)
    animatedAlgebras.isStronglyInitial_ofAlgebra (hi i) (e i) (he i)⟩, fun x hx => ?_⟩
  exact (hcov x hx).imp fun i ⟨d⟩ =>
    (hPo i).mem_of_edge d ((vertex_mem_fullSubcomplex_iff _).1 (hyP i))

/-- An affine scheme that is smooth over another one, itself smooth over `x`, is smooth over `x`. -/
theorem isSmooth_slicePointEdge {x : X.points _⦋0⦌}
    {s t : (altSlice (SSet.const x : Δ[0] ⟶ X.points)) _⦋0⦌} (e : SSet.Edge s t)
    (hs : animatedAlgebras.IsSmooth (X.proj.app _ (slicePointEdge s).edge))
    (he : animatedAlgebras.IsSmooth (X.proj.app _ (forgetEdge e).edge)) :
    animatedAlgebras.IsSmooth (X.proj.app _ (slicePointEdge t).edge) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations X.property
  obtain ⟨d⟩ := nonempty_compStruct_slicePointEdge e
  have h := animatedAlgebras.IsSmooth.comp (d.map X.proj) hs he
  exact h

end FurtherNotions

end
