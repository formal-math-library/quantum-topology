import Canon.DerivedGeometry.DerivedStack
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.FibreCover
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Inputs
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Gluing.Pullback
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.SingularLocus.Presentation
import Canon.Lemmas.FurtherTheory.QuasiSmooth.SmoothCriterion

/-!
# Quasi-smooth schemes and their singularities, from basic opens and gluing

The theorem on quasi-smooth schemes and their singularities follows from three inputs: dg
algebras model animated algebras, cycles of degree zero cut out basic opens of charts, and on a
quasi-smooth scheme points of the singularities lift uniquely along the steps between charts.

## Main results

* `FurtherTheory.QuasiSmooth.quasiSmooth_singularities_of_inputs`.
-/

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat

namespace FurtherTheory.QuasiSmooth

open DerivedGeometry DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k] {Z : Prestack k}
  (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hfin : ∀ y, IsAffineOpenPoint Z y → animatedAlgebras.IsAlmostFiniteType (Z.proj.app _ y))
  (hbasic : ∀ (y : AffineChart Z) (a : y.algebra.1.zeroCycles),
    ∃ (z : AffineChart Z) (h : z.algebra.1 = Localisation.algebra a),
      IsChartMap y z (Localisation.incl a ≫ eqToHom h.symm) ∧
      ∀ p, Nonempty (SSet.Edge z.1.1.1 p) ↔ ∃ e : SSet.Edge y.1.1.1 p,
        IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
          (y.piZeroEquiv (y.algebra.1.toZeroHomology a))))

include hT hbasic hfin in
/-- **Quasi-smooth schemes and their singularities**, given basic opens and the lifting of points
of the singularities along steps. -/
theorem quasiSmooth_singularities_of_inputs (hstack : IsDerivedStack Z.obj)
    (hcover : HasAffineOpenCover Z)
    (hfwd : IsQuasiSmooth Z → ∀ ⦃y y' : AffineChart Z⦄ ⦃S : CommAlgCat.{u} k⦄
      (a : y.classicalAlgebra ⟶ S) (b : y'.classicalAlgebra ⟶ S) (t : y.singularityAlgebra ⟶ S),
      ChartStep a b → y.baseHom ≫ t = a → ∃ t', y'.baseHom ≫ t' = b ∧ SingularityStep t t')
    (hbwd : IsQuasiSmooth Z → ∀ ⦃y y' : AffineChart Z⦄ ⦃S : CommAlgCat.{u} k⦄
      (a : y.classicalAlgebra ⟶ S) (b : y'.classicalAlgebra ⟶ S)
      (t' : y'.singularityAlgebra ⟶ S),
      ChartStep a b → y'.baseHom ≫ t' = b → ∃ t, y.baseHom ≫ t = a ∧ SingularityStep t t')
    (hloop : IsQuasiSmooth Z → ∀ ⦃y : AffineChart Z⦄ ⦃S : CommAlgCat.{u} k⦄
      (t t' : y.singularityAlgebra ⟶ S), y.baseHom ≫ t = y.baseHom ≫ t' →
      Relation.EqvGen (fun p q : Σ y : AffineChart Z, (y.singularityAlgebra ⟶ S) =>
          SingularityStep p.2 q.2) ⟨y, t⟩ ⟨y, t'⟩ →
        Ideal.span (α := ↥S) {x | ∀ (S' : CommAlgCat.{u} k) (g : S ⟶ S'),
          IsUnit (g.hom x) → t ≫ g = t' ≫ g} = ⊤) :
    (IsQuasiSmooth Z ↔
      IsCoveredByCharts Z {y | ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (m : ℕ)
        (φ : Fin m → R) (θ : R →ₐ[k] y.algebra.1.zeroHomology),
        Algebra.Smooth k R ∧ Nonempty (DerivedFibrePresentation φ y.algebra θ)}) ∧
    (∀ hqs : IsQuasiSmooth Z,
      (∀ y : AffineChart Z,
        IsPullback (y.singularityMap hstack hcover hqs) y.singularityBase
          (singularityProjection Z hstack hcover hqs) (y.classicalMap hstack hcover)) ∧
      (∀ (y : AffineChart Z) (R : Type u) [CommRing R] [Algebra k R] [Algebra.Smooth k R] (m : ℕ)
          (φ : Fin m → R) (θ : R →ₐ[k] y.algebra.1.zeroHomology)
          (P : DerivedFibrePresentation φ y.algebra θ),
        Function.Surjective θ ∧ RingHom.ker θ = Ideal.span (Set.range φ) ∧
          ∃ c : Fin m → DG.DegreeTwoClass y.algebra.1,
            (∀ i, P.IsCoordinateClass i (c i)) ∧
              let β : MvPolynomial (Fin m) R →+* DG.SingularityRing y.algebra.1 :=
                MvPolynomial.eval₂Hom
                  ((algebraMap y.algebra.1.zeroHomology (DG.SingularityRing y.algebra.1)).comp
                    θ.toRingHom)
                  fun i => SymmetricAlgebra.ι y.algebra.1.zeroHomology
                    (DG.DegreeTwoClass y.algebra.1) (c i)
              Function.Surjective β ∧
                RingHom.ker β = (singularityIdeal k φ).comap
                  (MvPolynomial.map (Ideal.Quotient.mk (Ideal.span (Set.range φ))))) ∧
      ((IsClassical Z ∧ ∀ y : AffineChart Z, Algebra.Smooth k y.algebra.1.zeroHomology) ↔
        IsIso (singularityProjection Z hstack hcover hqs))) := by
  have hbasic' : ∀ (y : AffineChart Z) (a : y.algebra.1.zeroCycles) (x : Z.points _⦋0⦌)
      (e : SSet.Edge y.1.1.1 x), IsField (pointRing (animatedAlgebras.piZero k) Z.proj x) →
      IsUnit ((pointMap (animatedAlgebras.piZero k) Z.proj e).hom
        (y.piZeroEquiv (y.algebra.1.toZeroHomology a))) →
      ∃ z : AffineChart Z,
        z.algebra = ⟨Localisation.algebra a, Localisation.isSemifree_algebra a y.algebra.2⟩ ∧
          Nonempty (SSet.Edge z.1.1.1 x) := fun y a x e _ hu =>
    let ⟨z, h, _, hz⟩ := hbasic y a
    ⟨z, Subtype.ext h, (hz x).2 ⟨e, hu⟩⟩
  refine ⟨isQuasiSmooth_iff_isCoveredByCharts hfin hbasic' hstack, fun hZ =>
    ⟨fun y => ?_, fun y R _ _ _ m φ θ P => P.exists_singularityRing_presentation,
      isClassical_and_smooth_iff_isIso_projection hT hfin
        (fun y => y.isQuasiSmoothAlgebra_of_basicOpen hT hfin hbasic hZ) hstack hcover hZ
        (hfwd hZ) (hbwd hZ) (hloop hZ)⟩⟩
  exact isPullback_sheafify_gluedPointsMap (hη := SingularityStep.chartStep) (hfwd hZ) (hbwd hZ)
    (hloop hZ) y

end FurtherTheory.QuasiSmooth
