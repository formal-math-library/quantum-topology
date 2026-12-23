import Canon.DerivedGeometry.QuasiSmoothStack
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Smooth.Conditions
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Tangent.Compatibility
import Canon.Lemmas.DerivedGeometry.SingularSupport.ImageLocusPullback
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasPair
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SmoothPoints.RelatedClasses
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibre
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.PointRing

/-!
# Quasi-smoothness is recognised on a covering family of smooth affines

In a stack locally almost of finite type every affine smooth over it is paired with the members of
a covering family of smooth affines.  Quasi-smoothness ascends to the common affines and descends
from them, so it holds everywhere when it holds on the family.

See more: Arinkin–Gaitsgory, *Singular support of coherent sheaves and geometric Langlands
conjecture*, Section 8.1.

## Main results

* `LanglandsSpectral.isQuasiSmoothStack_of_smoothPoints`
-/

universe u

open CategoryTheory SSet Simplicial Opposite DerivedGeometry DerivedGeometry.Prestack CommDGAlgCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k] [IsNoetherianRing k]

/-- **A stack with a covering family of quasi-smooth smooth affines is quasi-smooth.** -/
theorem isQuasiSmoothStack_of_smoothPoints (hT : InfinityCat.IsEquivalence (toAnimated k))
    {Y : Prestack k} (hY : IsArtinStack Y) (hlaft : IsLocallyAlmostOfFiniteType Y)
    {ι : Type (u + 1)} (x : ι → (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (hsurj : IsJointlySurjective (animatedAlgebras.piZero k) Y.proj
      fun i => (dgPoints.point Y).app _ (x i).1)
    (hqs : ∀ i, DG.IsQuasiSmoothAlgebra (algebraOf ((smoothPoints.algebra Y).app _ (x i)))) :
    IsQuasiSmoothStack Y := by
  refine hY.isQuasiSmoothStack_iff.2 ⟨hlaft, fun y => ?_⟩
  obtain ⟨z, e, e', hseen⟩ := exists_smooth_pair hT x y hsurj
  have hft := finiteType_zeroHomology_smoothPoints hlaft
  have := hft y
  have := fun i => hft (z i)
  choose ψ hψ using fun i =>
    show ∃ φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ (z i))).1,
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ (e i).edge
    from exists_algebraMap_of_edge ((e i).map (smoothPoints Y).ι)
  choose ψ' hψ' using fun i =>
    show ∃ φ : (algebraOf ((smoothPoints.algebra Y).app _ (x i))).1 ⟶
        (algebraOf ((smoothPoints.algebra Y).app _ (z i))).1,
      (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ (e' i).edge
    from exists_algebraMap_of_edge ((e' i).map (smoothPoints Y).ι)
  have hfs := fun i => isFlatMap_and_smooth_of_edge ((e i).map (smoothPoints Y).ι) (hψ i)
    (isSmooth_point_of_smoothPoints (e i))
  have hfs' := fun i => isFlatMap_and_smooth_of_edge ((e' i).map (smoothPoints Y).ι) (hψ' i)
    (isSmooth_point_of_smoothPoints (e' i))
  obtain ⟨m, hm⟩ := exists_primeMap (R := algebraOf ((smoothPoints.algebra Y).app _ y))
    (s := Y.proj.app _ ((dgPoints.point Y).app _ y.1))
    (y.1.2.trans (congrArg ((toAnimated k).app _) (algebraVertex_algebraOf _).symm))
  have hcov : ∀ P, ∃ i, P ∈ Set.range (PrimeSpectrum.comap (zeroHomologyMap (ψ i)).toRingHom) := by
    intro P
    obtain ⟨i, hi⟩ := hseen (m P)
    refine ⟨i, hm (algebraOf ((smoothPoints.algebra Y).app _ (z i))) (ψ i) _ _ ?_ P hi⟩
    exact (e i).edge.1.2.trans (congrArg ((toAnimated k).app _) (hψ i).symm)
  simp only [← mapZeroHomology_eq_zeroHomologyMap] at hfs hfs' hcov
  exact isQuasiSmoothAlgebra_of_smooth_cover (fun i => (hfs i).1) (fun i => (hfs i).2) hcov
    (algebraOf _).2 (fun i => (algebraOf _).2) fun i =>
      have := hft (x i)
      isQuasiSmoothAlgebra_of_smooth (hfs' i).1 (hfs' i).2 (algebraOf _).2 (algebraOf _).2 (hqs i)

end LanglandsSpectral

end
