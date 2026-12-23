import Canon.HeegaardFloer.IntegralHomology
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Sutured.OrientationPullback
import Canon.Lemmas.FloerAnalysis.Flavours.HatLevel
import Canon.Lemmas.FloerAnalysis.MINUS.PointedOfAnalytic
import Canon.Lemmas.Links2.Proofs.BasedDiagram.Basic
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Section.Homology

/-!
# The hat group over the integers

The proofs take the homology of the signed hat complex on all generators of a based diagram.  When
the diagram is a pointed Heegaard diagram of a closed three-manifold, this is the official Heegaard
Floer homology over the integers, of the hat flavour.

## Main results

* `Published2.Links.BasedDiagram.nonempty_hatGroup_addEquiv`: the two groups are isomorphic.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace Published2.Links.BasedDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The coefficients of a sum of multiples of generators. -/
private theorem finsum_single_apply {G : Type*} [Finite G] (f : G → ℤ) (y : G) :
    (∑ᶠ z, Finsupp.single z (f z)) y = f y := by
  cases nonempty_fintype G
  rw [finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finset.sum_eq_single y (fun z _ hz => Finsupp.single_eq_of_ne hz.symm) (by simp),
    Finsupp.single_eq_same]

/-- **The hat group of the proofs is the official Heegaard Floer homology of the hat flavour**, with
all generators.  Let `D` be a pointed Heegaard diagram of a closed oriented three-manifold with
analytic data and at least one circle of each kind, `or` a coherent system of orientations and `J` a
path of almost complex structures.  Then `FarFloer.Based.hatGroup` of the based diagram with these
data is isomorphic to the official group. -/
theorem nonempty_hatGroup_addEquiv (D : AnalyticDiagram o) (hd : 0 < D.genus + 1 - 1)
    (or : D.Orientations) (J : D.StructurePath) :
    Nonempty (FarFloer.Based.hatGroup
      (A := analyticDataEquiv _ (AnalyticBridge.data D hd)) or J ≃+
        D.integralHomology or J Flavour.hat univ) := by
  classical
  have := AnalyticBridge.finite_generator D
  have h0 : lowerLevel ℤ (↥(univ : Set D.Generator)) Flavour.hat.levels = 0 := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    have hp : ¬((p.2 : ℤ) - 1 ∈ Flavour.hat.levels) := by
      have h1 : (p.2 : ℤ) = 0 := p.2.2
      change ¬((p.2 : ℤ) - 1 = 0)
      omega
    simp [lowerLevel, hp]
  let c (x y : ↥(univ : Set D.Generator)) (n : ℤ) : ℤ :=
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint J x.1 y.1 (fun φ O => CoherentOrientation.diskSign or J φ O) n
  let δ := FarFloer.Based.hatSigned (A := analyticDataEquiv _ (AnalyticBridge.data D hd)) or J
  have h1 (x y : ↥(univ : Set D.Generator)) : δ (Finsupp.single x 1) y = c x y 0 := by
    refine (DFunLike.congr_fun ((Finsupp.linearCombination_single ℤ 1 x).trans (one_smul ℤ _))
      y).trans ((finsum_single_apply _ y).trans ?_)
    refine finsum_congr fun φ => if_congr ?_ rfl rfl
    exact and_congr_right fun _ => ⟨fun h => h (0 : Fin 1), fun h _ => h⟩
  obtain ⟨e, -⟩ := FurtherProofs.MonopoleKnot.exists_polynomialHomology_addEquiv
    (U := lowerLevel ℤ (↥(univ : Set D.Generator)) Flavour.hat.levels)
    (δ := levelDifferential c Flavour.hat.levels) (fun x _ => by rw [h0]; exact map_zero _)
    fun x => ⟨0, by rw [h0]; exact (map_zero _).symm⟩
  obtain ⟨e'⟩ := FarFloer.Sutured.nonempty_cyclesModBoundaries_equiv
    (FlavourLevels.hatLevelEquiv ℤ (Equiv.refl (↥(univ : Set D.Generator)))) (δ := δ)
    (FlavourLevels.levelMap_hatLevelEquiv (c := c) (fun x y n hn => if_pos hn) (Equiv.refl _)
      (Equiv.refl _) h1)
  exact ⟨e'.trans e⟩

end Published2.Links.BasedDiagram
