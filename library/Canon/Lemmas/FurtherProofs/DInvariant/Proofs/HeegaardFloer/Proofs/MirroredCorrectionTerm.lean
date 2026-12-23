import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.HeegaardFloer.TowerDuality
import Canon.Lemmas.HeegaardFloer.TowerRelabel
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Reversal.Mirror
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.TorsionChernClass

/-!
# The correction term of the reversed manifold

The mirror diagram `(-Σ, α, β, z)` of `(Y, -o)` has the generators of each class of vector fields
that `(Σ, α, β, z)` has, the transposed coefficients and the opposite degrees.  So for a rational
homology sphere the bottoms of the towers are the opposite ones, from two inputs: the degrees of the
mirror diagrams are the opposite ones, and at a generic path the infinity complex of a diagram is a
complex with homology one copy of the Laurent polynomials.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.isLevelTowerBottom_mirrored`: the bottom on the mirror
  diagram.
* `FurtherProofs.DInvariant.FloerAnalysis.holdsForGenericPath_bottom_mirrored`: **the bottoms
  change their sign**. -/

open scoped Manifold ContDiff Polynomial LaurentPolynomial

open Set HeegaardFloer HeegaardFloer.Reversal FurtherProofs.DInvariant.HeegaardFloer.Reversal

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [TopologicalSpace.MetrizableSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {t : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The bottom of the tower of the mirror diagram** at the mirrored path is the negative one. -/
theorem isLevelTowerBottom_mirrored (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (D : AnalyticDiagram o) (hg : 0 < D.genus) {J : D.StructurePath}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) {N : D.Generator → ℤ}
    (hN : D.IsRelativeGrading (D.spinGenerators t) N)
    (hsq : ∀ v, levelDifferential (fun x y : D.spinGenerators t => levelCount
        SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels
      (levelDifferential (fun x y : D.spinGenerators t => levelCount
        SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels v) = 0)
    (he : Nonempty (levelHomology (fun x y : D.spinGenerators t => levelCount
        SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]]
      (ZMod 2)[T;T⁻¹]))
    {a d : ℚ} (hd : IsLevelTowerBottom (fun x y : D.spinGenerators t => levelCount
        SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        (x.1 : D.SymProduct) (y.1 : D.SymProduct)) (fun x => N x) a d) :
    IsLevelTowerBottom
      (fun x y : (mirroredDiagram D).spinGenerators t => levelCount SymmetricProductSpace.mk
        (range ∘ (mirroredDiagram D).lower) (range ∘ (mirroredDiagram D).upper)
        (mirroredDiagram D).basepoint (mirroredPath D J)
        (x.1 : (mirroredDiagram D).SymProduct) (y.1 : (mirroredDiagram D).SymProduct))
      (fun x => -N ((mirroredGenerator D).symm x)) (-a) (-d) := by
  obtain ⟨e⟩ := he
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite (mirroredDiagram D).Generator := Finite.of_equiv _ (mirroredGenerator D)
  have H := GradedTower.isGradedBy_levelCount J hN
    (RationalGrading.gradingIndeterminacy_eq_zero hY D hg (D.spinGenerators t))
  have hc : ∀ (x y : D.spinGenerators t) (n : ℤ), levelCount SymmetricProductSpace.mk
      (range ∘ (mirroredDiagram D).lower) (range ∘ (mirroredDiagram D).upper)
      (mirroredDiagram D).basepoint (mirroredPath D J)
      ((mirroredSpinEquiv D t x).1 : (mirroredDiagram D).SymProduct)
      ((mirroredSpinEquiv D t y).1 : (mirroredDiagram D).SymProduct) n =
    levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
      (y.1 : D.SymProduct) (x.1 : D.SymProduct) n :=
    fun x y n => levelCount_mirrored D hJ x.1 y.1 n
  have hM : ∀ x : D.spinGenerators t,
      -N ((mirroredGenerator D).symm (mirroredSpinEquiv D t x).1) = -N x.1 := fun x =>
    congrArg (fun z => -N z) ((mirroredGenerator D).symm_apply_apply x.1)
  have H' : GradedTower.IsGradedBy
      (fun x y : (mirroredDiagram D).spinGenerators t => levelCount SymmetricProductSpace.mk
        (range ∘ (mirroredDiagram D).lower) (range ∘ (mirroredDiagram D).upper)
        (mirroredDiagram D).basepoint (mirroredPath D J)
        (x.1 : (mirroredDiagram D).SymProduct) (y.1 : (mirroredDiagram D).SymProduct))
      fun x => -N ((mirroredGenerator D).symm x) :=
    { eq_zero_of_neg := fun _ _ _ hn => if_pos hn
      degree_eq := fun x y n hne => by
        obtain ⟨x, rfl⟩ := (mirroredSpinEquiv D t).surjective x
        obtain ⟨y, rfl⟩ := (mirroredSpinEquiv D t).surjective y
        rw [hM x, hM y]
        exact H.transpose.degree_eq x y n (by rw [← hc x y n]; exact hne) }
  exact (GradedTower.isLevelTowerBottom_equiv_iff (mirroredSpinEquiv D t) hc hM H.transpose H'
    (-a) (-d)).2 (GradedTower.isLevelTowerBottom_transpose H hsq e hd)

/-- **The bottoms of the mirror diagram are the negative ones** for generic paths, given that its
degrees are the opposite ones and that the infinity complexes have one tower at generic paths. -/
theorem holdsForGenericPath_bottom_mirrored (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {deg : DegreeFamily} (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (hdeg : ∀ x ∈ D.spinGenerators t, deg (mirroredDiagram D) (mirroredGenerator D x) = -deg D x)
    (hinf : D.HoldsForGenericPath fun J =>
      (∀ v, levelDifferential (fun x y : D.spinGenerators t => levelCount
          SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
          (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels
        (levelDifferential (fun x y : D.spinGenerators t => levelCount
          SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
          (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels v) = 0) ∧
      Nonempty (levelHomology (fun x y : D.spinGenerators t => levelCount
          SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
          (x.1 : D.SymProduct) (y.1 : D.SymProduct)) Flavour.infinity.levels ≃ₗ[(ZMod 2)[X]]
        (ZMod 2)[T;T⁻¹])) {d : ℚ}
    (hd : D.HoldsForGenericPath fun J => ∃ (M : D.Generator → ℤ) (a : ℚ),
      IsLiftedGrading deg D t M a ∧ IsTowerBottomModTwo (fun x y : D.spinGenerators t => levelCount
        SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) D.basepoint J
        (x.1 : D.SymProduct) (y.1 : D.SymProduct)) (fun x => M x) a d) :
    (mirroredDiagram D).HoldsForGenericPath fun J =>
      ∃ (M : (mirroredDiagram D).Generator → ℤ) (a : ℚ),
        IsLiftedGrading deg (mirroredDiagram D) t M a ∧ IsTowerBottomModTwo
          (fun x y : (mirroredDiagram D).spinGenerators t => levelCount SymmetricProductSpace.mk
            (range ∘ (mirroredDiagram D).lower) (range ∘ (mirroredDiagram D).upper)
            (mirroredDiagram D).basepoint J (x.1 : (mirroredDiagram D).SymProduct)
            (y.1 : (mirroredDiagram D).SymProduct)) (fun x => M x) a (-d) := by
  refine holdsForGenericPath_mirrored D (fun J hJ hgood => ?_)
    (FlavourLevels.holdsForGenericPath_and D hd hinf)
  obtain ⟨⟨N, a, hN, hb⟩, hsq, he⟩ := hgood
  exact ⟨_, _, isLiftedGrading_mirrored D
      (hasTorsionChernClass_of_isRationalHomologySphere _ hY t) hN hdeg,
    isLevelTowerBottom_mirrored hY D hg hJ hN.1 hsq he hb⟩

end FurtherProofs.DInvariant.FloerAnalysis

end
