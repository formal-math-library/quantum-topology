/-
A vertex of the minus flavour for a Spin^c structure that is not torsion.
-/
import Canon.Lemmas.FloerTheory.SphereCircleVertex.Witnesses.Witness

/-!
# The minus complex of the radial class of `S² × S¹`

On a diagram of positive genus on which no nearly symmetric structure has a holomorphic sphere of
the positive class through a generator, all these structures together are a neighbourhood as the
generic paths ask, so there is a generic path.  This holds on the torus.  With the basepoint in a
bigon the diagram of `S² × S¹` with two crossings is strongly admissible for the class of the radial
field, whose first Chern class is twice a generator, so it is a vertex of the minus flavour.

## Main definitions

* `FloerTheory.SphereCircleVertex.bigonBased`: the manifold based at a point of a bigon.
* `FloerTheory.SphereCircleVertex.minusRadialVertex`: the vertex.

## Main results

* `FloerTheory.SphereCircleVertex.nonempty_genericPaths`: generic paths where there is no sphere.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.SphereCircleVertex

open HeegaardFloer.SphereCircleModel (Space radialClass)

/-- **A diagram of positive genus without spheres has a generic path.** -/
theorem nonempty_genericPaths {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (D : AnalyticDiagram o) (hg : 0 < D.genus)
    (hfree : GenericPaths.IsSphereFree SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper)
        D.marked D.nearDiagonal D.metric F}) : (GenericPaths D).Nonempty := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd : 0 < D.genus + 1 - 1 := hg
  let A := AnalyticBridge.data D hd
  obtain ⟨J₀, hN, hJ₀⟩ := D.exists_isNearlySymmetric
  have hU : GenericPaths.IsNeighbourhoodFor D {F | IsNearlySymmetric (range ∘ D.lower)
      (range ∘ D.upper) D.marked D.nearDiagonal D.metric F} := by
    refine ⟨⟨univ, isOpen_univ, (inter_univ _).symm⟩,
      ⟨hN, ComplexStructurePath.isNearlySymmetricPathFor_smul_I hN.2.2.2.1 _⟩, ?_, hfree⟩
    have := NearlySymmetricContractible.contractibleSpace hN.2.2.2.1 hN.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
    exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hN, h⟩⟩ :
      {F : EndomorphismField 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct |
        IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal D.metric F} =
          NearlySymmetricContractible.structures D.nearDiagonal D.metric)).contractibleSpace
  have hT : A.HoldsForGenericPath (GenericPaths.IsTransverse SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper)) :=
    FurtherTheory.FloerCount.holdsForGenericPath_regularDiscs A hp hp'
      (TR.hasDiscIndex_of_smooth hp hp' (FurtherTheory.FloerCount.hasSmoothDiscs A))
      fun J hreg => GenusOneExample.isTransverse_of_smoothDiscs
        (FurtherTheory.FloerCount.hasSmoothDiscs A) hp hp' J hreg
  have hP : D.HoldsForGenericPath fun J =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧
        ∀ r ∈ Icc (0 : ℝ) 1, IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked
          D.nearDiagonal D.metric (J r) :=
    ⟨univ, isOpen_univ, mem_univ _, univ, IsGδ.univ, dense_univ,
      fun J _ => ⟨J.2.1, fun r hr => (J.2.2 r hr).1⟩⟩
  obtain ⟨J, ⟨hJ, hJU⟩, hJT⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticBridge.holdsForGenericPath_and_data hd hP hT)
  exact ⟨J, hJ, ⟨_, hU, hJU⟩, hJT⟩

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The product of the sphere and the circle at a point of a bigon. -/
def bigonBased : BasedThreeManifold where
  __ := based
  basepoint := SphereCircleFinger.bigonPoint

/-- The diagram with the basepoint in a bigon. -/
def bigonDiagram : AnalyticDiagram SphereCircleModel.orientation :=
  SphereCircleFinger.diagram SphereCircleFinger.inclusion_bigonBasepoint_mem

/-- It is admissible for the minus flavour and the class of the radial field. -/
theorem isAdmissibleFor_bigonDiagram : bigonDiagram.IsAdmissibleFor Flavour.minus radialClass := by
  have h1 : (fun i => bigonDiagram.inclusion ∘ bigonDiagram.lower i) =
      SphereCircleFinger.lowerCircle := funext SphereCircleFinger.inclusion_comp_lowerCurve
  have h2 : (fun i => bigonDiagram.inclusion ∘ bigonDiagram.upper i) =
      SphereCircleFinger.upperCircle := funext SphereCircleFinger.inclusion_comp_upperCurve
  have h3 : bigonDiagram.inclusion bigonDiagram.basepoint = SphereCircleFinger.bigonPoint :=
    SphereCircleFinger.inclusion_bigonBasepoint
  unfold AnalyticDiagram.IsAdmissibleFor
  rw [h1, h2, h3]
  exact ⟨fun _ => SphereCircleFinger.isStronglyAdmissible_radial_bigonPoint,
    fun h => absurd (show (-1 : ℤ) < 0 by norm_num) h⟩

/-- The vertex of the minus flavour and the class of the radial field. -/
def minusRadialVertex : FloerVertex bigonBased Flavour.minus radialClass where
  diagram := bigonDiagram
  path := (nonempty_genericPaths bigonDiagram Nat.one_pos
    (TorusSpheres.isSphereFree _ _ _ _)).choose
  inclusion_basepoint := SphereCircleFinger.inclusion_bigonBasepoint
  isAdmissible := isAdmissibleFor_bigonDiagram
  mem_generic := (nonempty_genericPaths bigonDiagram Nat.one_pos
    (TorusSpheres.isSphereFree _ _ _ _)).choose_spec

end FloerTheory.SphereCircleVertex
