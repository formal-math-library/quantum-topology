/-
A vertex of the system of Floer groups whose diagram has discs.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerTheory.GenusOneExample.Transverse
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.Diagram
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.FloerAnalysis.Naturality.TorusSphereFree
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.HeegaardFloer.NearlySymmetricContractible
import Canon.Models.FurtherTheory.TrefoilDiagram.Complex

/-!
# A vertex with discs

The based sphere at the first basepoint has, for every flavour and every `Spin^c` structure, a
vertex on the diagram of the two waves whose path counts the free lens oddly.  On the torus there
is no sphere, so all nearly symmetric structures together are a neighbourhood as the generic paths
ask, and a generic path of these has all moduli spaces cut out transversally.

## Main definitions

* `FloerTheory.GenusOneExample.basedSphere`: the sphere at the basepoint of the diagram.
* `FloerTheory.GenusOneExample.vertex`: the vertex.

## Main results

* `FloerTheory.GenusOneExample.path_odd`: its path counts the free lens oddly.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric HeegaardFloer
open FurtherTheory

noncomputable section

namespace FloerTheory.GenusOneExample

/-- The unit sphere of `ℝ⁴` at the first basepoint of the waves. -/
def basedSphere : FloerAnalysis.BasedThreeManifold where
  carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  connectedSpace := isConnected_iff_connectedSpace.1 (isConnected_sphere
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) 0 zero_le_one)
  orientation := Manifold.sphereOrientation 3
  basepoint := TrefoilDiagram.embedding TrefoilDiagram.wPoint

/-- The nearly symmetric structures of the diagram are a neighbourhood free of spheres. -/
theorem isNeighbourhoodFor : FloerAnalysis.GenericPaths.IsNeighbourhoodFor analyticDiagram
    {F | IsNearlySymmetric (range ∘ analyticDiagram.lower) (range ∘ analyticDiagram.upper)
      analyticDiagram.marked analyticDiagram.nearDiagonal analyticDiagram.metric F} := by
  obtain ⟨J₀, hd, hJ₀⟩ := analyticDiagram.exists_isNearlySymmetric
  refine ⟨⟨univ, isOpen_univ, (inter_univ _).symm⟩,
    ⟨hd, ComplexStructurePath.isNearlySymmetricPathFor_smul_I hd.2.2.2.1 _⟩, ?_,
    FloerAnalysis.TorusSpheres.isSphereFree _ _ _ _⟩
  show ContractibleSpace ↥{F : EndomorphismField 𝓘(ℝ, Fin (analyticDiagram.genus + 1 - 1) → ℂ)
    analyticDiagram.SymProduct | IsNearlySymmetric (range ∘ analyticDiagram.lower)
      (range ∘ analyticDiagram.upper) analyticDiagram.marked analyticDiagram.nearDiagonal
      analyticDiagram.metric F}
  have := NearlySymmetricContractible.contractibleSpace hd.2.2.2.1 hd.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
  exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩ :
    {F : EndomorphismField 𝓘(ℝ, Fin (analyticDiagram.genus + 1 - 1) → ℂ)
      analyticDiagram.SymProduct | IsNearlySymmetric (range ∘ analyticDiagram.lower)
        (range ∘ analyticDiagram.upper) analyticDiagram.marked analyticDiagram.nearDiagonal
        analyticDiagram.metric F} =
      NearlySymmetricContractible.structures analyticDiagram.nearDiagonal
        analyticDiagram.metric)).contractibleSpace

/-- Some generic path counts the free lens oddly. -/
theorem exists_genericPath :
    ∃ J ∈ FloerAnalysis.GenericPaths analyticDiagram, TrefoilDiagram.IsOddPath J := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd : 0 < analyticDiagram.genus + 1 - 1 := Nat.one_pos
  let A := FloerAnalysis.AnalyticBridge.data analyticDiagram hd
  have hT : A.HoldsForGenericPath (FloerAnalysis.GenericPaths.IsTransverse
      SymmetricProductSpace.mk (range ∘ analyticDiagram.lower) (range ∘ analyticDiagram.upper)) :=
    FurtherTheory.FloerCount.holdsForGenericPath_regularDiscs A hp hp'
      (FloerAnalysis.TR.hasDiscIndex_of_smooth hp hp' (FurtherTheory.FloerCount.hasSmoothDiscs A))
      fun J hreg =>
        isTransverse_of_smoothDiscs (FurtherTheory.FloerCount.hasSmoothDiscs A) hp hp' J hreg
  have hb : TrefoilDiagram.wPoint ∈ connectedComponentIn
      (FloerAnalysis.offCurves (range ∘ TrefoilDiagram.lowerCurve)
        (range ∘ TrefoilDiagram.upperCurve)) TrefoilDiagram.wPoint :=
    mem_connectedComponentIn (TrefoilDiagram.mem_offCurves_of_mem_markedPoints (Or.inl rfl))
  have hP : analyticDiagram.HoldsForGenericPath fun J =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk analyticDiagram.nearDiagonal
          analyticDiagram.metric J ∧
        ∀ r ∈ Icc (0 : ℝ) 1, IsNearlySymmetric (range ∘ analyticDiagram.lower)
          (range ∘ analyticDiagram.upper) analyticDiagram.marked analyticDiagram.nearDiagonal
          analyticDiagram.metric (J r) :=
    ⟨univ, isOpen_univ, mem_univ _, univ, IsGδ.univ, dense_univ,
      fun J _ => ⟨J.2.1, fun r hr => (J.2.2 r hr).1⟩⟩
  obtain ⟨J, ⟨⟨hJ, hJU⟩, hJT⟩, -, hodd⟩ :=
    FloerAnalysis.AnalyticBridge.exists_of_holdsForGenericPath
      (FloerAnalysis.AnalyticBridge.holdsForGenericPath_and_data hd
        (FloerAnalysis.AnalyticBridge.holdsForGenericPath_and_data hd hP hT)
        (TrefoilDiagram.holdsForGenericPath_odd_lensClass hb A))
  exact ⟨J, ⟨hJ, ⟨_, isNeighbourhoodFor, hJU⟩, hJT⟩, hodd⟩

/-- The vertex on the two waves of a flavour and a structure. -/
def vertex (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier) :
    FloerAnalysis.FloerVertex basedSphere f s where
  diagram := analyticDiagram
  path := exists_genericPath.choose
  inclusion_basepoint := rfl
  isAdmissible := isAdmissibleFor f s
  mem_generic := exists_genericPath.choose_spec.1

/-- The path of the vertex counts the free lens oddly. -/
theorem path_odd (f : Flavour) (s : Manifold.VectorFieldClass (𝓡 3) basedSphere.carrier) :
    TrefoilDiagram.IsOddPath (vertex f s).path :=
  exists_genericPath.choose_spec.2

end FloerTheory.GenusOneExample
