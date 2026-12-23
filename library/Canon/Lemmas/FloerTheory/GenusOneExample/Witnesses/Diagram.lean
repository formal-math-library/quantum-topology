/-
The two waves as a diagram of the three-sphere with analytic data, and its Spin^c generators.
-/
import Canon.HeegaardFloer.Invariance
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.TwistedField
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.HeegaardFloer.TorusSphereMaps
import Canon.Models.FurtherTheory.TrefoilDiagram.Count

/-!
# The diagram of the three-sphere with three generators

The two waves on the Clifford torus with the first basepoint are a diagram of genus one of the
three-sphere with three generators.  Every periodic domain is zero, so it is admissible for every
flavour, and by the compatible field every generator has the one `Spin^c` structure of the sphere.

## Main definitions

* `FloerTheory.GenusOneExample.analyticDiagram`: the diagram with analytic data.

## Main results

* `FloerTheory.GenusOneExample.periodicDomain_eq_zero`: every periodic domain is zero.
* `FloerTheory.GenusOneExample.isAdmissibleFor`: it is admissible for every flavour.
* `FloerTheory.GenusOneExample.spinGenerators_eq_univ`: all three generators are of the structure.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric HeegaardFloer
open FurtherTheory

noncomputable section

namespace FloerTheory.GenusOneExample

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The analytic data with the three marked points. -/
def analyticData : FloerAnalysis.AnalyticData TrefoilDiagram.diagram :=
  TrefoilDiagram.exists_analyticData.choose

/-- The marked points of the data. -/
theorem analyticData_marked : analyticData.marked = TrefoilDiagram.markedPoints :=
  TrefoilDiagram.exists_analyticData.choose_spec

/-- The two waves and the first basepoint as a diagram with analytic data of the three-sphere. -/
@[simps -isSimp]
def analyticDiagram : AnalyticDiagram (Manifold.sphereOrientation 3) where
  genus := 1
  lowerBody := solidTorusLe
  upperBody := solidTorusGe
  Surface := AngleTorus
  nonemptySurface := ⟨AngleTorus.mk 1 1⟩
  inclusion := TrefoilDiagram.embedding
  lower := TrefoilDiagram.lowerCurve
  upper := TrefoilDiagram.upperCurve
  basepoint := TrefoilDiagram.wPoint
  isDiagram := by
    have h := TrefoilDiagram.isComplexHeegaardDiagram
    rwa [show (![TrefoilDiagram.embedding TrefoilDiagram.wPoint] : Fin 1 → S3) =
      fun _ => TrefoilDiagram.embedding TrefoilDiagram.wPoint from
      funext fun i => by fin_cases i; rfl] at h
  sphere_eq_const u v hu hv huv _ := TorusSphereMaps.sphere_eq_const hu hv huv
  marked := analyticData.marked
  nearDiagonal := analyticData.nearDiagonal
  metric := analyticData.metric
  exists_isNearlySymmetric := analyticData.exists_isNearlySymmetric
  meetsEveryRegion := analyticData.meetsEveryRegion
  basepoint_mem_marked := analyticData.w_mem 0
  disjoint_closure := analyticData.disjoint_closure

/-- The three generators. -/
def generator (i : Fin 3) : analyticDiagram.Generator := TrefoilDiagram.gen i

/-- They are all the generators. -/
theorem generator_bijective : Function.Bijective generator := TrefoilDiagram.gen_bijective

/-- All fields without zeros of the sphere have one class, so every generator has it. -/
theorem spinGenerators_eq_univ
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    analyticDiagram.spinGenerators s = univ := by
  have : CompactSpace S3 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨t, ht⟩ := FloerAnalysis.SpinClass.exists_mem_spinGenerators
    (D := analyticDiagram) isCompatibleField x
  rwa [FloerAnalysis.SphereVectorField.subsingleton_vectorFieldClass.elim s t]

/-- Every periodic domain that vanishes at the basepoint is zero: shifted by a constant it is the
domain of a disc from a generator to itself. -/
theorem periodicDomain_eq_zero {φ : S3 → ℤ}
    (h : Manifold3.IsPeriodicDomain (analyticDiagram.lowerBody ∩ analyticDiagram.upperBody)
      (Manifold3.circleSet fun i => analyticDiagram.inclusion ∘ analyticDiagram.lower i)
      (Manifold3.circleSet fun i => analyticDiagram.inclusion ∘ analyticDiagram.upper i)
      {analyticDiagram.inclusion analyticDiagram.basepoint} φ) {y : S3}
    (hy : y ∈ (analyticDiagram.lowerBody ∩ analyticDiagram.upperBody) \
      (Manifold3.circleSet (fun i => analyticDiagram.inclusion ∘ analyticDiagram.lower i) ∪
        Manifold3.circleSet fun i => analyticDiagram.inclusion ∘ analyticDiagram.upper i)) :
    φ y = 0 := by
  have hsc := analyticDiagram.isDiagram.complexStructure
  rw [← hsc.range_eq, ← image_univ, ← image_singleton, Manifold3.circleSet_comp,
    Manifold3.circleSet_comp] at h
  rw [← hsc.range_eq, Manifold3.circleSet_comp, Manifold3.circleSet_comp] at hy
  obtain ⟨⟨q, rfl⟩, hq⟩ := hy
  have hper := Manifold3.IsPeriodicDomain.comp hsc.isEmbedding h
  obtain ⟨ψ, c, hf⟩ := FloerAnalysis.PointedDiagram.exists_isDomain_add_of_isPeriodicDomain
    (D := TrefoilDiagram.diagram) (x := (TrefoilDiagram.gen 1).1) rfl
    (TrefoilDiagram.gen 1).2 hper
  have hzero : ∀ p ∈ FloerAnalysis.offCurves (range ∘ TrefoilDiagram.lowerCurve)
      (range ∘ TrefoilDiagram.upperCurve), φ (TrefoilDiagram.embedding p) + c = 0 :=
    fun p hp => TrefoilDiagram.domain_eq_zero hf rfl hp
  have hw := hzero _ (TrefoilDiagram.mem_offCurves_of_mem_markedPoints (Or.inl rfl))
  have hb : φ (TrefoilDiagram.embedding TrefoilDiagram.wPoint) = 0 := hper.2.1 _ rfl
  have hq' := hzero q fun h' => hq (h'.imp (mem_image_of_mem _) (mem_image_of_mem _))
  change φ (TrefoilDiagram.embedding q) = 0
  omega

/-- The diagram is admissible for every flavour and every structure. -/
theorem isAdmissibleFor (f : Flavour)
    (s : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    analyticDiagram.IsAdmissibleFor f s :=
  ⟨fun _ _ hφ ⟨_, hy, hne⟩ => absurd (periodicDomain_eq_zero hφ hy) hne,
    fun _ _ hφ ⟨_, hy, hne⟩ => absurd (periodicDomain_eq_zero hφ hy) hne⟩

end FloerTheory.GenusOneExample
