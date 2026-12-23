/-
Vertices of the product of the sphere and the circle with a class that has no generator.
-/
import Canon.FloerAnalysis.Naturality.Vertex
import Canon.Lemmas.FloerTheory.GenusOneExample.Transverse
import Canon.Lemmas.FloerTheory.SphereCircleClasses
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.FloerAnalysis.Naturality.TorusSphereFree
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedGenerators
import Canon.Lemmas.FloerAnalysis.TR.DiscIndex
import Canon.Lemmas.HeegaardFloer.NearlySymmetricContractible
import Canon.Models.FurtherTheory.FloerCount.Discs
import Canon.Models.FloerAnalysis.SineBigonClass
import Canon.Models.FloerAnalysis.SphereCircleFingerAdmissible
import Canon.Models.FloerAnalysis.SphereCircleFingerData

/-!
# Vertices of the product of the sphere and the circle

On the torus of the product of the sphere and the circle a meridian and an isotopic copy of it
meet twice.  A generic path of this diagram exists, so with the basepoint outside the bigons the
diagram gives a vertex for every flavour and the class of the frame, and for the hat flavour and
the class of the radial field.  The two generators are joined by a bigon, so they are of one
class, and one of these two classes has no generator.

## Main definitions

* `FloerTheory.SphereCircleVertex.based`: the manifold based at the outer basepoint.
* `FloerTheory.SphereCircleVertex.frameVertex`, `FloerTheory.SphereCircleVertex.radialVertex`: the
  two vertices.

## Main results

* `FloerTheory.SphereCircleVertex.exists_spinGenerators_eq_empty`: a vertex whose diagram has a
  generator and whose class has none.
* `FloerTheory.SphereCircleVertex.not_isAdmissibleFor_minus`: the diagram of the radial vertex is
  not admissible for the minus flavour.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric HeegaardFloer
open FloerAnalysis (SineBigon.single SineBigon.bigonClass)

noncomputable section

namespace FloerTheory.SphereCircleVertex

open HeegaardFloer.SphereCircleModel (Space frameClass radialClass)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The diagram with the basepoint outside the bigons. -/
def torusDiagram : AnalyticDiagram SphereCircleModel.orientation :=
  FloerAnalysis.SphereCircleFinger.diagram
    FloerAnalysis.SphereCircleFinger.inclusion_torusBasepoint_mem

/-- The product of the sphere and the circle at the outer basepoint. -/
def based : FloerAnalysis.BasedThreeManifold :=
  haveI := FloerTheory.SphereCircleClasses.connectedSpace
  { carrier := Space
    orientation := SphereCircleModel.orientation
    basepoint := FloerAnalysis.SphereCircleFinger.outerPoint }

/-- The nearly symmetric structures of the diagram are a neighbourhood free of spheres. -/
theorem isNeighbourhoodFor : FloerAnalysis.GenericPaths.IsNeighbourhoodFor torusDiagram
    {F | IsNearlySymmetric (range ∘ torusDiagram.lower) (range ∘ torusDiagram.upper)
      torusDiagram.marked torusDiagram.nearDiagonal torusDiagram.metric F} := by
  obtain ⟨J₀, hd, hJ₀⟩ := torusDiagram.exists_isNearlySymmetric
  refine ⟨⟨univ, isOpen_univ, (inter_univ _).symm⟩,
    ⟨hd, ComplexStructurePath.isNearlySymmetricPathFor_smul_I hd.2.2.2.1 _⟩, ?_,
    FloerAnalysis.TorusSpheres.isSphereFree _ _ _ _⟩
  show ContractibleSpace ↥{F : EndomorphismField 𝓘(ℝ, Fin (torusDiagram.genus + 1 - 1) → ℂ)
    torusDiagram.SymProduct | IsNearlySymmetric (range ∘ torusDiagram.lower)
      (range ∘ torusDiagram.upper) torusDiagram.marked torusDiagram.nearDiagonal
      torusDiagram.metric F}
  have := NearlySymmetricContractible.contractibleSpace hd.2.2.2.1 hd.2.2.2.2.2.2 ⟨J₀, hJ₀⟩
  exact (Homeomorph.setCongr (Set.ext fun F => ⟨fun h => h.2, fun h => ⟨hd, h⟩⟩ :
    {F : EndomorphismField 𝓘(ℝ, Fin (torusDiagram.genus + 1 - 1) → ℂ)
      torusDiagram.SymProduct | IsNearlySymmetric (range ∘ torusDiagram.lower)
        (range ∘ torusDiagram.upper) torusDiagram.marked torusDiagram.nearDiagonal
        torusDiagram.metric F} =
      NearlySymmetricContractible.structures torusDiagram.nearDiagonal
        torusDiagram.metric)).contractibleSpace

/-- The diagram has a generic path. -/
theorem genericPaths_nonempty : (FloerAnalysis.GenericPaths torusDiagram).Nonempty := by
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hd : 0 < torusDiagram.genus + 1 - 1 := Nat.one_pos
  let A := FloerAnalysis.AnalyticBridge.data torusDiagram hd
  have hT : A.HoldsForGenericPath (FloerAnalysis.GenericPaths.IsTransverse
      SymmetricProductSpace.mk (range ∘ torusDiagram.lower) (range ∘ torusDiagram.upper)) :=
    FurtherTheory.FloerCount.holdsForGenericPath_regularDiscs A hp hp'
      (FloerAnalysis.TR.hasDiscIndex_of_smooth hp hp' (FurtherTheory.FloerCount.hasSmoothDiscs A))
      fun J hreg => GenusOneExample.isTransverse_of_smoothDiscs
        (FurtherTheory.FloerCount.hasSmoothDiscs A) hp hp' J hreg
  have hP : torusDiagram.HoldsForGenericPath fun J =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk torusDiagram.nearDiagonal
          torusDiagram.metric J ∧
        ∀ r ∈ Icc (0 : ℝ) 1, IsNearlySymmetric (range ∘ torusDiagram.lower)
          (range ∘ torusDiagram.upper) torusDiagram.marked torusDiagram.nearDiagonal
          torusDiagram.metric (J r) :=
    ⟨univ, isOpen_univ, mem_univ _, univ, IsGδ.univ, dense_univ,
      fun J _ => ⟨J.2.1, fun r hr => (J.2.2 r hr).1⟩⟩
  obtain ⟨J, ⟨hJ, hJU⟩, hJT⟩ := FloerAnalysis.AnalyticBridge.exists_of_holdsForGenericPath
    (FloerAnalysis.AnalyticBridge.holdsForGenericPath_and_data hd hP hT)
  exact ⟨J, hJ, ⟨_, isNeighbourhoodFor, hJU⟩, hJT⟩

/-- The circles and the basepoint of the diagram in the manifold. -/
theorem torusDiagram_data :
    (fun i => torusDiagram.inclusion ∘ torusDiagram.lower i) =
        FloerAnalysis.SphereCircleFinger.lowerCircle ∧
      (fun i => torusDiagram.inclusion ∘ torusDiagram.upper i) =
        FloerAnalysis.SphereCircleFinger.upperCircle ∧
      torusDiagram.inclusion torusDiagram.basepoint =
        FloerAnalysis.SphereCircleFinger.outerPoint :=
  ⟨funext FloerAnalysis.SphereCircleFinger.inclusion_comp_lowerCurve,
    funext FloerAnalysis.SphereCircleFinger.inclusion_comp_upperCurve,
    FloerAnalysis.SphereCircleFinger.inclusion_torusBasepoint⟩

/-- It is admissible for every flavour and the class of the frame. -/
theorem isAdmissibleFor_frame (f : Flavour) : torusDiagram.IsAdmissibleFor f frameClass := by
  obtain ⟨h1, h2, h3⟩ := torusDiagram_data
  unfold AnalyticDiagram.IsAdmissibleFor
  rw [h1, h2, h3]
  exact ⟨fun _ => FloerAnalysis.SphereCircleFinger.isStronglyAdmissible_frame,
    fun _ => FloerAnalysis.SphereCircleFinger.isWeaklyAdmissible_frame⟩

/-- It is admissible for the hat flavour and the class of the radial field. -/
theorem isAdmissibleFor_radial : torusDiagram.IsAdmissibleFor Flavour.hat radialClass := by
  obtain ⟨h1, h2, h3⟩ := torusDiagram_data
  unfold AnalyticDiagram.IsAdmissibleFor
  rw [h1, h2, h3]
  have hat : (-1 : ℤ) ∉ Flavour.hat.levels := by
    change ¬ ((-1 : ℤ) = 0)
    norm_num
  refine ⟨fun h => absurd h hat, fun _ => ?_⟩
  exact FloerAnalysis.SphereCircleFinger.isWeaklyAdmissible_not_isStronglyAdmissible_radial.1

/-- The vertex of a flavour and the class of the frame. -/
def frameVertex (f : Flavour) : FloerAnalysis.FloerVertex based f frameClass where
  diagram := torusDiagram
  path := genericPaths_nonempty.choose
  inclusion_basepoint := FloerAnalysis.SphereCircleFinger.inclusion_torusBasepoint
  isAdmissible := isAdmissibleFor_frame f
  mem_generic := genericPaths_nonempty.choose_spec

/-- The vertex of the hat flavour and the class of the radial field. -/
def radialVertex : FloerAnalysis.FloerVertex based Flavour.hat radialClass where
  diagram := torusDiagram
  path := genericPaths_nonempty.choose
  inclusion_basepoint := FloerAnalysis.SphereCircleFinger.inclusion_torusBasepoint
  isAdmissible := isAdmissibleFor_radial
  mem_generic := genericPaths_nonempty.choose_spec

/-- The diagram of the radial vertex is not admissible for the minus flavour. -/
theorem not_isAdmissibleFor_minus :
    ¬ radialVertex.diagram.IsAdmissibleFor Flavour.minus radialClass := by
  intro h
  obtain ⟨h1, h2, h3⟩ := torusDiagram_data
  have hs := h.1 (show (-1 : ℤ) < 0 by norm_num)
  change IsStronglyAdmissible _ _ _ (fun i => torusDiagram.inclusion ∘ torusDiagram.lower i)
    (fun i => torusDiagram.inclusion ∘ torusDiagram.upper i)
    (torusDiagram.inclusion torusDiagram.basepoint) radialClass at hs
  rw [h1, h2, h3] at hs
  exact FloerAnalysis.SphereCircleFinger.isWeaklyAdmissible_not_isStronglyAdmissible_radial.2 hs

/-- The classes of the frame and of the radial field differ: they pair with the bigons to zero
and to two. -/
theorem frameClass_ne_radialClass : frameClass ≠ radialClass := by
  intro h
  have hφ : ∀ y ∈ FloerAnalysis.SphereCircleFinger.offCircles,
      FloerAnalysis.SphereCircleFinger.bigons y =
        0 + 1 * FloerAnalysis.SphereCircleFinger.bigons y := fun y _ => by ring
  have hf := FloerAnalysis.SphereCircleFinger.hasChernPairing_frame 0 1 hφ
  have hr := FloerAnalysis.SphereCircleFinger.hasChernPairing_radial 0 1 hφ
  rw [← h] at hr
  have := FloerAnalysis.SphereCircleFinger.hasChernPairing_unique
    FloerAnalysis.SphereCircleFinger.bigons_outerPoint.1 hf hr
  norm_num at this

/-- A generator is at the angle `0` or at the angle `π`. -/
theorem eq_start_or_eq_finish (x : torusDiagram.Generator) :
    x.1 = FloerAnalysis.SineBigon.startGenerator.1 ∨
      x.1 = FloerAnalysis.SineBigon.finishGenerator.1 := by
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  obtain ⟨π', e⟩ := (SymmetricProductSpace.mk_eq_mk_iff p q).1 (hpx.trans hqx.symm)
  have hpq : q (0 : Fin 1) = p (0 : Fin 1) :=
    (congrFun e _).trans (congrArg p (Subsingleton.elim (α := Fin 1) _ _))
  obtain ⟨u, hu⟩ := hp (0 : Fin 1)
  obtain ⟨v, hv⟩ := hq (0 : Fin 1)
  have hu' : FloerAnalysis.SineBigon.wave 1 0 (v * FloerAnalysis.SphereCircleFinger.half) =
      TorusSlopes.flat 0 (u * FloerAnalysis.SphereCircleFinger.half) :=
    hv.trans (hpq.trans hu.symm)
  have h := congrArg FloerAnalysis.SphereCircleFinger.inclusion hu'
  change (FloerAnalysis.SphereCircleFinger.inclusion ∘
      FloerAnalysis.SphereCircleFinger.upperCurve 0) v =
    (FloerAnalysis.SphereCircleFinger.inclusion ∘
      FloerAnalysis.SphereCircleFinger.lowerCurve 0) u at h
  rw [FloerAnalysis.SphereCircleFinger.inclusion_comp_lowerCurve,
    FloerAnalysis.SphereCircleFinger.inclusion_comp_upperCurve] at h
  obtain ⟨rfl, -, hu₁⟩ := FloerAnalysis.SphereCircleFinger.parameters_of_eq h.symm
  have hx : x.1 = SineBigon.single (TorusSlopes.flat 0
      (u * FloerAnalysis.SphereCircleFinger.half)) := by
    rw [← hpx]
    exact congrArg SymmetricProductSpace.mk
      (funext fun k => (congrArg p (Subsingleton.elim (α := Fin 1) k 0)).trans hu.symm)
  rcases hu₁ with rfl | rfl
  · left
    rw [hx, FloerAnalysis.SphereCircleFinger.half_mul_half]
    simp [FloerAnalysis.SineBigon.startGenerator, TorusSlopes.flat, AngleTorus.mk]
    rfl
  · right
    rw [hx, one_mul]
    rfl

/-- The tori of the diagram are those of the meridian and of the wave. -/
theorem torus_eq :
    (torus (range ∘ torusDiagram.lower) : Set (SymmetricProductSpace AngleTorus 1)) =
        torus (range ∘ TorusSlopes.flat) ∧
      (torus (range ∘ torusDiagram.upper) : Set (SymmetricProductSpace AngleTorus 1)) =
        torus (range ∘ FloerAnalysis.SineBigon.wave 1) := by
  constructor
  · exact congrArg torus (funext fun k =>
      (Equiv.mulRight FloerAnalysis.SphereCircleFinger.half).surjective.range_comp
        (TorusSlopes.flat k))
  · exact congrArg torus (funext fun k =>
      (Equiv.mulRight FloerAnalysis.SphereCircleFinger.half).surjective.range_comp
        (FloerAnalysis.SineBigon.wave 1 k))

/-- Classes of disks are carried over equal tori and equal ends. -/
theorem nonempty_whitneyClass_of_eq {X : Type*} [TopologicalSpace X] {A A' B B' : Set X}
    {a a' b b' : X} (hA : A = A') (hB : B = B') (ha : a = a') (hb : b = b')
    (h : WhitneyClass A' B' a' b') : Nonempty (WhitneyClass A B a b) := by
  subst hA hB ha hb
  exact ⟨h⟩

/-- Two generators of the diagram have the same classes. -/
theorem eq_of_mem_spinGenerators {x y : torusDiagram.Generator}
    {s t : Manifold.VectorFieldClass (𝓡 3) Space}
    (hx : x ∈ torusDiagram.spinGenerators s) (hy : y ∈ torusDiagram.spinGenerators t) : s = t := by
  have he := SphereCircleModel.isLocalFrameOn_frame
  have key : ∀ {a b : torusDiagram.Generator} {s t : Manifold.VectorFieldClass (𝓡 3) Space},
      a.1 = FloerAnalysis.SineBigon.startGenerator.1 →
      b.1 = FloerAnalysis.SineBigon.finishGenerator.1 →
      a ∈ torusDiagram.spinGenerators s → b ∈ torusDiagram.spinGenerators t → s = t := by
    intro a b s t ha hb has hbt
    obtain ⟨φ⟩ : Nonempty (WhitneyClass (torus (range ∘ torusDiagram.lower))
        (torus (range ∘ torusDiagram.upper)) (a : torusDiagram.SymProduct) b) :=
      nonempty_whitneyClass_of_eq torus_eq.1 torus_eq.2 ha hb SineBigon.bigonClass
    exact FloerAnalysis.SpinClass.eq_of_mem_spinGenerators he torusDiagram
      (FloerAnalysis.SpinClass.mem_spinGenerators_of_whitneyClass torusDiagram he has φ) hbt
  rcases eq_start_or_eq_finish x with hx' | hx' <;> rcases eq_start_or_eq_finish y with hy' | hy'
  · obtain rfl : x = y := Subtype.ext (hx'.trans hy'.symm)
    exact FloerAnalysis.SpinClass.eq_of_mem_spinGenerators he torusDiagram hx hy
  · exact key hx' hy' hx hy
  · exact (key hy' hx' hy hx).symm
  · obtain rfl : x = y := Subtype.ext (hx'.trans hy'.symm)
    exact FloerAnalysis.SpinClass.eq_of_mem_spinGenerators he torusDiagram hx hy

/-- The diagram has a generator. -/
theorem nonempty_generator : Nonempty torusDiagram.Generator := by
  refine ⟨⟨FloerAnalysis.SineBigon.startGenerator.1, ?_⟩⟩
  exact ⟨(Set.ext_iff.1 torus_eq.1 _).2 FloerAnalysis.SineBigon.startGenerator.2.1,
    (Set.ext_iff.1 torus_eq.2 _).2 FloerAnalysis.SineBigon.startGenerator.2.2⟩

/-- The class of the frame or that of the radial field has no generator. -/
theorem spinGenerators_frame_or_radial_eq_empty :
    torusDiagram.spinGenerators frameClass = ∅ ∨ torusDiagram.spinGenerators radialClass = ∅ := by
  by_contra h
  push Not at h
  obtain ⟨⟨x, hx⟩, y, hy⟩ := h
  exact frameClass_ne_radialClass (eq_of_mem_spinGenerators hx hy)

/-- **A class without generators at a vertex with one.**  For the hat flavour some vertex of the
based manifold has a diagram with a generator and a class with none. -/
theorem exists_spinGenerators_eq_empty :
    ∃ (s : based.SpinClass) (n : FloerAnalysis.FloerVertex based Flavour.hat s),
      Nonempty n.diagram.Generator ∧ n.diagram.spinGenerators s = ∅ := by
  rcases spinGenerators_frame_or_radial_eq_empty with h | h
  · exact ⟨_, frameVertex _, nonempty_generator, h⟩
  · exact ⟨_, radialVertex, nonempty_generator, h⟩

end FloerTheory.SphereCircleVertex

end
