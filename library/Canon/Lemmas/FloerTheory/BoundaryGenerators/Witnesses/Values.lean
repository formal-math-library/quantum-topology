/-
Null-homologous generators on genus one diagrams with discs in the symmetric product.
-/
import Canon.Lemmas.FloerTheory.BoundaryGenerators.HatComplex
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Models.FloerAnalysis.SineBigonDifferential
import Canon.Models.FloerAnalysis.SineBigonGrading
import Canon.Models.FloerAnalysis.SphereCircleFingerAdmissible
import Canon.Models.FloerAnalysis.SphereCircleFingerData

/-!
# Null-homologous generators on two diagrams of genus one

On the meridian and the sine wave in `Sym¹` of the torus `HeegaardFloer.IsBoundaryGenerator`
takes both values: with the basepoint in one bigon the other bigon makes its target a boundary
and its source no cycle, and on the admissible diagram of `S² × S¹`, with the basepoint off both
bigons, both generators are cycles that bound nothing.

## Main results

* `FloerTheory.BoundaryGenerators.isBoundaryGenerator_finishGenerator`.
* `FloerTheory.BoundaryGenerators.not_isBoundaryGenerator_startGenerator`.
* `FloerTheory.BoundaryGenerators.exists_admissible_cycle_not_isBoundaryGenerator`.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BoundaryGenerators

section Bigon

open SineBigon

/-- The hat differential with the basepoint in the lower bigon sends the source of the upper bigon
to its target and the target to zero. -/
theorem hatDifferential_lowerPoint :
    SineBigon.diagram.hatDifferential
        (complexStructurePath (SymmetricProductSpace SineBigon.diagram.Surface SineBigon.diagram.d))
        (Finsupp.single startGenerator 1) = Finsupp.single finishGenerator 1 ∧
      SineBigon.diagram.hatDifferential
        (complexStructurePath (SymmetricProductSpace SineBigon.diagram.Surface SineBigon.diagram.d))
        (Finsupp.single finishGenerator 1) = 0 := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ SineBigon.diagram.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ SineBigon.diagram.upper)) :=
    SineBigon.diagram.finite_generator
  have hzero : ∀ x y : Gen, crossingHeight x - crossingHeight y ≠ 1 →
      SineBigon.diagram.hatDifferential
        (complexStructurePath (SymmetricProductSpace SineBigon.diagram.Surface SineBigon.diagram.d))
        (Finsupp.single x 1) y = 0 := fun x y hne => by
    refine (HatDifferential.single_apply x y).trans ?_
    refine finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h => hne ?_
    exact ((isMaslovIndex_iff_height x y φ 1).1 h.1).symm
  refine ⟨Finsupp.ext fun y => ?_, Finsupp.ext fun y => ?_⟩
  · rcases eq_upperGen_or_eq_lowerGen y with rfl | rfl
    · refine (hzero upperGen upperGen (by simp)).trans (Finsupp.single_eq_of_ne ?_).symm
      exact upperGen_ne_lowerGen
    · exact hatDifferential_startGenerator_finishGenerator.trans Finsupp.single_eq_same.symm
  · refine hzero lowerGen y ?_
    rcases eq_upperGen_or_eq_lowerGen y with rfl | rfl <;> simp

/-- **A null-homologous generator in the symmetric product of a closed surface.**  With the
basepoint in the lower bigon the target of the upper bigon is a cycle and a boundary. -/
theorem isBoundaryGenerator_finishGenerator :
    IsBoundaryGenerator (range ∘ TorusSlopes.flat) (range ∘ wave 1) lowerPoint
      (complexStructurePath (SymmetricProductSpace AngleTorus 1)) finishGenerator := by
  have : Finite ↥(torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ wave 1)) :=
    SineBigon.diagram.finite_generator
  exact isBoundaryGenerator_of_hatFloerDifferential_eq _ _ _ _ hatDifferential_lowerPoint.1
    hatDifferential_lowerPoint.2

/-- Non-example: the source of that bigon is no cycle. -/
theorem not_isBoundaryGenerator_startGenerator :
    ¬ IsBoundaryGenerator (range ∘ TorusSlopes.flat) (range ∘ wave 1) lowerPoint
      (complexStructurePath (SymmetricProductSpace AngleTorus 1)) startGenerator := by
  have : Finite ↥(torus (range ∘ TorusSlopes.flat) ∩ torus (range ∘ wave 1)) :=
    SineBigon.diagram.finite_generator
  exact not_isBoundaryGenerator_of_hatFloerDifferential_ne _ _ _ _ fun h0 =>
    Finsupp.single_ne_zero.2 one_ne_zero (hatDifferential_lowerPoint.1.symm.trans h0)

end Bigon

section Admissible

open SphereCircleFinger
open Manifold3.SphereCircle
open HeegaardFloer.SphereCircleModel (Space)

attribute [local instance] SphereCircleModel.fact_finrank SphereCircleModel.chartedSpace
  SphereCircleModel.isManifold

/-- The point `(0, π)` of the torus lies over the point of angles `(π, π)`. -/
theorem inclusion_outerPoint : SphereCircleFinger.inclusion SineBigon.outerPoint = point π π := by
  simp only [SphereCircleFinger.inclusion, SineBigon.outerPoint, AngleTorus.mk, one_mul]
  rw [show (Circle.exp π)⁻¹ = half from half_inv]

/-- The point of angles `(π, π)` is off the circles and off both bigons. -/
theorem bigons_point_pi : point π π ∈ offCircles ∧ bigons (point π π) = 0 := by
  have hπ := Real.pi_pos
  refine ⟨point_mem_offCircles hπ.ne' (by rw [Real.sin_pi]; exact hπ.ne') (by linarith) le_rfl, ?_⟩
  rw [bigons_point (by linarith) le_rfl, Real.sin_pi, if_neg (by rintro ⟨h1, h2⟩; linarith),
    if_neg (by rintro ⟨h1, h2⟩; linarith)]

/-- The point `(0, π)` is a basepoint of the diagram. -/
theorem inclusion_outerPoint_mem : SphereCircleFinger.inclusion SineBigon.outerPoint ∈ (lower ∩ upper) \
    (Manifold3.circleSet lowerCircle ∪ Manifold3.circleSet upperCircle) :=
  inclusion_outerPoint ▸ bigons_point_pi.1

/-- The diagram of `S² × S¹` with the basepoint `(0, π)` is admissible. -/
theorem isAdmissible_diagram :
    (SphereCircleFinger.diagram inclusion_outerPoint_mem).IsAdmissible := by
  intro φ hφ hpos
  have hl : (fun i => SphereCircleFinger.inclusion ∘ lowerCurve i) = lowerCircle :=
    funext inclusion_comp_lowerCurve
  have hu : (fun i => SphereCircleFinger.inclusion ∘ upperCurve i) = upperCircle :=
    funext inclusion_comp_upperCurve
  change Manifold3.IsPeriodicDomain (lower ∩ upper)
    (Manifold3.circleSet fun i => SphereCircleFinger.inclusion ∘ lowerCurve i)
    (Manifold3.circleSet fun i => SphereCircleFinger.inclusion ∘ upperCurve i)
    {SphereCircleFinger.inclusion SineBigon.outerPoint} φ at hφ
  change ∀ y ∈ (lower ∩ upper) \ (Manifold3.circleSet (fun i => SphereCircleFinger.inclusion ∘ lowerCurve i) ∪
    Manifold3.circleSet fun i => SphereCircleFinger.inclusion ∘ upperCurve i), 0 ≤ φ y at hpos
  show ∀ y ∈ (lower ∩ upper) \ (Manifold3.circleSet (fun i => SphereCircleFinger.inclusion ∘ lowerCurve i) ∪
    Manifold3.circleSet fun i => SphereCircleFinger.inclusion ∘ upperCurve i), φ y = 0
  rw [hl, hu] at hφ hpos ⊢
  obtain ⟨a, m, h⟩ := exists_eq_of_isPeriodicDomain hφ
  have h0 := h _ bigons_point_pi.1
  rw [hφ.2.1 _ (inclusion_outerPoint.symm), bigons_point_pi.2] at h0
  have h1 := h _ bigons_bigonPoint.1
  have h2 := h _ bigons_lowPoint.1
  rw [bigons_bigonPoint.2] at h1
  rw [bigons_lowPoint.2] at h2
  have p1 := hpos _ bigons_bigonPoint.1
  have p2 := hpos _ bigons_lowPoint.1
  intro y hy
  rw [h y hy, show a = 0 by omega, show m = 0 by omega]
  ring

/-- Turning a curve by half a circle keeps its image. -/
theorem range_comp_lowerCurve : range ∘ lowerCurve = range ∘ TorusSlopes.flat :=
  funext fun k => (Equiv.mulRight half).surjective.range_comp (TorusSlopes.flat k)

/-- Turning a curve by half a circle keeps its image. -/
theorem range_comp_upperCurve : range ∘ upperCurve = range ∘ SineBigon.wave 1 :=
  funext fun k => (Equiv.mulRight half).surjective.range_comp (SineBigon.wave 1 k)

/-- With the basepoint off both bigons no generator is null-homologous and each is a cycle. -/
theorem cycle_and_not_isBoundaryGenerator {a b : Fin 1 → Set AngleTorus}
    (ha : a = range ∘ TorusSlopes.flat) (hb : b = range ∘ SineBigon.wave 1)
    (x : ↥(torus a ∩ torus b)) :
    levelDifferential (fun u v : ↥(torus a ∩ torus b) =>
        levelCount SymmetricProductSpace.mk a b SineBigon.outerPoint
          (complexStructurePath (SymmetricProductSpace AngleTorus 1)) u.1 v.1) Flavour.hat.levels
        (Finsupp.single (x, ⟨0, rfl⟩) 1) = 0 ∧
      ¬ IsBoundaryGenerator a b SineBigon.outerPoint
        (complexStructurePath (SymmetricProductSpace AngleTorus 1)) x := by
  subst ha hb
  exact cycle_and_not_isBoundaryGenerator_of_levelCount_eq_zero _ _ _ _
    SineBigon.levelCount_eq_zero x

/-- **The notion on an admissible diagram.**  The diagram of `S² × S¹` of genus one with two
crossings is admissible, the complex structure is one of its nearly symmetric paths, and there
every generator is a cycle of the hat complex that is not null-homologous; it has two, and the
two discs from one to the other cancel modulo two. -/
theorem exists_admissible_cycle_not_isBoundaryGenerator :
    ∃ D : AnalyticDiagram SphereCircleModel.orientation, D.IsAdmissible ∧ Nontrivial D.Generator ∧
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric
        (complexStructurePath D.SymProduct) ∧
      ∀ x : D.Generator,
        levelDifferential (fun u v : D.Generator => levelCount SymmetricProductSpace.mk
            (range ∘ D.lower) (range ∘ D.upper) D.basepoint (complexStructurePath D.SymProduct)
            u.1 v.1) Flavour.hat.levels (Finsupp.single (x, ⟨0, rfl⟩) 1) = 0 ∧
          ¬ IsBoundaryGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint
            (complexStructurePath D.SymProduct) x := by
  refine ⟨SphereCircleFinger.diagram inclusion_outerPoint_mem, isAdmissible_diagram, ?_, ?_,
    fun x => cycle_and_not_isBoundaryGenerator range_comp_lowerCurve range_comp_upperCurve x⟩
  · show Nontrivial ↥(torus (range ∘ lowerCurve) ∩ torus (range ∘ upperCurve))
    rw [range_comp_lowerCurve, range_comp_upperCurve]
    exact ⟨SineBigon.upperGen, SineBigon.lowerGen, SineBigon.upperGen_ne_lowerGen⟩
  · refine ComplexStructurePath.isNearlySymmetricPathFor_smul_I ?_ _
    rintro _ ⟨p, hp, rfl⟩
    exact absurd (fun a b _ => Fin.ext (Nat.le_antisymm (Nat.le_trans (Nat.le_of_lt_succ a.2) b.1.zero_le)
      (Nat.le_trans (Nat.le_of_lt_succ b.2) a.1.zero_le))) hp

end Admissible

end FloerTheory.BoundaryGenerators
