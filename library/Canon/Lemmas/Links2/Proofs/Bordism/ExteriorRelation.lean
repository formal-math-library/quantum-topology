/-
The relation of the exterior of tubes in a bordism, in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.Bordism.Lagrangian
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.PresentedTubes
import Canon.Published2.Bordism.ExteriorRelation

/-!
# The relation of the exterior of a framed link

For disjoint open tubes inside a bordism of surfaces, the proofs form the relation
`Canon.Bordism.exteriorRelation` between the values of a class on the meridians and longitudes of
the tubes and its restriction to the outgoing end.  It is the official relation
`Published2.Bordism.exteriorRelation` of the closed solid tori inside the tubes.

## Main results

* `AlgebraicTopology.otherRealCohomologyEquiv_loopCycleClass`: the value of a first real cohomology
  class on a loop is the same in the proofs and officially.
* `Published2.Links.Bordism.mem_exteriorRelation_iff`: the two relations agree.
-/

open AlgebraicTopology Metric Set Topology

noncomputable section

/-- The value of a first real cohomology class on a loop is the same in the proofs and
officially. -/
theorem AlgebraicTopology.otherRealCohomologyEquiv_loopCycleClass {X : Type} [TopologicalSpace X]
    {x : X} (p : Path x x) (c : singularCohomologyB ℝ X ℝ 1) :
    otherRealCohomologyEquiv X c (Canon.loopCycleClass p) =
      singularCohomologyB.evalLoop ℝ ℝ p c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rw [otherRealCohomologyEquiv_mk, singularCohomologyB.evalLoop_mk]
  refine (cocycleHom_cycleClass φ _).trans ((Canon.evalChain_toChain _ _).trans ?_)
  refine congrArg φ.1 (SingularSimplex.ext_toMap fun s => ?_)
  rw [SingularSimplex.toMap_ofMap, SingularSimplex.toMap_ofPath]
  rfl

namespace Published2.Links.Bordism

variable {X Y : Canon.ClosedOrientedManifold 2} {ι : Type*} (W : Canon.Bordism X Y)
  {τ : ι → Circle × ℂ → W.carrier}

/-- The closed solid tori inside open tubes in a bordism of the proofs, as solid tori in the
official bordism. -/
def closedTubes (τ : ι → Circle × ℂ → W.carrier) (i : ι) (p : Circle × closedBall (0 : ℂ) 1) :
    (official W).carrier :=
  officialPoint W (τ i (p.1, (p.2 : ℂ)))

/-- Disjoint open tubes contain a disjoint family of closed solid tori. -/
theorem isDisjointFamily_closedTubes (hτ : Canon.IsEmbeddedTubeFamily τ) :
    Published2.SolidTori.IsDisjointFamily (closedTubes W τ) where
  isEmbedding i := (officialDiffeomorph W).toHomeomorph.isEmbedding.comp
    ((hτ.isOpenEmbedding i).isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal))
  disjoint _ _ hij := disjoint_left.2 fun _ ⟨_, hp⟩ ⟨_, hq⟩ => disjoint_left.1 (hτ.disjoint hij)
    ⟨_, rfl⟩ ⟨_, (officialPoint W).injective (hq.trans hp.symm)⟩

/-- The outgoing end does not meet the cores of tubes inside the bordism. -/
theorem outEnd_mem_coresComplement
    (hint : ∀ i, range (τ i) ⊆ (Canon.collarModel 2).interior W.carrier) (y : Y.carrier) :
    (official W).outEnd y ∈ Published2.SolidTori.coresComplement (closedTubes W τ) := by
  have h := W.outCollar_zero_mem_coresExterior hint y
  rw [← BordismB.halfLineMk_zero] at h
  exact h

variable {W}

/-- The official meridian of a closed solid torus has the class of the meridian of its tube. -/
theorem loopCycleClass_meridian (hτ : Canon.IsEmbeddedTubeFamily τ) (i : ι) :
    Canon.loopCycleClass
        (Published2.SolidTori.meridian (isDisjointFamily_closedTubes W hτ) i 1).circleLoop =
      hτ.meridianClass i := by
  refine Eq.trans ?_ (Canon.singularHomologyMap_loopCycleClass (hτ.torus i) _).symm
  refine Canon.loopCycleClass_congr fun t => Subtype.ext ?_
  refine Eq.trans ?_ (hτ.coe_torus_straightLoop_zero i t).symm
  show τ i (1, (Circle.exp (2 * Real.pi * t) : ℂ)) = _
  rw [AddCircle.toCircle_apply_mk, div_one]

/-- The official longitude of a closed solid torus has the class of the longitude of its tube. -/
theorem loopCycleClass_longitude (hτ : Canon.IsEmbeddedTubeFamily τ) (i : ι) :
    Canon.loopCycleClass
        (Published2.SolidTori.longitude (isDisjointFamily_closedTubes W hτ) i 1).circleLoop =
      hτ.longitudeClass i := by
  refine Eq.trans ?_ (Canon.singularHomologyMap_loopCycleClass (hτ.torus i) _).symm
  refine Canon.loopCycleClass_congr fun t => Subtype.ext ?_
  show τ i (Circle.exp (2 * Real.pi * t), ((1 : Circle) : ℂ)) = τ i (AddCircle.toCircle
    ((((t : ℝ) * ((Pi.single 1 1 : Fin 2 → ℤ) 1 : ℤ) : ℝ)) : UnitAddCircle), (AddCircle.toCircle
    ((((t : ℝ) * ((Pi.single 1 1 : Fin 2 → ℤ) 0 : ℤ) : ℝ)) : UnitAddCircle) : ℂ))
  simp [AddCircle.toCircle_apply_mk]

/-- The values of a class on the meridians and longitudes of tubes are its values on the official
meridians and longitudes of the closed solid tori. -/
theorem values_otherRealCohomologyEquiv (hτ : Canon.IsEmbeddedTubeFamily τ)
    (c : singularCohomologyB ℝ (Published2.SolidTori.coresComplement (closedTubes W τ)) ℝ 1) :
    hτ.values (otherRealCohomologyEquiv
        (Published2.SolidTori.coresComplement (closedTubes W τ)) c) =
      (fun i => singularCohomologyB.evalLoop ℝ ℝ
        (Published2.SolidTori.meridian (isDisjointFamily_closedTubes W hτ) i 1).circleLoop c,
      fun i => singularCohomologyB.evalLoop ℝ ℝ
        (Published2.SolidTori.longitude (isDisjointFamily_closedTubes W hτ) i 1).circleLoop c) :=
  Prod.ext
    (funext fun i => (congrArg (otherRealCohomologyEquiv
      (Published2.SolidTori.coresComplement (closedTubes W τ)) c)
        (loopCycleClass_meridian hτ i).symm).trans (otherRealCohomologyEquiv_loopCycleClass _ c))
    (funext fun i => (congrArg (otherRealCohomologyEquiv
      (Published2.SolidTori.coresComplement (closedTubes W τ)) c)
        (loopCycleClass_longitude hτ i).symm).trans (otherRealCohomologyEquiv_loopCycleClass _ c))

/-- **The relation of the exterior of a framed link.**  For disjoint open tubes inside a bordism of
surfaces, values on the meridians and longitudes and a class of the outgoing end are related in the
proofs exactly when they are related officially, for the closed solid tori inside the tubes. -/
theorem mem_exteriorRelation_iff (hτ : Canon.IsEmbeddedTubeFamily τ)
    (hint : ∀ i, range (τ i) ⊆ (Canon.collarModel 2).interior W.carrier)
    (a : ι → ℝ × ℝ) (b : singularCohomologyB ℝ Y.carrier ℝ 1) :
    ((fun i => (a i).1, fun i => (a i).2), otherRealCohomologyEquiv Y.carrier b) ∈
        W.exteriorRelation hτ hint ↔
      (a, b) ∈ Published2.Bordism.exteriorRelation (isDisjointFamily_closedTubes W hτ)
        (outEnd_mem_coresComplement W hint) := by
  have hout : W.outExteriorInclusion hint =
      (⟨fun y => ⟨(official W).outEnd y, outEnd_mem_coresComplement W hint y⟩,
        (official W).outEnd.continuous.subtype_mk _⟩ :
        C(Y.carrier, Published2.SolidTori.coresComplement (closedTubes W τ))) := by
    refine ContinuousMap.ext fun y => Subtype.ext ?_
    show W.outCollar (y, 0) = W.outCollar (y, Manifold.halfLineMk 0)
    rw [BordismB.halfLineMk_zero]
  rw [Canon.Bordism.mem_exteriorRelation, hout]
  refine ((otherRealCohomologyEquiv (Published2.SolidTori.coresComplement
    (closedTubes W τ))).surjective.exists (p := fun u => hτ.values u = _ ∧
      Canon.RealFirstCohomology.map _ u = _)).trans (exists_congr fun c => ?_)
  rw [values_otherRealCohomologyEquiv, ← otherRealCohomologyEquiv_map]
  simp only [EmbeddingLike.apply_eq_iff_eq, Prod.ext_iff, funext_iff, forall_and]
  rfl

end Published2.Links.Bordism

end
