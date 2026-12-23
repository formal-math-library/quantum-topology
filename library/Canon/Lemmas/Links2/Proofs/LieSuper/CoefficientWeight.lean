import Canon.Lemmas.LieSuper.MercedesWeight
import Canon.Lemmas.LieSuper.Supertrace
import Canon.Lemmas.Links2.Proofs.Jacobi.Sites
import Canon.Lemmas.Links2.Proofs.LieSuper.EnvelopingLift
import Canon.Lemmas.Links2.Proofs.LieSuper.JacobiTensor
import Canon.Other.Proofs.Lemmas.FiniteType.LieWeight.Coefficient

/-!
# Coefficients of a representation on closed diagrams

For a representation `ρ` of a metrised Lie superalgebra on `V` and a linear form `φ` on the
endomorphisms of `V` the proofs have the functional `Canon.FiniteType.coefficientWeight` on the
closed diagrams on a circle.  It is the official universal weight system, followed by the action of
the universal enveloping superalgebra on `V` and by `φ`.  For the supertrace this is the official
weight system of the representation.

## Main statements

* `Published2.Links.CoefficientWeight.coefficientWeight_eq`: the functional of any form `φ`.
* `Published2.Links.CoefficientWeight.coefficientWeight_supertrace`: the case of the supertrace.
-/

noncomputable section

namespace Published2.Links.CoefficientWeight

open _root_.Jacobi _root_.Jacobi.TangleDiagram Canon.FiniteType Links.Jacobi

section Numbering

variable {T : TangleDiagram Unit} {D : Canon.FiniteType.JacobiDiagram Skeleton.circle Empty}
  {v : T.V ≃ Fin D.numVertices} {l : T.L ≃ Tip D}
  (hl : (T.legs ()).map l = List.ofFn fun p => D.pointsEquiv p)

include hl

/-- The official closed diagram has as many legs as the diagram of the proofs has points. -/
theorem length_legs : (T.legs ()).length = D.numPoints (.inl 0) := by
  simpa using congrArg List.length hl

/-- The legs along the Wilson loop are the points along the circle. -/
theorem leg_legIndex_symm (i : Fin (T.legs ()).length) :
    l (T.legIndex.symm i) = D.pointsEquiv (finCongr (length_legs hl) i) := by
  have h := List.getElem_of_eq hl (i := i) (by simp)
  rw [List.getElem_map, List.getElem_ofFn] at h
  exact h

/-- The diagram of the proofs with its points numbered along the circle is the official diagram with
its legs numbered along the Wilson loop. -/
theorem numbered_eq (hv : ∀ a, D.mate (halfEdgeEquiv v l a) = halfEdgeEquiv v l (T.graph.pair a)) :
    JacobiTensor.numbered D D.pointsEquiv =
      T.graph.map (halfEdgeEquiv v (T.legIndex.trans (finCongr (length_legs hl)))) := by
  have key : ∀ x, ((Equiv.refl _).sumCongr D.pointsEquiv) (halfEdgeEquiv v
      (T.legIndex.trans (finCongr (length_legs hl))) x) = halfEdgeEquiv v l x := by
    rintro (x | j)
    · rfl
    · obtain ⟨i, rfl⟩ := T.legIndex.symm.surjective j
      refine congrArg Sum.inr ?_
      rw [leg_legIndex_symm hl]
      simp
  refine Jacobi.Diagram.ext fun x => ?_
  obtain ⟨x, rfl⟩ := (halfEdgeEquiv v
    (T.legIndex.trans (finCongr (length_legs hl)))).surjective x
  rw [Jacobi.Diagram.map_pair_apply]
  refine (((Equiv.refl _).sumCongr D.pointsEquiv).symm_apply_eq).2 ?_
  rw [key]
  exact (congrArg D.mate (key x)).trans (hv x)

end Numbering

variable {K L V : Type*} [Field K] [AddCommGroup L] [Module K L]
  {g : Canon.FiniteType.LieSuperalgebra K L} {B : LinearMap.BilinForm K L}
  [AddCommGroup V] [Module K V] {G : SuperGrading K V} (ρ : g.Representation G)

/-- The action of the official universal enveloping superalgebra on a representation. -/
def envelopingAction :
    LieSuper.UniversalEnveloping (SuperLie.toOfficial g) →ₐ[K] Module.End K V :=
  LieSuper.envelopingLift (SuperLie.toOfficial g) ρ.toLinearMap fun _ _ x y hx hy =>
    ρ.map_bracket x hx y hy

/-- The enveloping superalgebra acts through the representation. -/
theorem envelopingAction_ι (x : L) :
    envelopingAction ρ (LieSuper.UniversalEnveloping.ι _ x) = ρ.toLinearMap x :=
  SuperLie.officialLift_ι _ _ _ x

/-- The action of the tensor of a closed diagram, in a homogeneous basis and with any name for the
number of the legs. -/
theorem sum_eq_apply_envelopingValue {I : Type*} [Fintype I] [DecidableEq I]
    (b : (SuperLie.toOfficial g).HomogeneousBasis I) (φ : Module.End K V →ₗ[K] K)
    {T : TangleDiagram Unit} {n k : ℕ} (v : T.V ≃ Fin n) (hk : (T.legs ()).length = k) :
    ∑ a : Fin k → I, (SuperLie.toOfficial g).tensorCoeff B b
      (T.graph.map (halfEdgeEquiv v (T.legIndex.trans (finCongr hk)))) a *
        ρ.coefficientForm φ k (b.basis ∘ a) =
      φ (envelopingAction ρ ((SuperLie.toOfficial g).envelopingValue B b
        (T.graph.map (halfEdgeEquiv v T.legIndex)))) := by
  subst hk
  rw [LieSuperalgebraB.algHom_envelopingValue, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_smul, smul_eq_mul]
  simp only [envelopingAction_ι]
  rfl

variable [FiniteDimensional K L] [CharZero K] [Invertible (2 : K)] (hB : g.IsMetric B)

/-- **Coefficients on closed diagrams**: the functional of the proofs for a linear form `φ` on the
endomorphisms of a representation is the official universal weight system, followed by the action
on the representation and by `φ`. -/
theorem coefficientWeight_eq (φ : Module.End K V →ₗ[K] K)
    (x : ClosedJacobiSpace K Skeleton.circle) :
    coefficientWeight hB ρ φ x = φ (envelopingAction ρ
      ((SuperLie.toOfficial g).closedUniversalWeightSystem B (closedSpaceEquiv K x))) := by
  suffices h : coefficientWeight hB ρ φ = φ ∘ₗ (envelopingAction ρ).toLinearMap ∘ₗ
      (SuperLie.toOfficial g).closedUniversalWeightSystem B ∘ₗ
        (closedSpaceEquiv K).toLinearMap from LinearMap.congr_fun h x
  refine JacobiModule.linearMap_ext fun D h => ?_
  obtain ⟨T, ⟨m⟩⟩ := exists_matching_embedSites circleSites D h
  let b := (SuperLie.toOfficial g).finiteHomogeneousBasis
  let v : T.V ≃ Fin D.numVertices := m.vertex
  let l : T.L ≃ Tip D := m.leg
  have hl : (T.legs ()).map l = List.ofFn fun p => D.pointsEquiv p := m.point (.inl 0)
  have hv : ∀ a, D.mate (halfEdgeEquiv v l a) = halfEdgeEquiv v l (T.graph.pair a) := m.mate_apply
  have e := sum_eq_apply_envelopingValue (B := B) ρ b φ v (length_legs hl)
  rw [← numbered_eq hl hv, ← JacobiTensor.lieValue_eq_sum D D.pointsEquiv hB b] at e
  refine (coefficientWeight_mk hB ρ φ D h).trans (e.trans ?_)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, AlgHom.toLinearMap_apply]
  rw [closedSpaceEquiv_mk K m h, LieSuperalgebraB.closedUniversalWeightSystem_eq_envelopingValue
    (SuperLie.isMetric_iff.1 hB) b T v]

section Supertrace

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ε : κ → ZMod 2} {u : Module.Basis κ K V}

/-- The matrices of a representation in a basis. -/
def matrixMap (u : Module.Basis κ K V) : L →ₗ[K] Matrix κ κ K :=
  (LinearMap.toMatrix u u).toLinearMap ∘ₗ ρ.toLinearMap

omit [FiniteDimensional K L] [CharZero K] [Invertible (2 : K)] in
/-- The matrices in a homogeneous basis are an official representation. -/
theorem isRepresentation_matrixMap (hu : ∀ i, u i ∈ G.part (ε i)) :
    (SuperLie.toOfficial g).IsRepresentation ε (matrixMap ρ u) := by
  refine ⟨fun i x hx a b hab => ?_, fun i j x y hx hy => ?_⟩
  · have key : ∀ a b i : ZMod 2, a = b + i → a + b = i := by decide
    exact (LinearMap.toMatrix_apply ..).trans (IsHomogeneousBasis.repr_eq_zero hu
      (ρ.map_mem x hx _ _ (hu b)) fun h => hab (key _ _ _ h))
  · have h := congrArg (LinearMap.toMatrix u u) (ρ.map_bracket x hx y hy)
    rwa [map_sub, map_smul, LinearMap.toMatrix_mul, LinearMap.toMatrix_mul] at h

/-- For the supertrace the functional of the proofs is the official weight system of the
representation, written in matrices. -/
theorem coefficientWeight_supertrace [FiniteDimensional K V] (hu : ∀ i, u i ∈ G.part (ε i))
    (x : ClosedJacobiSpace K Skeleton.circle) :
    coefficientWeight hB ρ G.supertrace x =
      (SuperLie.toOfficial g).weightSystem K B ε (matrixMap ρ u) (closedSpaceEquiv K x) := by
  have hr := isRepresentation_matrixMap (u := u) ρ hu
  have h : (LinearMap.toMatrixAlgEquiv u).toAlgHom.comp (envelopingAction ρ) =
      hr.envelopingMap := by
    refine LieSuper.UniversalEnveloping.hom_ext (LinearMap.ext fun x => ?_)
    refine Eq.trans ?_ (LieSuperalgebraB.envelopingMap_ι hr x).symm
    exact congrArg (LinearMap.toMatrixAlgEquiv u) (envelopingAction_ι ρ x)
  rw [coefficientWeight_eq]
  suffices e : G.supertrace ∘ₗ (envelopingAction ρ).toLinearMap ∘ₗ
      (SuperLie.toOfficial g).closedUniversalWeightSystem B =
        (SuperLie.toOfficial g).weightSystem K B ε (matrixMap ρ u) from LinearMap.congr_fun e _
  refine TangleSpace.hom_ext fun T => ?_
  rw [LieSuperalgebraB.weightSystem_of_eq_supertrace K hr T, ← h]
  exact LieSuper.supertrace_eq_matrix_supertrace G.part G.isCompl u ε hu _

end Supertrace

end Published2.Links.CoefficientWeight
