/-
The theorem on extra pairs of basepoints from the steps of its induction.
-/
import Canon.Lemmas.FloerAnalysis.BP.Proofs.NiceDoublyPointed
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.SmallUnknotSingly
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.NormalisedSphere
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BP.Proofs.ClassesJoin
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Diag.Proofs.RigidKnotDiagram

/-!
# Knot diagrams in the three-sphere

A knot in the three-sphere has a nice admissible doubly pointed diagram of genus at least two.
With the steps of the induction it starts the comparison of a diagram with several pairs of
basepoints with any doubly pointed one.

## Main results

* `FloerAnalysis.BP.exists_equivalent_tensor_vPower_of_steps`.
-/

open Set Relation
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.BP

open _root_.FloerAnalysis _root_.FloerAnalysis.BP
open FurtherProofs.RationalSurgery
open GridConcordance

/-- The unit sphere of four-space. -/
@[reducible] def ThreeSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Moves between admissible diagrams are moves. -/
theorem moves_of_areJoined {D D' : PointedDiagram} {z : Set D.Surface} {z' : Set D'.Surface}
    (h : D.AreJoinedByAdmissibleMoves z D' z') : ReflTransGen MoveStep ⟨D, z⟩ ⟨D', z'⟩ :=
  Relation.ReflTransGen.mono (fun _ _ hs => hs.1) _ _ h.2

/-- A diagram of a knot is a diagram of the manifold. -/
theorem isDiagramOf_of_isKnotDiagramOf {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {D : PointedDiagram} {z : Fin D.k → D.Surface}
    {K : Knot.Link (𝓡 3) M 1} (h : D.IsKnotDiagramOf o z K) : D.IsDiagramOf o :=
  let ⟨H₁, H₂, ι, hc, _⟩ := h
  ⟨H₁, H₂, ι, hc⟩

/-- The diagrams of the knot are in the class, and a diagram of the class with one basepoint is
joined by moves to every admissible doubly pointed diagram of the knot. -/
structure IsClassOfKnot (InClass : ∀ D : PointedDiagram, Set D.Surface → Prop)
    (K : Knot.Link (𝓡 3) ThreeSphere 1) : Prop where
  /-- The diagrams of the knot are in the class. -/
  of_isKnotDiagramOf : ∀ (D : PointedDiagram) (z : Fin D.k → D.Surface),
    D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K → InClass D (range z)
  /-- With one basepoint the diagrams of the class are joined to those of the knot. -/
  joined : ∀ (D : PointedDiagram) (z : Finset D.Surface), InClass D z → IsRigid D z → D.k = 1 →
    ∀ (D' : PointedDiagram) (z' : Fin D'.k → D'.Surface), D'.k = 1 →
      D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K → D'.IsAdmissible →
        ReflTransGen MoveStep ⟨D, (z : Set D.Surface)⟩ ⟨D', range z'⟩

/-- Any two admissible doubly pointed diagrams of one knot in the three-sphere are joined by
admissible moves. -/
def KnotsConnected : Prop :=
  ∀ (K : Knot.Link (𝓡 3) ThreeSphere 1) (D D' : PointedDiagram) (z : Fin D.k → D.Surface)
    (z' : Fin D'.k → D'.Surface), D.k = 1 → D'.k = 1 →
      D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K →
      D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K →
      D.IsAdmissible → D'.IsAdmissible → D.AreJoinedByAdmissibleMoves (range z) D' (range z')

/-- Any two generators of a diagram of a knot in the three-sphere are joined by classes. -/
theorem classesJoin_of_isKnotDiagramOf (K : Knot.Link (𝓡 3) ThreeSphere 1) {D : PointedDiagram}
    {z : Fin D.k → D.Surface} (h : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) :
    ClassesJoin D (Set.finite_range z).toFinset := by
  have : SimplyConnectedSpace ThreeSphere :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  refine classesJoin_of_isDiagramOf (isDiagramOf_of_isKnotDiagramOf h) fun p hp => ?_
  exact (Diag.isRigid_of_isKnotDiagramOf_sphere K D z h).notMem_circleSet hp

/-- **Adding pairs of basepoints, from the steps.** -/
theorem exists_equivalent_tensor_vPower_of_steps (I : MoveInputs) (hknots : KnotsConnected)
    (hdouble : DoublesNiceDiagrams)
    (K : Knot.Link (𝓡 3) ThreeSphere 1)
    {InClass : ∀ D : PointedDiagram, Set D.Surface → Prop} (hclass : IsClassOfKnot InClass K)
    (hred : ReducesPairs InClass)
    (D : PointedDiagram) (z : Fin D.k → D.Surface)
    (hK : D.IsKnotDiagramOf (Manifold.sphereOrientation 3) z K) (data : AnalyticData D)
    (D' : PointedDiagram) (hk' : D'.k = 1) (z' : Fin D'.k → D'.Surface)
    (hK' : D'.IsKnotDiagramOf (Manifold.sphereOrientation 3) z' K) (hD' : D'.IsAdmissible)
    (data' : AnalyticData D') :
    ∃ P P', data.HoldsForGenericPath P ∧ data'.HoldsForGenericPath P' ∧
      ∀ J J', P J → P' J' →
        (∃ C, IsHatComplex D J (Set.finite_range z).toFinset C) ∧
        (∃ C', IsHatComplex D' J' (Set.finite_range z').toFinset C' ∧
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) ∧
          ∀ e, e ≠ 0 → Subsingleton (degreeHomology C' e)) ∧
        ∀ C C', IsHatComplex D J (Set.finite_range z).toFinset C →
          IsHatComplex D' J' (Set.finite_range z').toFinset C' →
          Nonempty (degreeHomology C' 0 ≃ₗ[ZMod 2] ZMod 2) →
          ∃ m a : ℤ,
            C.Equivalent (shift (C'.tensor (vPower (D.k - 1))) m a) ∧
            (∀ e s : ℤ, Nonempty (associatedGradedHomology C (e + m) (s + a) ≃ₗ[ZMod 2]
              GradedModule.GradedTensor (ZMod 2)
                (fun p : ℤ × ℤ => associatedGradedHomology C' p.1 p.2)
                (fun p : ℤ × ℤ => HeegaardFloer.vSpacePower (fun _ : Fin 1 => D.k - 1) p.1
                  fun _ => (p.2 : ℚ)) (e, s))) ∧
            ∀ e : ℤ, Nonempty (degreeHomology C (e + m) ≃ₗ[ZMod 2]
              degreeHomology (vPower (D.k - 1)) e) := by
  have : ConnectedSpace ThreeSphere :=
    Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one)
  set o := Manifold.sphereOrientation 3
  have hjoins : ∀ (E : PointedDiagram) (x : Fin E.k → E.Surface),
      E.IsKnotDiagramOf (Manifold.sphereOrientation 3) x K →
        ClassesJoin E (Set.finite_range x).toFinset := fun E x hE =>
    classesJoin_of_isKnotDiagramOf K hE
  have hR := Diag.isRigid_of_isKnotDiagramOf_sphere K D z hK
  have hR' := Diag.isRigid_of_isKnotDiagramOf_sphere K D' z' hK'
  -- the doubly pointed diagram is joined to the Clifford diagram, the second points forgotten
  have hClifford : CliffordDiagram.diagram.IsDiagramOf o :=
    ⟨CliffordDiagram.lowerBody, CliffordDiagram.upperBody, CliffordDiagram.inclusion,
      CliffordDiagram.isComplexHeegaardDiagram⟩
  have hsingly := areJoinedByAdmissibleMoves_of_isDiagramOf o
    (fun L _ E E' y y' => hknots L E E' y y') D' CliffordDiagram.diagram hk' rfl
    (isDiagramOf_of_isKnotDiagramOf hK') hClifford hD' CliffordDiagram.isAdmissible_diagram
  obtain ⟨C₁, h0, hne, hform'⟩ :=
    exists_hasTensorForm_zero I hR'.isFiltered (hjoins D' z' hK') hsingly
  -- the nice diagram where the induction starts
  obtain ⟨G, y, hkG, hgG, hKG, hAG, -, hnG⟩ := exists_niceKnotDiagramOf o K
  have hRG := Diag.isRigid_of_isKnotDiagramOf_sphere K G y hKG
  have hformG : HasTensorForm ⟨G, (Set.finite_range y).toFinset⟩ C₁ 0 := by
    obtain ⟨y', hy', -, heq⟩ := exists_finset_of_moves I hRG
      (Q := ⟨D', range z'⟩)
      (by rw [Set.Finite.coe_toFinset]; exact moves_of_areJoined (hknots K G D' y z' hkG hk' hKG
        hK' hAG hD'))
    obtain rfl : y' = (Set.finite_range z').toFinset :=
      Finset.coe_injective (hy'.trans (Set.Finite.coe_toFinset _).symm)
    exact hform'.of_areEquivalent I h0 hne hRG.isFiltered (hjoins G y hKG) (hjoins D' z' hK')
      heq
  have hbase : ∀ (E : PointedDiagram) (x : Finset E.Surface), InClass E x → IsRigid E x →
      E.k = 1 → ReachesTensorForm ⟨E, (x : Set E.Surface)⟩ C₁ 0 := fun E x hc hE hkE =>
    ⟨⟨G, (Set.finite_range y).toFinset⟩,
      by rw [Set.Finite.coe_toFinset]; exact hclass.joined E x hc hE hkE G y hkG hKG hAG,
      by have := G.d_add_one; change 2 ≤ G.d; omega, hjoins G y hKG, hnG, hformG⟩
  have hk : 0 < D.k := by
    obtain ⟨H₁, H₂, ι, hc, -⟩ := hK
    exact hc.isPointed.basepoint_pos
  have hc : InClass D ((Set.finite_range z).toFinset : Set D.Surface) := by
    rw [Set.Finite.coe_toFinset]
    exact hclass.of_isKnotDiagramOf D z hK
  exact exists_equivalent_shift_tensor h0 hne
    ((reachesTensorForm_of_reduction I hdouble hred h0 hne hbase (D.k - 1) D _ hc hR
      (by omega)).hasTensorForm I h0 hne hR (hjoins D z hK)) hform' data data'

end FurtherProofs.RationalSurgery.FloerAnalysis.BP

end
