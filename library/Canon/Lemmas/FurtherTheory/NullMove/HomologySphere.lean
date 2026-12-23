/-
Simultaneous surgery on claspers and integral homology spheres.
-/
import Canon.Lemmas.Clasper.SurgeryIndependence
import Canon.Lemmas.Clasper.YHomology
import Canon.Lemmas.FurtherTheory.NullMove.OneByOne
import Canon.Lemmas.StatementNotions.NullType.Colouring

/-!
# Simultaneous surgery on claspers and integral homology spheres

Surgery on one clasper in the complement of a knot turns the 3-manifold into a result of surgery on
this clasper.  So simultaneous surgery on connected allowable claspers, one after another, turns
integral homology spheres into integral homology spheres.

## Main results

* `FurtherTheory.NullMove.isSurgeryResult_iff`: surgery on one clasper.
* `FurtherTheory.NullMove.isIntegralHomologySphere_iff`: integral homology spheres.
-/

open scoped Manifold ContDiff Topology
open Set Clasper

namespace FurtherTheory.NullMove

variable {Y N : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) Y.carrier 1}

/-- **Surgery on one clasper** off the knot: the manifolds of its results are the results of surgery
on the clasper. -/
theorem isSurgeryResult_iff {C : GraphClasper Y.orientation K.carrier}
    (hK : Disjoint C.carrier K.carrier) :
    C.IsSurgeryResult N.orientation ↔ ∃ K' : Knot.Link (𝓡 3) N.carrier 1,
      IsNullSurgeryResult K (fun _ : Fin 1 => C) Finset.univ N.orientation K' := by
  have key : ∀ {N : BordismB.ClosedOrientedManifold 3} {K' : Knot.Link (𝓡 3) N.carrier 1},
      IsNullSurgeryResult K (fun _ : Fin 1 => C) Finset.univ N.orientation K' →
        C.IsSurgeryResult N.orientation := fun h => by
    obtain ⟨U, κ, f, ν, -, hU, -, hf, -⟩ :=
      StatementNotions.NullType.exists_of_isNullSurgeryResult h
    exact hU.isSurgeryResult_of_isTubeRegluing hf.2
  refine ⟨fun h => ?_, fun ⟨K', h⟩ => key h⟩
  obtain ⟨N₀, K₀, h₀⟩ := exists_isNullSurgeryResult Y (fun _ : Fin 1 => C) Finset.univ
    (fun i _ j _ hij => absurd (Subsingleton.elim i j) hij) fun _ _ => hK
  obtain ⟨g, hg⟩ := (key h₀).iff_diffeomorphic.1 h
  exact ⟨K₀.mapDiffeo g, (isNullSurgeryResult_iff h₀).2 ⟨g, hg, Knot.Link.IsotopicB.refl _⟩⟩

/-- **Simultaneous surgery and integral homology spheres**: for disjoint connected allowable
claspers off the knot, the new manifold is an integral homology sphere exactly when the old one
is. -/
theorem isIntegralHomologySphere_iff {m : ℕ} {G : Fin m → GraphClasper Y.orientation K.carrier}
    {I : Finset (Fin m)} (hG : ∀ i ∈ I, IsConnected (G i).carrier ∧ (G i).IsAllowable)
    (hd : (I : Set (Fin m)).PairwiseDisjoint fun i => (G i).carrier)
    (hK : ∀ i ∈ I, Disjoint (G i).carrier K.carrier) {K' : Knot.Link (𝓡 3) N.carrier 1}
    (h : IsNullSurgeryResult K G I N.orientation K') :
    Manifold3.IsIntegralHomologySphere (𝓡 3) Y.carrier ↔
      Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier := by
  induction I using Finset.induction_on generalizing N with
  | empty =>
    obtain ⟨φ, -⟩ := StatementNotions.NullType.exists_homeomorph_of_isNullSurgeryResult_empty h
    exact ⟨isIntegralHomologySphere_of_homeomorph φ, isIntegralHomologySphere_of_homeomorph φ.symm⟩
  | insert j I hj ih =>
    obtain ⟨N₁, K₁, C, h₁, ⟨⟨e⟩, -, hCd, hCn⟩, h₂⟩ :=
      exists_isNullSurgeryResult_insert_iff Y G hj hd hK
    obtain ⟨hc, ha⟩ := hG j (Finset.mem_insert_self j I)
    have hc' : IsConnected C.carrier := by
      have := isConnected_iff_connectedSpace.1 hc
      exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)
    have ha' : C.IsAllowable := (GraphClasper.isAllowable_iff_of_isConnected hc').2 (by
      rw [hCd, hCn]
      exact (GraphClasper.isAllowable_iff_of_isConnected hc).1 ha)
    refine (ih (fun i hi => hG i (Finset.mem_insert_of_mem hi))
      (hd.subset fun i hi => Finset.mem_coe.2 (Finset.mem_insert_of_mem (Finset.mem_coe.1 hi)))
      (fun i hi => hK i (Finset.mem_insert_of_mem hi)) h₁).trans ?_
    obtain ⟨U, κ, f, ν, -, hU, -, hf, -⟩ :=
      StatementNotions.NullType.exists_of_isNullSurgeryResult ((h₂ N K').1 h)
    exact (hU.isSurgeryResult_of_isTubeRegluing hf.2).isIntegralHomologySphere_iff hc' ha'

end FurtherTheory.NullMove
