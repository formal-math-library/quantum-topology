/-
Brackets of Y-graphs in a homology sphere, after a puncture.
-/
import Canon.FiniteTypeFoundations.FiniteType.Filtration
import Canon.Lemmas.FiniteTypeFoundations.Topology.YGraphClassSurgery
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.CapLagrangian
import Canon.Lemmas.FurtherTheorems.FiniteTypeHomologySphere.PuncturedCubes

/-!
# Brackets of Y-graphs after a puncture

Disjoint Y-graphs in an integral homology sphere miss some ball.  Without this ball the sphere is a
homology cube, and the surgeries on the sphere cap the surgeries on the cube.  So the bracket of the
Y-graphs in the sphere is their bracket in the cube, capped.

## Main results

* `FurtherTheorems.FiniteTypeHomologySphere.exists_isSurgeryBracket_of_isYBracket`.
-/

open Set TopologicalSpace Clasper FiniteTypeFoundations
open FurtherTheorems.HomologySphereFiltration (IsReversedBall)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.FiniteTypeHomologySphere

/-- **The bracket of disjoint Y-graphs in a homology sphere** is the capped bracket of as many
Y-graphs in a homology cube, the punctured sphere. -/
theorem exists_isSurgeryBracket_of_isYBracket {N : BordismB.ClosedOrientedManifold 3}
    (hN : Manifold3.IsIntegralHomologySphere (𝓡 3) N.carrier) {m : ℕ}
    {S : Fin m → GraphClasper N.orientation (∅ : Set N.carrier)}
    {κ : ∀ a, Fin (S a).numEdges × Bool → ℝ × ℂ → N.carrier}
    {y : Manifold3.HomologySphereClass →₀ ℚ} (h : Manifold3.IsYBracket ℚ S κ y) :
    ∃ (M : Cobordism 0 0) (hM : M.IsLagrangian) (P : M.InteriorPiece)
      (T : Fin m → GraphClasper P.space.orientation (∅ : Set P.space.carrier))
      (c : Finset (Fin m) → yGraphClass ⟨_, M, rfl, hM⟩)
      (W : Finset (Fin m) → BordismB.ClosedOrientedManifold 3)
      (hW : ∀ s, Manifold3.IsIntegralHomologySphere (𝓡 3) (W s).carrier),
      M.IsCappedBy N ∧ (∀ s, ∃ C : Cobordism 0 0, Quot.mk _ C = (c s).1.1 ∧ C.IsCappedBy (W s)) ∧
      IsSurgeryBracket _ P T (∑ s, (-1 : ℚ) ^ s.card • Finsupp.single (c s) 1) ∧
      y = ∑ s, (-1 : ℚ) ^ s.card •
        Finsupp.single (Manifold3.HomologySphereClass.mk (W s) (hW s)) 1 := by
  obtain ⟨U, W, hW, hS, hU, hs, rfl⟩ := h
  have hc : ∀ s, ConnectedSpace (W s).carrier := fun s => by
    obtain ⟨-, -, -, -, h, -⟩ := hW s
    exact h
  obtain ⟨-, -, -, -, _, -⟩ := id hN
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N.carrier
  obtain ⟨x, hx⟩ := exists_notMem_carrier_family (fun a => one_pos.trans_eq (hS a).1.1.symm)
    fun a b hab => (hU hab).mono (hS a).2.carrier_subset_tube (hS b).2.carrier_subset_tube
  obtain ⟨i, hi, V, κ', C, -, hV, hC⟩ := exists_isSurgeryAlong_outsidePiece (fun a => (hS a).2) hU
    hc hs (isClosed_iUnion_of_finite fun a => (S a).isCompact_carrier.isClosed)
    (fun e => by simpa [hx] using (e ▸ mem_univ x : x ∈ ⋃ a, (S a).carrier))
    (subset_iUnion fun a => (S a).carrier)
  have hcap : ∀ s, ∃ C' : Cobordism 0 0,
      (Quot.mk _ C' : CobordismClass 0 0) = Quot.mk _ (C s) ∧ C'.IsCappedBy (W s) := fun s => by
    obtain ⟨_, _, j, hj, e⟩ := (hC s).1
    exact ⟨hj.puncture, (Quot.sound e).symm, hj.isCappedBy_puncture⟩
  have hlag : ∀ s, ∃ C' : Cobordism 0 0,
      (Quot.mk _ C' : CobordismClass 0 0) = Quot.mk _ (C s) ∧ C'.IsLagrangian := fun s => by
    obtain ⟨C', e, h⟩ := hcap s
    exact ⟨C', e, isLagrangian_of_isCappedBy h (hW s)⟩
  let T : Fin m → GraphClasper (outsidePiece hi).space.orientation
      (∅ : Set (outsidePiece hi).space.carrier) := fun a =>
    (S a).restrictOpens (outside hi) ((hV a).2.2.exists_isAtlas_of_subset (hV a).2.1)
  let O : Fin m → Set (outsidePiece hi).space.carrier := fun a => Subtype.val ⁻¹' V a
  let ν : ∀ a, Fin (T a).numEdges × Bool → ℝ × ℂ → (outsidePiece hi).space.carrier := fun a x =>
    opensLift (outside hi) (κ' a x)
  have hT : ∀ a, (T a).IsYGraph ∧ (T a).IsSurgeryTube (O a) (ν a) := fun a =>
    ⟨⟨(hS a).1.1, (hS a).1.2.1, (hS a).1.2.2.1, isConnected_carrier_restrictOpens (hS a).1.2.2.2
      ((hV a).2.2.carrier_subset_tube.trans (hV a).2.1)⟩, (hV a).2.2.restrictOpens (hV a).2.1⟩
  have hO : Pairwise fun a b => Disjoint (O a) (O b) := fun a b hab =>
    ((hU hab).mono (hV a).1 (hV b).1).preimage _
  have hM := isLagrangian_of_isCappedBy hi.isCappedBy_puncture hN
  have hmem : ∀ s, (⟨_, hlag s⟩ : LagrangianClass 0 0) ∈
      yGraphClass ⟨_, hi.puncture, rfl, hM⟩ := fun s =>
    eqvGen_of_reflTransGen (Cobordism.IsSurgeryAlong.reflTransGen
      (G := fun a => T (s.equivFin.symm a)) (U := fun a => O (s.equivFin.symm a))
      (κ := fun a => ν (s.equivFin.symm a)) (fun a => hT _)
      (fun a b hab => hO fun e => hab (s.equivFin.symm.injective (Subtype.ext e)))
      ((hC s).2.reindex (Equiv.sigmaCongrLeft (β := fun a : s => Fin (T a).numEdges × Bool)
        s.equivFin.symm)))
  exact ⟨hi.puncture, hM, outsidePiece hi, T, fun s => ⟨_, hmem s⟩, W, hW, hi.isCappedBy_puncture,
    hcap, ⟨O, ν, C, _, hT, hO, fun s => ⟨rfl, (hC s).2⟩, rfl⟩, rfl⟩

end FurtherTheorems.FiniteTypeHomologySphere

end
