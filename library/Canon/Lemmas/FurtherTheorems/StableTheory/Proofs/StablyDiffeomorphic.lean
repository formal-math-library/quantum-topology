/-
Stable diffeomorphisms of four-manifolds with one class in a space.
-/
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Bordism.ClosedBordisms
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.LoopPlanes
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Morse.Bordism
import Canon.Lemmas.FurtherTheorems.StableTheory.Proofs.Undo.PointStep

/-!
# Stable diffeomorphisms from fundamental classes

Two connected closed four-manifolds in which turns bound are stably diffeomorphic if they have one
Euler characteristic and one signature and maps to a space `K` which are isomorphisms of fundamental
groups and carry the fundamental classes to one class of `K`.

## Main results

* `FurtherTheorems.StableTheory.isStablyDiffeomorphic_of_sameImageClass`: the stable diffeomorphism.
-/

open Set Function Relation BordismB AlgebraicTopology
open HandleCalculus.Wall (ClosedFour TurnBounds)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.StableTheory

variable {K : Type*} [TopologicalSpace K] {A B : FourOver K}

/-- Equivalent four-manifolds over a space are so as far as closed curves see it. -/
theorem FourOver.Equiv.isLoopEquiv (h : A.Equiv B) : IsLoopEquiv A B :=
  let ⟨φ, hφ, hm⟩ := h
  ⟨φ, hφ, hm.sameOnLoops⟩

/-- Equivalent four-manifolds have maps which are onto on paths together. -/
theorem FourOver.Equiv.surjectiveOnPaths [ConnectedSpace A.space.carrier] (h : A.Equiv B)
    (hA : SurjectiveOnPaths A.map) : SurjectiveOnPaths B.map := by
  have := h.connectedSpace
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡∂ 4) B.space.carrier
  obtain ⟨φ, -, H, hH, h0, h1⟩ := h
  exact .of_comp (i := ⟨φ, φ.continuous⟩) (hA.of_homotopic
    ⟨⟨⟨H, continuousOn_univ.1 (by simpa using hH)⟩, fun x => h0 x (notMem_empty x),
      fun x => h1 x (notMem_empty x)⟩⟩)

/-- Surgeries on circles are so as far as closed curves see it. -/
theorem CircleChain.reflTransGen (h : CircleChain A B) : ReflTransGen IsLoopMove A B :=
  ReflTransGen.mono (fun _ _ h => h.elim (fun h => .inr h.isLoopEquiv) fun ⟨T, F, k, e, hm⟩ =>
    .inl ⟨T, F, k, e, hm.sameOnLoops⟩) _ _ h

/-- **Surgeries on pairs of points are undone** by surgeries on circles. -/
theorem PointChain.reflTransGen [ConnectedSpace A.space.carrier] (hA : SurjectiveOnPaths A.map)
    (h : PointChain A B) : ReflTransGen IsLoopMove B A ∧ ConnectedSpace B.space.carrier ∧
      SurjectiveOnPaths B.map := by
  induction h with
  | refl => exact ⟨.refl, ‹_›, hA⟩
  | tail _ hBC ih =>
    obtain ⟨ih, _, hB⟩ := ih
    rcases hBC with hBC | hBC
    · exact ⟨.head (.inr hBC.isLoopEquiv.symm) ih, hBC.connectedSpace, hBC.surjectiveOnPaths hB⟩
    · exact ⟨.head (.inl (hBC.isLoopStep hB)) ih, hBC.connectedSpace, hBC.surjectiveOnPaths hB⟩

/-- **Stable diffeomorphisms from fundamental classes.** -/
theorem isStablyDiffeomorphic_of_sameImageClass {M N : ClosedFour} [ConnectedSpace M.carrier]
    [ConnectedSpace N.carrier] {x : M.carrier} {y : N.carrier} (hx : TurnBounds univ x)
    (hy : TurnBounds univ y) {K : Type} [TopologicalSpace K] [PathConnectedSpace K]
    {c : C(M.carrier, K)} {d : C(N.carrier, K)} (hc : InjectiveOnLoops c)
    (hc' : SurjectiveOnPaths c) (hd : InjectiveOnLoops d) (hd' : SurjectiveOnPaths d)
    (hχ : eulerCharacteristic M.carrier = eulerCharacteristic N.carrier)
    (hs : ∀ s, Manifold.IsSignature 1 M.orientation s ↔ Manifold.IsSignature 1 N.orientation s)
    (h : NonspinCover.SameImageClass M N c d) : M.IsStablyDiffeomorphic N := by
  have : ConnectedSpace (overEuclidean M).carrier :=
    (overEuclideanDiffeomorph M).surjective.connectedSpace (overEuclideanDiffeomorph M).continuous
  have : ConnectedSpace (overEuclidean N).carrier :=
    (overEuclideanDiffeomorph N).surjective.connectedSpace (overEuclideanDiffeomorph N).continuous
  obtain ⟨A, L, B, hA, hAL, hB, hBL⟩ := exists_steps (isBordantMap_overEuclidean h hs)
  obtain ⟨hAM, -⟩ := PointChain.reflTransGen (A := ⟨M, c⟩) hc'
    (.head (.inl (equiv_overEuclidean c)) hA)
  obtain ⟨hBN, -⟩ := PointChain.reflTransGen (A := ⟨N, d⟩) hd'
    (.head (.inl (equiv_overEuclidean d)) hB)
  obtain ⟨C, hMC, hLC⟩ := join_of_reflTransGen hAM hAL.reflTransGen
  obtain ⟨D, hND, hLD⟩ := join_of_reflTransGen hBN hBL.reflTransGen
  obtain ⟨E, hCE, hDE⟩ := join_of_reflTransGen hLC hLD
  exact isStablyDiffeomorphic_of_join (A := ⟨M, c⟩) (B := ⟨N, d⟩) hx hy hc hd hχ
    ⟨E, hMC.trans hCE, hND.trans hDE⟩

end FurtherTheorems.StableTheory

end
