/-
Closures of a taut sutured manifold without its ball components.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.PartClosure
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Sides.Proofs.Parts

/-!
# Taut sutured manifolds without balls

The components of the discs of `R₊` and `R₋` in a taut balanced sutured manifold are balls with one
suture.  Without them the manifold is still taut and balanced, and its closures are closures of what
is left.

## Main results

* `MonopoleKnot.Sides.exists_restrictPart_of_isTaut`
-/

open Set Filter Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.MonopoleKnot.Sides

open FarFloer.Sutured Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- In a balanced sutured manifold a disc component of a side has an annulus at its rim. -/
theorem exists_disc_at_collar (hb : γ.IsBalanced) {σ : ℝ} {P : Set M} (hP : γ.IsSide σ P) {x : M}
    (hx : x ∈ P) (h : Nonempty (connectedComponentIn P x ≃ₜ closedBall (0 : ℂ) 1)) :
    ∃ i, Nonempty (connectedComponentIn P (γ.collar i (1, σ)) ≃ₜ closedBall (0 : ℂ) 1) := by
  obtain ⟨i, z, hz⟩ := hP.exists_collar_mem_connectedComponentIn hb.2.2 hx
  refine ⟨i, ?_⟩
  rwa [connectedComponentIn_eq (hP.edge_mem_component i z), ← connectedComponentIn_eq hz]

/-- If no component of `R₊` at an annulus is a disc, then no component of `R₊` or `R₋` is. -/
theorem not_disc_of_forall_collar (hI : Manifold3.IsLoopIncompressible γ.surfaceR)
    (hb : γ.IsBalanced) (h : ∀ i, ¬ Nonempty
      (connectedComponentIn γ.rPlus (γ.collar i (1, 1)) ≃ₜ closedBall (0 : ℂ) 1)) :
    (∀ x ∈ γ.rPlus, ¬ Nonempty (connectedComponentIn γ.rPlus x ≃ₜ closedBall (0 : ℂ) 1)) ∧
      ∀ x ∈ γ.rMinus, ¬ Nonempty (connectedComponentIn γ.rMinus x ≃ₜ closedBall (0 : ℂ) 1) := by
  refine ⟨fun x hx hd => ?_, fun x hx hd => ?_⟩
  · obtain ⟨i, hi⟩ := exists_disc_at_collar hb γ.isSide_rPlus hx hd
    exact h i hi
  · obtain ⟨i, hi⟩ := exists_disc_at_collar hb γ.isSide_rMinus hx hd
    refine h i ?_
    have := nonempty_disc_across (P' := γ.rPlus) hI γ.isSide_rMinus (by
      rw [neg_neg]; exact γ.isSide_rPlus) rfl γ.disjoint_rPlus_rMinus hi
    rwa [neg_neg] at this

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

/-- **Ball components go away.**  A taut balanced sutured manifold has an open and closed part which
is taut and balanced, has no disc among the components of `R₊` and `R₋`, and of which every closure
of the manifold is a closure, with the same dual map and a larger auxiliary surface. -/
theorem exists_restrictPart_of_isTaut (ht : γ.IsTaut) (hb : γ.IsBalanced)
    (oY : Manifold.Orientation I Y) :
    ∃ (U : Opens M) (_ : CompactSpace U) (hU : IsClosed (U : Set M)),
      (restrictPart γ U hU).IsTaut ∧ (restrictPart γ U hU).IsBalanced ∧
      (∀ x ∈ (restrictPart γ U hU).rPlus, ¬ Nonempty
        (connectedComponentIn (restrictPart γ U hU).rPlus x ≃ₜ closedBall (0 : ℂ) 1)) ∧
      (∀ x ∈ (restrictPart γ U hU).rMinus, ¬ Nonempty
        (connectedComponentIn (restrictPart γ U hU).rMinus x ≃ₜ closedBall (0 : ℂ) 1)) ∧
      ∀ C : γ.Closure oY, ∃ C₀ : (restrictPart γ U hU).Closure oY, C₀.dual = C.dual ∧
        C₀.genusT = C.genusT ∧
          C.inclT '' {p | (p.1 : ℝ) = 1} ⊆ C₀.inclT '' {p | (p.1 : ℝ) = 1} := by
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 3) M
  let D := {i // Nonempty
    (connectedComponentIn γ.rPlus (γ.collar i (1, 1)) ≃ₜ closedBall (0 : ℂ) 1)}
  have hV : IsClopen (⋃ i : D, connectedComponent (γ.collar i (1, 0)))ᶜ :=
    (isClopen_iUnion_of_finite fun i : D => isClopen_connectedComponent).compl
  let U : Opens M := ⟨_, hV.isOpen⟩
  have hU : IsClosed (U : Set M) := hV.isClosed
  have hUmem : ∀ x, x ∉ U ↔ ∃ i : D, x ∈ connectedComponent (γ.collar i (1, 0)) := fun x =>
    notMem_compl_iff.trans mem_iUnion
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU.isCompact
  have hD : ∀ i : D, i.1 ∉ range (partIndex γ U) := fun i ⟨k, hk⟩ => (hUmem _).2
    ⟨i, mem_connectedComponent⟩ (hk ▸ range_collar_partIndex_subset γ U k (mem_range_self (1, 0)))
  have ht' := isTaut_restrictPart hU ht hb
  have hb' := isBalanced_restrictPart_of_isTaut hU ht hb
  obtain ⟨hp, hm⟩ := not_disc_of_forall_collar ht'.2.2.1 hb' fun k ⟨e⟩ =>
    hD ⟨partIndex γ U k, ⟨(Homeomorph.setCongr (image_val_connectedComponentIn hV _ _).symm).trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).symm.trans e)⟩⟩ (mem_range_self k)
  refine ⟨U, this, hU, ht', hb', hp, hm, exists_closure_restrictPart hU (fun i hi w hw hwi => ?_)
    fun x hx => ?_⟩
  · have : γ.collar i (1, 0) ∉ U := fun h => hi (exists_partIndex_eq γ hU h)
    obtain ⟨i', hi'⟩ := (hUmem _).1 this
    obtain ⟨Φ, hΦ⟩ := exists_isCylinder ht hb i'.2 continuous_id injective_id
    obtain rfl := hΦ.eq_of_mem hi'
    exact exists_isCylinder ht hb i'.2 hw hwi
  · obtain ⟨i, hi⟩ := (hUmem x).1 hx
    exact ⟨i, hD i, hi⟩

end FurtherProofs.MonopoleKnot.Sides
