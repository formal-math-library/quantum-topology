/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.EndRows
import Canon.Lemmas.Skein.SLnCut.PlugWeb

/-!
# The ends of a web with a tangle plugged in at a wall

A tangle is plugged into the windows of a web at a wall.  The ends of the new web on the walls are
the ends of the tangle on the wall and the ends of the old web outside the windows.

## Main definitions

* `FurtherTheorems.SLnInjective.plugEnds`: these ends.

## Main results

* `FurtherTheorems.SLnInjective.hasEnds_plug`: they are the ends of the new web.
* `FurtherTheorems.SLnInjective.states_plug`: their states.
* `FurtherTheorems.SLnInjective.frames_plug_sdiff`: the web does not change elsewhere.
-/

open Set Skein Skein.WallTangle Skein.WebPicture
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n k m nC nE : ℕ} {ι κ : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {loc : Fin k → Fin nE × Bool}
  {δ line : Fin k → ℝ} {s : Fin nE → Bool → Fin n} {T : Data n k m}
  {y : ι → (Fin k ⊕ Fin m) × Bool} {x : κ → Fin nE × Bool}

/-- The ends `y` of the tangle `T` in the coordinates `ψ` and `f`, and the ends `x` of the edges
`e`. -/
def plugEnds (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ) (T : Data n k m)
    (y : ι → (Fin k ⊕ Fin m) × Bool)
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (x : κ → Fin nE × Bool) :
    ι ⊕ κ → S × ℝ :=
  Sum.elim (fun i => Prod.map ψ f (modelPoint (T.endPos (y i)))) fun i => (endFrame e (x i)).proj

/-- The values of one part of an injective list are those that the other part does not take. -/
theorem range_eq_of_sumElim {α : Type*} {a : ι → α} {b : κ → α}
    (h : Function.Injective (Sum.elim a b)) {A : Set α} (hA : range (Sum.elim a b) = A) :
    range b = {z | (∀ i, a i ≠ z) ∧ z ∈ A} := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact ⟨fun i' hi => by simpa using h (a₁ := .inl i') (a₂ := .inr i) hi, hA.subset ⟨.inr i, rfl⟩⟩
  · rintro z ⟨hz, hzA⟩
    obtain ⟨i | i, rfl⟩ := hA.superset hzA
    exacts [absurd rfl (hz i), ⟨i, rfl⟩]

/-- A tangle in a region of the surface changes the web in this region only. -/
theorem frames_plug_sdiff (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {D : Set S} (hD : range ψ ⊆ D) :
    (hB.plug s hT).frames \ pairsOver (Prod.fst ⁻¹' D) =
      outerFrames c e loc δ \ pairsOver (Prod.fst ⁻¹' D) := by
  refine (congrArg (· \ _) (hB.webFrames_plug hT)).trans (union_sdiff_distrib.trans
    ((congrArg (_ ∪ ·) (sdiff_eq_empty.2 ?_)).trans (union_empty _)))
  rintro _ ⟨y, -, rfl⟩
  exact hD ⟨y.1.1, rfl⟩

/-- A tangle without vertices does not change the vertices. -/
theorem vertices_plug (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T)
    (hv : WallTangle.vertices (fun i => (loc i).2) T = ∅) :
    (hB.plug s hT).vertices = outerVertices e loc := by
  refine (hB.webVertices_plug hT).trans ?_
  rw [hv, image_empty, union_empty]

variable (hB : IsBase o ψ f n c e loc δ line)
  (hx : range x = {z | (∀ i, loc i ≠ z) ∧ (endFrame e z).proj.1 ∈ (𝓡∂ 2).boundary S})
  (hy : range y = {z | InnerEnd (fun i => (loc i).2) z ∧ (T.endPos z).1 0 = 0})
  (hT : IsTangle (fun i => (loc i).2) line T)
include hx hy

/-- **The ends of a web with a tangle plugged in.** -/
theorem hasEnds_plug (hxi : Function.Injective x) (hyi : Function.Injective y) :
    HasEnds (hB.plug s hT) (plugEnds ψ f T y e x)
      (Sum.elim (fun i => !(y i).2) fun i => !(x i).2) := by
  have hx' : ∀ i, (∀ j, loc j ≠ x i) ∧ (endFrame e (x i)).proj.1 ∈ (𝓡∂ 2).boundary S := fun i =>
    hx.subset (mem_range_self i)
  have hy' : ∀ i, InnerEnd (fun i => (loc i).2) (y i) ∧ (T.endPos (y i)).1 0 = 0 := fun i =>
    hy.subset (mem_range_self i)
  set z : ι ⊕ κ → Fin (nE + m) × Bool := Sum.elim (fun i => (pieceEdge loc (y i).1, (y i).2))
    fun i => (Fin.castAdd m (x i).1, (x i).2) with hz
  have hend : ∀ i, (endFrame (plugEdge ψ f e loc δ T) (z i)).proj = plugEnds ψ f T y e x i := by
    rintro (i | i)
    · exact congrArg _ (hB.endFrame_plug_inner (hy' i).1)
    · exact congrArg _ (hB.endFrame_plug_outer hT (hx' i).1)
  refine ⟨nC, nE + m, c, _, _, z, hB.isWebParam_plug hT, rfl, rfl, rfl, ?_,
    Subset.antisymm ?_ fun w hw => ?_, fun i => ⟨hend i, by cases i <;> rfl⟩⟩
  · have hne : ∀ i i', z (.inl i) ≠ z (.inr i') := fun i i' h => by
      refine hB.outer_end_notMem_box (hx' i').1
        (IsBase.pos_mem_box hT (IsBase.isCore_endTime (hy' i).1)) ?_
      exact (hend (.inr i')).symm.trans ((congrArg (fun w => (endFrame (plugEdge ψ f e loc δ T)
        w).proj) h.symm).trans (hend (.inl i)))
    rintro (i | i) (i' | i') h
    · rw [hyi (hB.pieceEdge_injOn (hy' i).1 (hy' i').1 h)]
    · exact absurd h (hne i i')
    · exact absurd h.symm (hne i' i)
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
      rw [hxi (Prod.ext (Fin.castAdd_injective _ _ h1) h2)]
  · rintro _ ⟨i, rfl⟩
    rw [mem_ofPred_eq, hend]
    rcases i with i | i
    · exact (wallChart_mem_boundary_iff hB.halfDisc (hT.zero_le _ (endTime_mem _))).2 (hy' i).2
    · exact (hx' i).2
  · rcases IsBase.plug_end_cases loc w with ⟨w, hw', rfl⟩ | ⟨w, hw', rfl⟩
    · rw [mem_ofPred_eq, hB.endFrame_plug_outer hT hw'] at hw
      obtain ⟨i, rfl⟩ := hx.superset ⟨hw', hw⟩
      exact ⟨.inr i, rfl⟩
    · rw [mem_ofPred_eq, hB.endFrame_plug_inner hw'] at hw
      obtain ⟨i, rfl⟩ := hy.superset ⟨hw',
        (wallChart_mem_boundary_iff hB.halfDisc (hT.zero_le _ (endTime_mem _))).1 hw⟩
      exact ⟨.inl i, rfl⟩

/-- The states of a web with a tangle plugged in. -/
theorem states_plug {st : ι ⊕ κ → Fin n} (hst : ∀ i, T.state (y i).1 (y i).2 = st (.inl i))
    (hs : ∀ i, s (x i).1 (x i).2 = st (.inr i)) :
    (hB.plug s hT).states = fun l => {q | ∃ i, st i = l ∧ plugEnds ψ f T y e x i = q} := by
  funext l
  refine (hB.webStates_plug hT l).trans (Set.ext fun q => ?_)
  constructor
  · rintro (⟨hq, w, hw, rfl, hl⟩ | ⟨_, ⟨w, hw, h0, rfl, hl⟩, rfl⟩)
    · obtain ⟨i, rfl⟩ := hx.superset ⟨hw, hq⟩
      exact ⟨.inr i, (hs i).symm.trans hl, rfl⟩
    · obtain ⟨i, rfl⟩ := hy.superset ⟨hw, h0⟩
      exact ⟨.inl i, (hst i).symm.trans hl, rfl⟩
  · rintro ⟨i | i, hl, rfl⟩
    · obtain ⟨h1, h2⟩ := hy.subset (mem_range_self i)
      exact .inr ⟨_, ⟨y i, h1, h2, rfl, (hst i).trans hl⟩, rfl⟩
    · obtain ⟨h1, h2⟩ := hx.subset (mem_range_self i)
      exact .inl ⟨h2, x i, h1, rfl, (hs i).trans hl⟩

end FurtherTheorems.SLnInjective
