/-
The states of a banded graph are states of the graph with a loop round a new hole.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.ArchGraph
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LoopAdded

/-!
# States without strands at the new loop

A banded graph is continued at its univalent vertex by a loop round a new hole.  If the edge at
this vertex and the new loop have colour zero, the states of the old graph are those of the new one.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsArchSite.isTangleState`.
* `FurtherTheorems.GraphLikeBasis.IsArchSite.exists_isTangleState_single`: the states of the old loops.
-/

open scoped Manifold ContDiff
open Set Function TemperleyLiebB

noncomputable section

namespace FurtherTheorems.GraphLikeBasis.IsArchSite

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} {G : Skein.StripGraph F nV nE} {h : Fin nE × Bool} {ρ : F → ℝ} {X : ℝ × ℝ → F}
  (hs : IsArchSite G h ρ X)
include hs

/-- A state without strands at the univalent vertex is one of the new graph. -/
theorem isTangleState {colour : Fin (nE + 1) → ℕ} (h0 : colour h.1.castSucc = 0)
    (h1 : colour (Fin.last nE) = 0) {D : ∀ e, Diagram (colour e) (colour e)} {C : Set F}
    (hC : G.IsTangleState (fun e => colour e.castSucc) (fun e => D e.castSucc) C) :
    (archGraph hs).IsTangleState colour D C := by
  have hl : IsLoopAdded G h (archGraph hs) :=
    ⟨hs.card_eq_one_iff, fun e => congrFun (archGraph_ends_castSucc hs e), archGraph_ends_last hs⟩
  have hp : ∀ e b k, (archGraph hs).endPoint colour e.castSucc b k =
      G.endPoint (fun e => colour e.castSucc) e b k := fun e b k =>
    congrFun (archGraph_strip_castSucc hs e) _
  have hlast : ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
      (archGraph hs).strip (Fin.last nE) q ∉ C := fun q hq hq' => by
    rw [archGraph_strip_last] at hq'
    exact hs.archStrip_notMem hq (hC.1 hq')
  have hcard : ∀ v, ((archGraph hs).halfEdges v).card ≠ 1 → v ≠ G.ends h.1 h.2 →
      (G.halfEdges v).card ≠ 1 := fun v hv hv' => by
    rwa [hl.halfEdges_of_ne hv', Finset.card_map] at hv
  refine ⟨fun x hx => ?_, fun e b => ?_, fun e x hx => ?_, fun v hv x hx => ?_⟩
  · rcases hC.1 hx with h' | h'
    · obtain ⟨v, hv, hx'⟩ := mem_iUnion₂.1 h'
      have hv' : v ≠ G.ends h.1 h.2 := fun h' => hv ((hs.card_eq_one_iff v).2 h')
      refine Or.inl (mem_iUnion₂.2 ⟨v, ?_, (archGraph_disc_of_ne hs hv').symm ▸ hx'⟩)
      rwa [hl.halfEdges_of_ne hv', Finset.card_map]
    · obtain ⟨e, he⟩ := mem_iUnion.1 h'
      exact Or.inr (mem_iUnion.2 ⟨e.castSucc, (archGraph_strip_castSucc hs e).symm ▸ he⟩)
  · induction e using Fin.lastCases with
    | last =>
      have : IsEmpty (Fin (colour (Fin.last nE))) := by rw [h1]; infer_instance
      rw [range_eq_empty, eq_empty_iff_forall_notMem]
      rintro _ ⟨hx, s, hs', rfl⟩
      exact hlast _ (end_mem b hs') hx
    | cast e =>
      rw [archGraph_strip_castSucc, hC.2.1 e b]
      exact congrArg range (funext fun k => (hp e b k).symm)
  · induction e using Fin.lastCases with
    | last =>
      obtain ⟨hx, q, hq, rfl⟩ := hx
      exact (hlast q hq hx).elim
    | cast e =>
      rw [archGraph_strip_castSucc] at hx ⊢
      have hd : (archGraph hs).diagramPoint colour e.castSucc =
          G.diagramPoint (fun e => colour e.castSucc) e :=
        funext fun a => by cases a <;> exact hp e _ _
      rw [hd]
      exact hC.2.2.1 e x hx
  · by_cases hv' : v = G.ends h.1 h.2
    · subst hv'
      rw [archGraph_disc_self] at hx
      obtain ⟨hx, p, hp', rfl⟩ := hx
      obtain ⟨t, ht, hpt⟩ := hs.exists_eq_strip hp'.1.2 (hC.1 hx)
      obtain ⟨k, -⟩ := (hC.2.1 h.1 h.2).subset ⟨hx, t, ht, hpt.symm⟩
      exact (Fin.cast h0 k).elim0
    · have hvp : (archGraph hs).vertexPoints colour v =
          G.vertexPoints (fun e => colour e.castSucc) v := by
        ext y
        constructor
        · rintro ⟨h', hh', k, rfl⟩
          rw [hl.halfEdges_of_ne hv', Finset.mem_map] at hh'
          obtain ⟨h'', hh'', rfl⟩ := hh'
          exact ⟨h'', hh'', k, (hp _ _ k).symm⟩
        · rintro ⟨h', hh', k, rfl⟩
          exact ⟨oldHalfEdge h', hl.halfEdges_of_ne hv' ▸ Finset.mem_map_of_mem _ hh', k, hp _ _ k⟩
      rw [archGraph_disc_of_ne hs hv'] at hx ⊢
      obtain ⟨a, ha, b, hb, hab, k, k', hk⟩ := hC.2.2.2 v (hcard v hv hv') x hx
      have hmem : ∀ {x}, x ∈ G.halfEdges v → oldHalfEdge x ∈ (archGraph hs).halfEdges v :=
        fun hx => hl.halfEdges_of_ne hv' ▸ Finset.mem_map_of_mem _ hx
      refine ⟨oldHalfEdge a, hmem ha, oldHalfEdge b, hmem hb, oldHalfEdge.injective.ne hab, k, k',
        ?_⟩
      rw [hvp, hk]
      exact congrArg₂ _ (hp _ _ k).symm (congrArg _ (hp _ _ k').symm)

/-- The states of an old loop are states of the same loop of the new graph. -/
theorem exists_isTangleState_single {e : Fin nE} (he : e ≠ h.1)
    {D : ∀ e', Diagram ((Pi.single e 1 : Fin nE → ℕ) e') ((Pi.single e 1 : Fin nE → ℕ) e')}
    {Z : Set F} (hZ : G.IsTangleState (Pi.single e 1) D Z) :
    ∃ D', (archGraph hs).IsTangleState (Pi.single e.castSucc 1) D' Z := by
  have key : ∀ {c : Fin nE → ℕ} (_ : c = fun e' => (Pi.single e.castSucc 1 : Fin (nE + 1) → ℕ)
      e'.castSucc) {D : ∀ e', Diagram (c e') (c e')}, G.IsTangleState c D Z →
      ∃ D', (archGraph hs).IsTangleState (Pi.single e.castSucc 1) D' Z := by
    rintro _ rfl D hD
    let D' : ∀ e', Diagram ((Pi.single e.castSucc 1 : Fin (nE + 1) → ℕ) e')
      ((Pi.single e.castSucc 1 : Fin (nE + 1) → ℕ) e') := Fin.lastCases (Diagram.id _) D
    refine ⟨D', hs.isTangleState (by simp [he.symm]) (by simp [(Fin.castSucc_ne_last e).symm]) ?_⟩
    convert hD with e'
    exact Fin.lastCases_castSucc ..
  refine key (funext fun e' => ?_) hZ
  rcases eq_or_ne e' e with rfl | h'
  · simp
  · rw [Pi.single_eq_of_ne h', Pi.single_eq_of_ne ((Fin.castSucc_injective nE).ne h')]

end FurtherTheorems.GraphLikeBasis.IsArchSite
