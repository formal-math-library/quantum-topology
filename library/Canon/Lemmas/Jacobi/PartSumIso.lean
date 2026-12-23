import Canon.Lemmas.Jacobi.Restrict
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.GlueInto

/-!
# Part sums take equal values on identified diagrams

If a function `g` of diagrams takes equal values on identified diagrams, so does each of its
part sums `Jacobi.TangleDiagram.partSum g k`: an identification of diagrams carries colourings
to colourings and parts to identified parts.
-/

namespace Jacobi

namespace TangleDiagram

variable {S : Type} {κ : S → SiteKind}

/-- The vertex or leg of a half-edge is carried along by bijections of the vertices and of the
legs. -/
private theorem vertexOf_halfEdgeEquiv {V W L M : Type*} (f : V ≃ W) (e : L ≃ M)
    (x : HalfEdge V L) :
    Diagram.vertexOf (halfEdgeEquiv f e x) = Sum.map f e (Diagram.vertexOf x) := by
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- Bijections of the vertices and of the legs that carry the graph of a diagram to the graph
of another carry the colourings that are constant along the edges of the first to those of the
second. -/
theorem isNodeColoring_comp_iff {D E : TangleDiagram S} {f : D.V ≃ E.V} {e : D.L ≃ E.L}
    (hg : E.graph = D.graph.map (halfEdgeEquiv f e)) {ι : Type*} (c : E.V ⊕ E.L → ι) :
    D.IsNodeColoring (fun a => c (Sum.map f e a)) ↔ E.IsNodeColoring c := by
  constructor
  · intro hD y
    obtain ⟨x, rfl⟩ := (halfEdgeEquiv f e).surjective y
    rw [Iso.pair_eq hg, vertexOf_halfEdgeEquiv, vertexOf_halfEdgeEquiv]
    exact hD x
  · intro hE x
    have h1 := hE (halfEdgeEquiv f e x)
    rwa [Iso.pair_eq hg, vertexOf_halfEdgeEquiv, vertexOf_halfEdgeEquiv] at h1

/-- Lists of legs that are placed in the same way, up to a bijection of the legs, still are
after the legs outside two sets that correspond under the bijection are removed. -/
private theorem sameLegs_filterMap_subtype {L M : Type*} (e : L ≃ M) (Q : L → Prop)
    (P : M → Prop) [DecidablePred Q] [DecidablePred P] (hQP : ∀ l, Q l ↔ P (e l))
    {c : SiteKind} {l : List L} {l' : List M} (h : c.SameLegs l' (l.map e)) :
    c.SameLegs (l'.filterMap fun m => if h : P m then some (⟨m, h⟩ : {m // P m}) else none)
      ((l.filterMap fun a => if h : Q a then some (⟨a, h⟩ : {a // Q a}) else none).map
        (e.subtypeEquiv hQP)) := by
  rw [List.map_filterMap]
  have hfun : (fun a : L => Option.map (e.subtypeEquiv hQP)
      (if h : Q a then some (⟨a, h⟩ : {a // Q a}) else none)) =
      (fun m : M => if h : P m then some (⟨m, h⟩ : {m // P m}) else none) ∘ e := by
    funext a
    by_cases hQa : Q a
    · have hPa : P (e a) := (hQP a).1 hQa
      simp [hQa, hPa]
    · have hPa : ¬ P (e a) := fun h => hQa ((hQP a).2 h)
      simp [hQa, hPa]
  rw [hfun, ← List.filterMap_map]
  exact h.filterMap _

/-- Bijections of the vertices and of the legs that identify two diagrams identify the
restrictions of the two diagrams to parts that correspond to each other. -/
theorem iso_restrict_of_graph_eq {D E : TangleDiagram S} {f : D.V ≃ E.V} {e : D.L ≃ E.L}
    (hg : E.graph = D.graph.map (halfEdgeEquiv f e))
    (hl : ∀ s, (κ s).SameLegs (E.legs s) ((D.legs s).map e))
    (Q : D.V ⊕ D.L → Prop) (P : E.V ⊕ E.L → Prop) [DecidablePred Q] [DecidablePred P]
    (hQ : D.IsPart Q) (hP : E.IsPart P) (hQP : ∀ a, Q a ↔ P (Sum.map f e a)) :
    Iso κ (D.restrict Q hQ) (E.restrict P hP) := by
  have hV : ∀ v : D.V, Q (Sum.inl v) ↔ P (Sum.inl (f v)) := fun v => hQP (Sum.inl v)
  have hL : ∀ l : D.L, Q (Sum.inr l) ↔ P (Sum.inr (e l)) := fun l => hQP (Sum.inr l)
  have hincl : ∀ x : HalfEdge {v : D.V // Q (Sum.inl v)} {l : D.L // Q (Sum.inr l)},
      E.partIncl P (halfEdgeEquiv (f.subtypeEquiv hV) (e.subtypeEquiv hL) x) =
        halfEdgeEquiv f e (D.partIncl Q x) := by
    rintro (⟨v, i⟩ | l) <;> rfl
  have hpair : ∀ x : HalfEdge {v : D.V // Q (Sum.inl v)} {l : D.L // Q (Sum.inr l)},
      (E.restrictGraph P hP).pair (halfEdgeEquiv (f.subtypeEquiv hV) (e.subtypeEquiv hL) x) =
        halfEdgeEquiv (f.subtypeEquiv hV) (e.subtypeEquiv hL) ((D.restrictGraph Q hQ).pair x) := by
    intro x
    apply E.partIncl_injective P
    rw [partIncl_restrictGraph_pair, hincl, hincl, partIncl_restrictGraph_pair, Iso.pair_eq hg]
  exact Iso.of_pair (f.subtypeEquiv hV) (e.subtypeEquiv hL) hpair fun s =>
    sameLegs_filterMap_subtype e (fun l => Q (Sum.inr l)) (fun l => P (Sum.inr l)) hL (hl s)

variable {R : Type*} [CommRing R] (g : TangleDiagram S → R)

/-- Part sums take equal values on identified diagrams. -/
theorem partSum_iso (hiso : ∀ D E : TangleDiagram S, Iso κ D E → g E = g D) (k : ℕ)
    {D E : TangleDiagram S} (h : Iso κ D E) : partSum g k E = partSum g k D := by
  obtain ⟨f, e, hg, hl⟩ := h
  unfold partSum
  refine Fintype.sum_equiv ((Equiv.sumCongr f e).arrowCongr (Equiv.refl (Fin k))).symm _ _
    fun c => ?_
  change _ = if h : D.IsNodeColoring (fun a => c (Sum.map f e a)) then
    ∏ i, g (D.part (fun a => c (Sum.map f e a)) h i) else 0
  by_cases hc : E.IsNodeColoring c
  · rw [dif_pos hc, dif_pos ((isNodeColoring_comp_iff hg c).2 hc)]
    exact Finset.prod_congr rfl fun i _ =>
      hiso _ _ (iso_restrict_of_graph_eq hg hl _ _ _ _ fun a => Iff.rfl)
  · rw [dif_neg hc, dif_neg fun h => hc ((isNodeColoring_comp_iff hg c).1 h)]

end TangleDiagram

end Jacobi
