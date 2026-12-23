import Canon.Lemmas.Knot.PretzelRibbon.Code

/-!
# The arcs of bands, sums and closures of tangle diagrams

The proof on pretzel diagrams lists the arcs of a vertical band of crossings, of a sum of two tangle
diagrams and of the closure of one, with the crossings read by their numbers.  The three lists are
those of the official diagrams: `Diagram.rationalTangle`, `Diagram.tangleSum` and
`Diagram.numerator`.  For the sum and the closure this holds when every end of the tangles leads to
a crossing, and fails for tangles with an arc from end to end.

## Main results

* `Published3.Links.RowCode.rowPlace_rationalTangle_edge`
* `Published3.Links.RowCode.rowPlace_tangleSum_edge`
* `Published3.Links.RowCode.rowPlace_numerator_edge`
-/

open Diagram Diagram.PretzelRow
open Sum (inl inr)

namespace Published3.Links.RowCode

/-- **A vertical band.** `bandEdge` lists the arcs of the rational tangle `1/a`, for every integer
`a`. -/
theorem rowPlace_rationalTangle_edge (a : ℤ)
    (x : (Fin (rationalTangle [0, a]).numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    rowPlace ((rationalTangle [0, a]).edge x) = bandEdge a.natAbs (rowPlace x) :=
  (iterate_vTwist_edge (decide (0 < a)) a.natAbs).2.2.2 x

/-- A tangle diagram without its circles, as a part of a row. -/
private theorem isRowPart {T : TangleB.PD 2 2} {f : RowPlace → RowPlace}
    (hf : ∀ x, rowPlace (T.edge x) = f (rowPlace x)) (hT : ∀ e, ∃ d, T.edge (inr e) = inl d) :
    IsRowPart { T with loops := 0 } T.numCrossings f
      fun c => if h : c < T.numCrossings then T.oddOver ⟨c, h⟩ else false := by
  refine ⟨rfl, rfl, hf, fun (c : Fin T.numCrossings) => by simp, fun e => ?_⟩
  obtain ⟨d, hd⟩ := hT e
  exact ⟨_, (hf (inr e)).symm.trans (congrArg rowPlace hd)⟩

/-- **A sum.** `sumEdge` lists the arcs of the sum of two tangle diagrams whose ends all lead to
crossings. -/
theorem rowPlace_tangleSum_edge {S T : TangleB.PD 2 2} {f g : RowPlace → RowPlace}
    (hf : ∀ x, rowPlace (S.edge x) = f (rowPlace x))
    (hg : ∀ x, rowPlace (T.edge x) = g (rowPlace x))
    (hS : ∀ e, ∃ d, S.edge (inr e) = inl d) (hT : ∀ e, ∃ d, T.edge (inr e) = inl d)
    (x : (Fin (tangleSum S T).numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) :
    rowPlace ((tangleSum S T).edge x) = sumEdge S.numCrossings f g (rowPlace x) :=
  ((isRowPart hf hS).tangleSum (isRowPart hg hT)).edge x

/-- **A closure.** `closeEdge` lists the arcs of the numerator of a tangle diagram whose ends all
lead to crossings. -/
theorem rowPlace_numerator_edge {T : TangleB.PD 2 2} {f : RowPlace → RowPlace}
    (hf : ∀ x, rowPlace (T.edge x) = f (rowPlace x)) (hT : ∀ e, ∃ d, T.edge (inr e) = inl d)
    (d : (numerator T).Dart) :
    rowPlace (inl ((numerator T).edge d)) = closeEdge f (d.1.val, d.2) := by
  obtain ⟨p, hp⟩ := hT endNW
  obtain ⟨p', hp'⟩ := hT endNE
  obtain ⟨q, hq⟩ := hT endSW
  obtain ⟨q', hq'⟩ := hT endSE
  revert d
  suffices h : ∀ d : Fin T.numCrossings × ZMod 4,
      rowPlace (inl ((numerator T).edge d) : (Fin T.numCrossings × ZMod 4) ⊕ (Fin 2 ⊕ Fin 2)) =
        closeEdge f (d.1.val, d.2) from h
  intro d
  set e₁ := detach T.edge (inr endNW) (inr endNE)
  set σ := detach e₁ (inr endSW) (inr endSE)
  have h21 : ∀ x, e₁ (e₁ x) = x := detach_detach T.edge_edge _ _
  have hσ : ∀ x, σ (σ x) = x := detach_detach h21 _ _
  have hσ1 : σ (inl p) = inl p' := by
    refine detach_of_pair h21 ?_ (by simp) (by simp) (by simp) (by simp)
    have := detach_partner T.edge_edge T.edge_ne (a := inr endNW) (b := inr endNE) (by simp)
    rwa [hp, hp'] at this
  have hσ2 : σ (inl q) = inl q' := by
    have eq1 : e₁ (inr endSW) = inl q :=
      detach_of_pair T.edge_edge hq (by simp) (by simp) (by simp) (by simp)
    have eq2 : e₁ (inr endSE) = inl q' :=
      detach_of_pair T.edge_edge hq' (by simp) (by simp) (by simp) (by simp)
    have := detach_partner h21 (detach_ne T.edge_ne _ _) (a := inr endSW) (b := inr endSE) (by simp)
    rwa [eq1, eq2] at this
  obtain ⟨d', hd'⟩ : ∃ d', σ (inl d) = inl d' := exists_detach_detach_inl T (by decide) d
  rw [show (numerator T).edge d = d' from pull_eq (ι := Sum.inl) (fun _ => rfl) hd', ← hd',
    closeEdge, ← show rowPlace (T.edge (inl d)) = f (inl (d.1.val, d.2)) from hf (inl d)]
  rcases hz : T.edge (inl d) with z | e
  · rw [show σ (inl d) = inl z from detach_of_pair h21
      (detach_of_pair T.edge_edge hz (by simp) (by simp) (by simp) (by simp))
      (by simp) (by simp) (by simp) (by simp)]
    rfl
  · have hd : inl d = T.edge (inr e) := by rw [← hz, T.edge_edge]
    refine Eq.trans (congrArg rowPlace ?_) (hf (inr _))
    rcases e with k | k <;> obtain rfl | rfl := (show k = 0 ∨ k = 1 by omega)
    · exact (congrArg σ (hd.trans hq)).trans (hσ2.trans hq'.symm)
    · exact (congrArg σ (hd.trans hq')).trans ((hσ2 ▸ hσ _).trans hq.symm)
    · exact (congrArg σ (hd.trans hp)).trans (hσ1.trans hp'.symm)
    · exact (congrArg σ (hd.trans hp')).trans ((hσ1 ▸ hσ _).trans hp.symm)

/-- The sum with a tangle whose right ends are joined: `sumEdge` does not give its arcs. -/
theorem rowPlace_tangleSum_edge_ne :
    ∃ x, rowPlace ((tangleSum inftyTangle (rationalTangle [0, 1])).edge x) ≠
      sumEdge 0 (bandEdge 0) (bandEdge 1) (rowPlace x) :=
  ⟨inl (⟨0, by decide⟩, 0), by decide⟩

/-- The closure of a curl beside an arc from end to end: `closeEdge` does not give its arcs. -/
theorem rowPlace_numerator_edge_ne {f : RowPlace → RowPlace}
    (hf : ∀ x, rowPlace ((tangleSum inftyTangle (rationalTangle [0, 1])).edge x) = f (rowPlace x)) :
    ∃ d, rowPlace (inl ((numerator (tangleSum inftyTangle (rationalTangle [0, 1]))).edge d)) ≠
      closeEdge f (d.1.val, d.2) := by
  refine ⟨(⟨0, by decide⟩, 3), ?_⟩
  have h1 : f (inl (0, 3)) = inr endNE :=
    (hf (inl (⟨0, by decide⟩, 3))).symm.trans (by decide)
  have h2 : f (inr endNW) = inr endSW := (hf (inr endNW)).symm.trans (by decide)
  have h3 : closeEdge f (0, 3) = inr endSW := by
    simp only [closeEdge, h1]
    exact h2
  exact fun h => Sum.inl_ne_inr (h.trans h3)

end Published3.Links.RowCode
