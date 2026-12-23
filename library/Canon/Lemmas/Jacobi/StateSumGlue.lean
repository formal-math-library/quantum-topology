/-
The state sum of a graph obtained by gluing legs.
-/
import Canon.Jacobi.Contract
import Canon.Lemmas.Jacobi.StateSum

/-!
# The state sum of a glued graph

When no edge of a graph runs from a leg to a leg, gluing the legs along an involution closes no
circle, and a colouring of the edges of the glued graph is a colouring of the edges of the graph
in which glued legs have equal colours. So the state sum of the glued graph is the sum of the
state sums of the graph over such colours of the legs.

## Main results

* `Jacobi.Diagram.glueLoops_eq_zero`
* `Jacobi.Diagram.stateSum_glue`
-/

noncomputable section

namespace Jacobi.Diagram

variable {V L : Type*} [DecidableEq V] [DecidableEq L] [Fintype L] (D : Diagram V L)
  {m : L → L}

/-- When every leg is joined to a vertex, a chain of glued edges from the far side of a glued leg
ends after one edge. -/
theorem chase_inr (hD : D.LegsOnVertices) {l : L} (hl : m l ≠ l) :
    D.chase m (Fintype.card L) (Sum.inr l) = D.pair (Sum.inr (m l)) := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card L = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos_iff.2 ⟨l⟩).ne'
  obtain ⟨q, hq⟩ := hD (m l)
  rw [hn, chase, if_neg (by simpa [legMap] using hl)]
  simp only [legMap, Sum.map_inr]
  rw [hq, chase_of_fixed _ _ _ rfl]

/-- When every leg is joined to a vertex, gluing closes no circle. -/
theorem glueLoops_eq_zero (hD : D.LegsOnVertices) : D.glueLoops m = 0 := by
  rw [glueLoops, Finset.card_eq_zero, Finset.image_eq_empty, Finset.filter_eq_empty_iff]
  intro l _
  rw [not_not]
  by_cases hl : m l = l
  · rw [chase_of_fixed _ _ _ (show legMap m (Sum.inr l) = (Sum.inr l : HalfEdge V L) from
      congrArg Sum.inr hl)]
    exact congrArg Sum.inr hl
  · obtain ⟨q, hq⟩ := hD (m l)
    rw [D.chase_inr hD hl, hq]
    rfl

variable [Fintype V] {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]

/-- The state sum of a glued graph none of whose edges joins two legs is the sum of the state
sums of the graph over the colours of the legs that agree on glued legs and are prescribed on
the others. -/
theorem stateSum_glue (hD : D.LegsOnVertices) (h : D.GlueValid m)
    (f : ι → ι → ι → R) (c : {l : L // m l = l} → ι) :
    stateSum f (D.glue m h) c =
      ∑ a : L → ι, if (∀ l, a (m l) = a l) ∧ (∀ l, a l.1 = c l) then stateSum f D a else 0 := by
  classical
  have hstep : ∀ a : L → ι, (if (∀ l, a (m l) = a l) ∧ (∀ l, a l.1 = c l) then stateSum f D a
      else 0) = ∑ col : HalfEdge V L → ι, if (D.IsColoring col ∧ ∀ l, col (Sum.inr l) = a l) ∧
        (∀ l, a (m l) = a l) ∧ (∀ l : {l : L // m l = l}, a l.1 = c l) then vertexProd f col
      else 0 := fun a => by
    by_cases ha : (∀ l, a (m l) = a l) ∧ ∀ l : {l : L // m l = l}, a l.1 = c l
    · rw [if_pos ha, stateSum]
      exact Finset.sum_congr rfl fun col _ => if_congr ⟨fun h => ⟨h, ha⟩, fun h => h.1⟩ rfl rfl
    · rw [if_neg ha]
      exact (Finset.sum_eq_zero fun col _ => if_neg fun h => ha h.2).symm
  rw [Fintype.sum_congr _ _ hstep, Finset.sum_comm, stateSum, ← Finset.sum_filter]
  have key : ∀ col : HalfEdge V L → ι,
      (∑ a : L → ι, if (D.IsColoring col ∧ ∀ l, col (Sum.inr l) = a l) ∧
        (∀ l, a (m l) = a l) ∧ (∀ l : {l : L // m l = l}, a l.1 = c l) then vertexProd f col
      else 0) = if D.IsColoring col ∧ (∀ l, col (Sum.inr (m l)) = col (Sum.inr l)) ∧
        (∀ l : {l : L // m l = l}, col (Sum.inr l.1) = c l) then vertexProd f col else 0 :=
    fun col => by
      rw [Finset.sum_eq_single fun l => col (Sum.inr l)]
      · exact if_congr ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun _ => rfl⟩, h.2⟩⟩ rfl rfl
      · exact fun a _ ha => if_neg fun h => ha (funext fun l => (h.1.2 l).symm)
      · exact fun h => absurd (Finset.mem_univ _) h
  rw [Fintype.sum_congr _ _ key, ← Finset.sum_filter]
  -- the colour of a leg is that of the vertex to which it is joined
  choose q hq using hD
  refine Finset.sum_bij'
    (fun col _ x => Sum.elim (fun v => col (Sum.inl v)) (fun l => col (Sum.inl (q l))) x)
    (fun col _ => col ∘ glueIncl m) ?_ ?_ ?_ ?_ ?_
  · intro col hcol
    obtain ⟨hcol, hc⟩ := (Finset.mem_filter.1 hcol).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x => ?_, fun l => ?_, fun l => ?_⟩
    · rcases x with v | l
      · rcases hv : D.pair (Sum.inl v) with w | l
        · have := hcol (Sum.inl v)
          rw [D.glue_pair_of_pair_inl m h hv] at this
          exact this
        · have : q l = v := Sum.inl_injective ((hq l).symm.trans (by rw [← hv, D.pair_pair]))
          simp [this]
      · rw [hq]
        rfl
    · by_cases hl : m l = l
      · rw [hl]
      have hg : (D.glue m h).pair (Sum.inl (q l)) = Sum.inl (q (m l)) := by
        apply glueIncl_injective m
        change glueIncl m (gluePair D m h (Sum.inl (q l))) = _
        rw [gluePair, glueIncl_glueRestrict]
        change D.chase m (Fintype.card L) (D.pair (Sum.inl (q l))) = _
        rw [show D.pair (Sum.inl (q l)) = Sum.inr l by rw [← hq l, D.pair_pair],
          D.chase_inr (fun l => ⟨q l, hq l⟩) hl, hq]
        rfl
      simpa [hg] using hcol (Sum.inl (q l))
    · have hg : (D.glue m h).pair (Sum.inr l) = Sum.inl (q l.1) := by
        apply glueIncl_injective m
        change glueIncl m (gluePair D m h (Sum.inr l)) = _
        rw [gluePair, glueIncl_glueRestrict]
        change D.chase m (Fintype.card L) (D.pair (Sum.inr l.1)) = _
        rw [hq, chase_of_fixed _ _ _ rfl]
        rfl
      have := hcol (Sum.inr l)
      rw [hg, hc] at this
      exact this
  · intro col hcol
    obtain ⟨hcol, hm', hc⟩ := (Finset.mem_filter.1 hcol).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x => ?_, fun l => hc l⟩
    show col (glueIncl m ((D.glue m h).pair x)) = col (glueIncl m x)
    change col (glueIncl m (gluePair D m h x)) = _
    rw [gluePair, glueIncl_glueRestrict]
    change col (D.chase m (Fintype.card L) (D.pair (glueIncl m x))) = _
    rcases hx : D.pair (glueIncl m x) with v | l
    · rw [chase_of_fixed _ _ _ rfl, ← hx, hcol]
    · by_cases hl : m l = l
      · rw [chase_of_fixed _ _ _ (show legMap m (Sum.inr l) = (Sum.inr l : HalfEdge V L) from
          congrArg Sum.inr hl), ← hx, hcol]
      · rw [D.chase_inr (fun l => ⟨q l, hq l⟩) hl, hcol, hm', ← hx, hcol]
  · intro col hcol
    funext x
    rcases x with v | l
    · rfl
    · have hg := (Finset.mem_filter.1 hcol).2.1 (Sum.inr l)
      change col (gluePair D m h (Sum.inr l)) = _ at hg
      have hg' : gluePair D m h (Sum.inr l) = Sum.inl (q l.1) := by
        apply glueIncl_injective m
        rw [gluePair, glueIncl_glueRestrict]
        change D.chase m (Fintype.card L) (D.pair (Sum.inr l.1)) = _
        rw [hq, chase_of_fixed _ _ _ rfl]
        rfl
      rw [hg'] at hg
      exact hg
  · intro col hcol
    funext x
    rcases x with v | l
    · rfl
    · exact ((congrArg col (hq l)).symm.trans ((Finset.mem_filter.1 hcol).2.1 (Sum.inr l)))
  · intro col _
    rfl

end Jacobi.Diagram

end
