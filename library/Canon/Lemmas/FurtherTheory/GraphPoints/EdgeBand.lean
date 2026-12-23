/-
An edge of colour one between two points, and bands along it.
-/
import Canon.Lemmas.FurtherTheory.GraphPoints.SquareBand
import Canon.Skein.StripGraph
import Canon.Lemmas.TemperleyLieb.JonesWenzl

/-!
# The edge between two coloured points

The banded edge in the plane ends in two univalent vertices.  Cut off at them it is the square
`[-1, 1] × [-1, 1]`; coloured one it is the flat straight band between the middles of its ends.

## Main results

* `FurtherTheory.GraphPoints.straight_isColouredRelSkein`: the straight flat band is the element.
-/

open scoped Manifold
open Set Skein Skein.StripGraph Skein.LadderGraph

noncomputable section

namespace FurtherTheory.GraphPoints

variable {G : StripGraph Plane 2 1}

/-- An edge from the vertex `0` to the vertex `1` has two univalent vertices. -/
theorem card_halfEdges (h0 : G.ends 0 false = 0) (h1 : G.ends 0 true = 1) :
    ∀ v, (G.halfEdges v).card = 1 := by
  refine fun v => Finset.card_eq_one.2 ⟨(0, decide (v = 1)), ?_⟩
  ext ⟨e, b⟩
  obtain rfl := Subsingleton.elim e 0
  fin_cases v <;> cases b <;> simp [halfEdges, h0, h1]

/-- Cut off at its vertices, the straight edge is a square, whatever the discs. -/
theorem pointSurface_of_strip (h0 : G.ends 0 false = 0) (h1 : G.ends 0 true = 1)
    (hs : G.strip 0 = rung 0) : G.pointSurface = box (-1) 1 (-1) 1 := by
  have h : G.pointSurface = rung 0 '' rect := by
    rw [pointSurface]
    simp only [card_halfEdges h0 h1, ne_eq, not_true_eq_false, iUnion_of_empty, iUnion_empty,
      empty_union]
    rw [iUnion_eq_const fun e => by rw [Subsingleton.elim e 0, hs]]
  rw [h]
  ext p
  constructor
  · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
    exact ⟨by rw [rung_apply_zero]; constructor <;> linarith [h1.1, h1.2],
      by rw [rung_apply_one, zero_add]; exact h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨((p 0 + 1) / 2, p 1), ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩, ?_⟩
    ext i
    fin_cases i <;> simp
    ring

/-- The middle line is the tangle state of the edge coloured one. -/
theorem isTangleState_edge (h0 : G.ends 0 false = 0) (h1 : G.ends 0 true = 1)
    (hs : G.strip 0 = rung 0) (D : Fin 1 → TemperleyLiebB.Diagram 1 1) :
    G.IsTangleState (fun _ => 1) D (rung 0 '' (Icc 0 1 ×ˢ {0})) := by
  have hc : cableCentre 1 0 = 0 := by norm_num [cableCentre]
  set C : Set Plane := rung 0 '' (Icc 0 1 ×ˢ {0})
  have hsub : C ⊆ rung 0 '' rect :=
    image_mono (prod_mono subset_rfl (singleton_subset_iff.2 (by norm_num)))
  have hpt : ∀ b k, G.endPoint (fun _ => 1) 0 b k = rung 0 (if b then 1 else 0, 0) :=
    fun b k => by simp [endPoint, hs, Subsingleton.elim k 0, hc]
  have hmem : ∀ b k, G.endPoint (fun _ => 1) 0 b k ∈ C := fun b k =>
    ⟨(if b then 1 else 0, 0), ⟨by cases b <;> simp, rfl⟩, (hpt b k).symm⟩
  have : Subsingleton (TemperleyLiebB.Diagram 1 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (by decide)
  refine ⟨fun x hx => Or.inr (mem_iUnion.2 ⟨0, by simpa [hs] using hsub hx⟩),
    fun e b => ?_, fun e x hx => ⟨Sum.inl 0, ?_⟩, fun v hv => (hv (card_halfEdges h0 h1 v)).elim⟩
  · obtain rfl := Subsingleton.elim e 0
    ext p
    constructor
    · rintro ⟨⟨q, ⟨-, hq2 : q.2 = 0⟩, hqp⟩, s, -, rfl⟩
      refine ⟨0, ?_⟩
      have := congrArg (fun p : Plane => p 1) hqp
      simp [hs, hq2] at this
      rw [hpt]
      simp [hs, ← this]
    · rintro ⟨k, rfl⟩
      exact ⟨hmem b k, 0, by norm_num, by rw [hpt]; simp [hs]⟩
  · obtain rfl := Subsingleton.elim e 0
    have hset : C ∩ G.strip 0 '' rect = C := by
      simpa [hs] using inter_eq_left.2 hsub
    rw [hset] at hx ⊢
    rw [((isPreconnected_Icc.prod isPreconnected_singleton).image _
      (by unfold rung; fun_prop : Continuous (rung 0)).continuousOn).connectedComponentIn hx,
      Subsingleton.elim (D 0) (TemperleyLiebB.Diagram.id 1)]
    ext p
    constructor
    · rintro ⟨-, (k | k), rfl⟩
      · exact Or.inl (congrArg (fun k => G.diagramPoint (fun _ => 1) 0 (Sum.inl k))
          (Subsingleton.elim (α := Fin 1) k 0))
      · exact Or.inr (congrArg (fun k => G.diagramPoint (fun _ => 1) 0 (Sum.inr k))
          (Subsingleton.elim (α := Fin 1) k 0))
    · rintro (rfl | rfl)
      · exact ⟨hmem false 0, mem_range_self _⟩
      · exact ⟨hmem true 0, mem_range_self _⟩

/-- The two ends of the edge, as coloured points with one strand each. -/
def endsEquiv (h0 : G.ends 0 false = 0) (h1 : G.ends 0 true = 1) :
    Fin 2 ≃ Σ h : G.pointEnds, Fin ((fun _ : Fin 1 => 1) h.1.1) where
  toFun i := ⟨⟨(0, decide (i = 1)), by simp [pointEnds, card_halfEdges h0 h1]⟩, 0⟩
  invFun s := if s.1.1.2 then 1 else 0
  left_inv i := by fin_cases i <;> simp
  right_inv := by
    rintro ⟨⟨⟨e, b⟩, hm⟩, k⟩
    obtain rfl := Subsingleton.elim e 0
    obtain rfl := Subsingleton.elim (α := Fin 1) k 0
    cases b <;> simp

/-- The ends of the straight band are the cables of the two points. -/
theorem isPointCable_straight (h0 : G.ends 0 false = 0) (h1 : G.ends 0 true = 1)
    (hs : G.strip 0 = rung 0) :
    G.IsPointCable (fun _ => 1) (bandEnds straightY fun _ => 0) := by
  refine ⟨endsEquiv h0 h1, fun i => ⟨if i = 1 then 1 else -1, by fin_cases i <;> simp,
    fun t _ => ?_⟩⟩
  fin_cases i <;>
    simp [bandEnds, band, straightY, endsEquiv, hs, cableStrand, cableCentre]

/-- **The element of the straight edge coloured one is the straight flat band.** -/
theorem straight_isColouredRelSkein (h0 : G.ends 0 false = 0) (h1 : G.ends 0 true = 1)
    (hs : G.strip 0 = rung 0) (o : Manifold.Orientation (𝓡 2) Plane) (A : ℂˣ) :
    G.IsColouredRelSkein o A (fun _ => 1) (bandEnds straightY fun _ => 0)
      (RelSkeinModule.mk (thickenedOrientation o) (G.pointSurface ×ˢ Icc (-1 : ℝ) 1)
        (bandEnds straightY fun _ => 0) ℂ A (band straightY (fun _ => 0) '' rect)) := by
  have : Subsingleton (TemperleyLiebB.Diagram 1 1) :=
    Fintype.card_le_one_iff_subsingleton.1 (by decide)
  refine ⟨isPointCable_straight h0 h1 hs, fun _ => band straightY (fun _ => 0) '' rect,
    fun D => ⟨?_, _, isTangleState_edge h0 h1 hs D, ?_⟩, ?_⟩
  · rintro _ ⟨q, -, rfl⟩
    exact ⟨mem_univ _, rfl⟩
  · rw [pointSurface_of_strip h0 h1 hs]
    exact isRelFramingOf_straight
  · rw [Fintype.sum_subsingleton _ (fun _ => TemperleyLiebB.Diagram.id 1),
      Finset.prod_eq_one fun e _ => ?_, one_smul]
    show ((TemperleyLiebB.TL.basis ℂ _ 1).repr (TemperleyLiebB.jonesWenzl ℂ _ 1))
      (TemperleyLiebB.Diagram.id 1) = 1
    rw [TemperleyLiebB.jonesWenzl_one, ← TemperleyLiebB.TL.basis_id, Module.Basis.repr_self,
      Finsupp.single_eq_same]

end FurtherTheory.GraphPoints

end
