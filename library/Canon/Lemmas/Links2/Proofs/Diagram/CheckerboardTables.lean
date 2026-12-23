import Canon.Diagram.CheckerboardColouring
import Canon.Lemmas.JonesCounting.TaitColouring
import Canon.Lemmas.Links3.Proofs.Goeritz.CheckerSignature
import Canon.Published3.LinkDiagram.SubgraphState

/-!
# Checkerboard colourings and Tait graphs computed from tables

The proofs on the complexity of the Jones polynomial compute a colouring of a link diagram, a state
and a list of edges from the table of the arcs of the diagram and the table of its over strands.
These are a checkerboard colouring, the state that separates its black regions and its Tait graph in
the official sense.

In the list of edges a black region stands as the number of the first dart on its boundary.  The
black discs in the components without crossings are vertices of the Tait graph without edges; they
have no number.

## Main results

* `Published2.Links.Diagram.eq_checker_iff`: the colouring `JonesCounting.checker D` is the one
  checkerboard colouring that is black at the first dart of each connected piece.
* `Published2.Links.Diagram.checkerBits_eq`: the list `JonesCounting.checkerBits` lists its colours.
* `Published2.Links.Diagram.checkerStateBits_eq`: the bits of the state are the state that separates
  the black regions.
* `Published2.Links.Diagram.circleLabel_eq_iff`, `Published2.Links.Diagram.isLeast_circleLabel`: the
  numbers of the black regions.
* `Published2.Links.Diagram.taitEdges_eq_ofFn`, `Published2.Links.Diagram.isLink_blackAt`: the edges
  are those of the Tait graph, with their signs.
-/

open Function

namespace Published2.Links.Diagram

open _root_.Diagram JonesCounting Complexity Published3.LinkDiagram Published3.Links

variable (D : PD)

/-- The colouring computed from the table of the arcs is the one checkerboard colouring that is
black at the first dart of each connected piece of the diagram, for all link diagrams. -/
theorem eq_checker_iff {χ : D.Dart → Bool} :
    χ = checker D ↔ D.IsCheckerboardColouring χ ∧
      ∀ d, (∀ d', Relation.ReflTransGen (fun x y => ∃ σ ∈ [D.edgePerm, D.rotPerm], σ x = y)
        d d' → D.dartEquiv d ≤ D.dartEquiv d') → χ d = true := by
  have key {χ : D.Dart → Bool} (h : D.IsCheckerboardColouring χ) (d : D.Dart) :
      ∃ g, (Relation.ReflTransGen (fun x y => ∃ σ ∈ [D.edgePerm, D.rotPerm], σ x = y) d g ∧
        ∀ d', Relation.ReflTransGen (fun x y => ∃ σ ∈ [D.edgePerm, D.rotPerm], σ x = y) d d' →
          D.dartEquiv g ≤ D.dartEquiv d') ∧ checker D d = (χ d == χ g) := by
    obtain ⟨g, hg, hd⟩ := exists_checker_eq D h.1 h.2 d
    obtain ⟨⟨b, hb, hbg⟩, hl⟩ := hg ▸ isLeast_orbitLabels D.dartEquiv [D.edgePerm, D.rotPerm] d
    obtain rfl := D.dartEquiv.injective (Fin.ext hbg)
    exact ⟨b, ⟨hb, fun d' h' => hl ⟨d', h', rfl⟩⟩, hd⟩
  constructor
  · rintro rfl
    have h : D.IsCheckerboardColouring (checker D) := ⟨checker_rot_edge D, checker_edge D⟩
    refine ⟨h, fun d hd => ?_⟩
    obtain ⟨g, ⟨hg, hl⟩, hc⟩ := key h d
    obtain rfl := D.dartEquiv.injective ((hd g hg).antisymm (hl d .refl))
    exact hc.trans (beq_self_eq_true _)
  · rintro ⟨h, h'⟩
    funext d
    obtain ⟨g, ⟨hg, hl⟩, hc⟩ := key h d
    rw [hc, h' g fun d' hd' => hl d' (hg.trans hd'), beq_true]

/-- The list of bits computed from the table of the arcs lists the colours of that colouring, for
all link diagrams. -/
theorem checkerBits_eq {χ : D.Dart → Bool} (h : D.IsCheckerboardColouring χ)
    (h' : ∀ d, (∀ d', Relation.ReflTransGen (fun x y => ∃ σ ∈ [D.edgePerm, D.rotPerm], σ x = y)
      d d' → D.dartEquiv d ≤ D.dartEquiv d') → χ d = true) :
    checkerBits (edgeTableOf D) = List.ofFn (χ ∘ D.dartEquiv.symm) := by
  obtain rfl := (eq_checker_iff D).2 ⟨h, h'⟩
  refine List.ext_getElem ?_ fun k hk hk' => ?_
  · simp [checkerBits, length_orbitLabels]
  · obtain ⟨d, rfl⟩ := D.exists_dartNumber_eq (List.length_ofFn ▸ hk')
    rw [List.getElem_ofFn, ← List.getD_eq_getElem _ false hk]
    exact congrArg (checker D) (D.dartEquiv.symm_apply_apply d).symm

/-- The colouring used by the proofs is a checkerboard colouring. -/
theorem isCheckerboardColouring_checker : D.IsCheckerboardColouring (checker D) :=
  ⟨checker_rot_edge D, checker_edge D⟩

/-- The positive edges are the crossings at which the state used by the proofs has the
`B`-smoothing. -/
theorem checkerState_eq_decide (c : D.Crossing) :
    D.checkerState (checker D) c = decide (IsPositiveEdge D (checker D) c) := by
  have key : ∀ f g : ZMod 4 → Bool, (∀ j, f (j + 1) = !f j) → (∀ j, g (j + 1) = !g j) →
      ((f 0 != g 0) = decide (∀ i, g i = true → f i = false)) := by decide
  rw [decide_eq_decide.2 (RegionLaplacian.isPositiveEdge_iff c)]
  exact key (fun j => D.isOver (c, j)) (fun j => checker D (c, j)) (D.isOver_rot c)
    fun j => D.checkerboard_rot (checker_rot_edge D) (checker_edge D) (c, j)

/-- The bits computed from the tables are the state that separates the black regions, for all link
diagrams. -/
theorem checkerStateBits_eq : checkerStateBits (edgeTableOf D) (overTableOf D) =
    List.ofFn (subgraphState D (checker D) ∅) := by
  refine List.ext_getElem ?_ fun k hk hk' => ?_
  · simp [checkerStateBits]
  · have := getD_checkerStateBits D ⟨k, by simpa using hk'⟩
    rw [List.getElem_ofFn, ← List.getD_eq_getElem _ false hk, this, checkerState_eq_decide]
    simp [subgraphState]

/-! ### The Tait graph -/

/-- The black region on the boundary of the arc of a dart. -/
noncomputable def blackAt (d : D.Dart) : Region D :=
  regionAt D (if checker D d = true then d else D.edge d)

/-- The black regions with corners are the regions on the boundaries of the arcs. -/
theorem range_blackAt :
    Set.range (blackAt D) = {v | ∃ d, checker D d = true ∧ v = regionAt D d} := by
  ext v
  constructor
  · rintro ⟨d, rfl⟩
    unfold blackAt
    split_ifs with h
    · exact ⟨d, h, rfl⟩
    · exact ⟨D.edge d, by simpa [checker_edge] using h, rfl⟩
  · rintro ⟨d, h, rfl⟩
    exact ⟨d, congrArg (regionAt D) (if_pos h)⟩

/-- Two darts have the same number exactly when their arcs lie on the boundary of one black
region. -/
theorem circleLabel_eq_iff (d d' : D.Dart) :
    circleLabel D d = circleLabel D d' ↔ blackAt D d = blackAt D d' := by
  have hχ : D.IsCheckerboardColouring fun d => !checker D d :=
    Goeritz.not_checkerboard (checker_rot_edge D) (checker_edge D)
  have h := CheckerSignature.isCircleLabel_whiteAt hχ
  simp only [Bool.not_not] at h
  refine (isCircleLabel_circleLabel D d d').trans ((h d d').symm.trans ?_)
  rw [Subtype.ext_iff]
  simp [CheckerSignature.whiteAt, CheckerSignature.whiteEnd, blackAt]

/-- A black region with corners has the number of the first dart on its boundary. -/
theorem isLeast_circleLabel (d : D.Dart) :
    IsLeast {k : ℕ | ∃ d', blackAt D d' = blackAt D d ∧ D.dartEquiv d' = k} (circleLabel D d) := by
  set σs := [D.edgePerm, D.smoothPerm (D.checkerState (checker D))] with hσ
  have h := isLeast_orbitLabels D.dartEquiv σs d
  simp only [← getD_orbitLabels_eq_iff D.dartEquiv σs] at h
  rw [hσ, ← circleLabels_edgeTableOf] at h
  have hc (d' : D.Dart) : blackAt D d' = blackAt D d ↔
      (circleLabel D d : ℕ) = circleLabel D d' := by
    rw [← circleLabel_eq_iff, eq_comm, Fin.ext_iff]
  simp only [hc]
  exact h

/-- **The edges computed from the tables** are those of the Tait graph of the black regions, for all
link diagrams. A crossing stands as the numbers of the two black regions on the boundaries of the
arcs at its darts `0` and `2`, with a bit that is true at the negative edges. -/
theorem taitEdges_eq_ofFn : taitEdges (edgeTableOf D) (overTableOf D) = List.ofFn fun c =>
    ((circleLabel D (c, 0) : ℕ), (circleLabel D (c, 2) : ℕ),
      decide (¬ IsPositiveEdge D (checker D) c)) := by
  simp only [taitEdges_eq, checkerState_eq_decide, decide_not]

/-- The edge of a crossing in the Tait graph joins these two regions. -/
theorem isLink_blackAt (c : D.Crossing) : (taitGraph D (isCheckerboardColouring_checker D)).IsLink c
    (blackAt D (c, 0)) (blackAt D (c, 2)) := by
  have h2 : checker D (c, 2) = checker D (c, 0) :=
    D.checkerboard_opp (checker_rot_edge D) (checker_edge D) (c, 0)
  have hr (d : D.Dart) : regionAt D (D.edge d) = regionAt D (D.rot d) :=
    regionAt_eq_iff.2 ⟨1, congrArg D.rot (D.edge_edge d)⟩
  unfold blackAt
  cases h0 : checker D (c, 0)
  · have h1 : checker D (c, 1) = !checker D (c, 0) :=
      D.checkerboard_rot (checker_rot_edge D) (checker_edge D) (c, 0)
    rw [if_neg (by simp), if_neg (by simp [h2, h0]), hr, hr]
    exact ⟨1, by rw [h1, h0]; rfl, rfl, rfl⟩
  · rw [if_pos rfl, if_pos (h2.trans h0)]
    exact ⟨0, h0, rfl, rfl⟩

end Published2.Links.Diagram
