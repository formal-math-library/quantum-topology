/-
Models of moves in a given round disc.
-/
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Models
import Canon.Lemmas.FloerLinks.MoveStep.Placement.MovedModels

/-!
# Models in a given disc

Dilations keep models of moves and their types, so there are models in every round disc.

## Main results

* `FloerLinks.MovePlacement.IsMoveModel.moved`: a dilated model is a model.
* `FloerLinks.MovePlacement.exists_kinkModel`, `…exists_bigonModel`, `…exists_triangleModel`:
  models of every type in a given disc.
-/

noncomputable section

open Set GlFoam FoamCat

namespace FloerLinks.MovePlacement

variable (A : OrientedAffine) {S S' : DrawnDiagram} {U : Set (ℝ × ℝ)} {m : ℕ}

theorem precedes_diagram : Precedes (A.diagram S) (A.map '' U) = Precedes S U := by
  unfold Precedes
  simp only [A.inDisc_diagram, A.map.injective.eq_iff]

theorem isEntry_diagram : IsEntry (A.diagram S) (A.map '' U) = IsEntry S U := by
  funext e
  simp only [IsEntry, A.inDisc_diagram, A.map.injective.eq_iff]

theorem isExit_diagram : IsExit (A.diagram S) (A.map '' U) = IsExit S U := by
  funext e
  simp only [IsExit, A.inDisc_diagram, A.map.injective.eq_iff]

theorem joins_diagram (p q : ℝ × ℝ) :
    Joins (A.diagram S) (A.map '' U) (A.map p) (A.map q) ↔ Joins S U p q := by
  simp only [Joins, isEntry_diagram, isExit_diagram, precedes_diagram, A.map.injective.eq_iff]

theorem startsTogether_diagram :
    StartsTogether (A.diagram S) (A.diagram S') (A.map '' U) = StartsTogether S S' U := by
  funext e e'
  simp only [StartsTogether, isEntry_diagram, precedes_diagram, A.map.injective.eq_iff]

theorem isLayered_diagram (x y z : Fin S.numCrossings) :
    IsLayered (A.diagram S) (A.map '' U) m x y z ↔ IsLayered S U m x y z := by
  simp only [IsLayered, A.sameArc_diagram]

/-- The shape of a move stays under dilations. -/
theorem isStepShape_diagram (h : IsStepShape S S' U m) :
    IsStepShape (A.diagram S) (A.diagram S') (A.map '' U) m := by
  obtain ⟨a, k, k', hk, hS, hS', hj, h₂, h₃⟩ := h
  refine ⟨a, k, k', hk, A.isMoveShape_diagram hS, A.isMoveShape_diagram hS', fun p q => ?_,
    fun ha => ?_, fun ha => ?_⟩
  · obtain ⟨p, rfl⟩ := A.map.surjective p
    obtain ⟨q, rfl⟩ := A.map.surjective q
    rw [joins_diagram, joins_diagram, hj]
  · simpa only [A.sameArc_diagram] using h₂ ha
  · obtain ⟨x, y, z, x', y', z', hl, hl', s₁, s₂, s₃, hpos, o₁, o₂, o₃⟩ := h₃ ha
    refine ⟨x, y, z, x', y', z', (isLayered_diagram A _ _ _).2 hl,
      (isLayered_diagram A _ _ _).2 hl', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    any_goals rw [startsTogether_diagram]
    any_goals rw [precedes_diagram, precedes_diagram]
    all_goals first
      | assumption
      | skip
    have key : ∀ x : Fin S.numCrossings,
        crossingDet (A.diagram S) x = A.scale * crossingDet S x := fun x => A.det2_map_diff _ _ _ _
    obtain ⟨p₁, p₂, p₃⟩ := hpos
    exact ⟨key x ▸ mul_pos A.scale_pos p₁, key y ▸ mul_pos A.scale_pos p₂,
      key z ▸ mul_pos A.scale_pos p₃⟩

variable {N : ℕ} {c c' : ℝ × ℝ} {r r' : ℝ}

/-- A dilated model is a model. -/
theorem IsMoveModel.moved (h : IsMoveModel N S S' c r) (hr' : 0 < r') :
    IsMoveModel N ((dilation c c' h.pos hr').diagram S) ((dilation c c' h.pos hr').diagram S')
      c' r' := by
  refine ⟨hr', ?_, crossingsApart_diagram _ h.apart, crossingsApart_diagram _ h.apart', ?_, ?_, ?_,
    ?_⟩ <;> rw [← image_dilation (c := c) (c' := c') h.pos hr']
  exacts [OrientedAffine.agreeOutside_diagram _ h.agree, touchesRimAtEnds_diagram _ h.touches,
    touchesRimAtEnds_diagram _ h.touches', isStepShape_diagram _ h.shape,
    HasLocalMaps.moved _ h.maps]

/-- There is a model of each type of first move in each disc. -/
theorem exists_kinkModel (h : HasMoveModels N) (pos first : Bool) (c : ℝ × ℝ) (hr : 0 < r) :
    ∃ S S', IsMoveModel N S S' c r ∧ IsMoveShape S' (roundDisc c r) 0 1 1 ∧
      HasKinkType S' (roundDisc c r) 0 pos first := by
  obtain ⟨S, S', c₀, r₀, hS, hshape, hty⟩ := h.1 pos first
  refine ⟨_, _, hS.moved (c' := c) hr, ?_, ?_⟩ <;>
    rw [← image_dilation (c := c₀) (c' := c) hS.pos hr]
  · exact OrientedAffine.isMoveShape_diagram _ hshape
  · intro x hx
    rw [precedes_diagram, OrientedAffine.isPositive_diagram]
    exact hty x hx

/-- There is a model of each type of second move in each disc. -/
theorem exists_bigonModel (h : HasMoveModels N) (parallel pos : Bool) (c : ℝ × ℝ) (hr : 0 < r) :
    ∃ S S', IsMoveModel N S S' c r ∧ IsMoveShape S' (roundDisc c r) 0 2 2 ∧
      HasBigonType S' (roundDisc c r) 0 parallel pos := by
  obtain ⟨S, S', c₀, r₀, hS, hshape, hty⟩ := h.2.1 parallel pos
  refine ⟨_, _, hS.moved (c' := c) hr, ?_, ?_⟩ <;>
    rw [← image_dilation (c := c₀) (c' := c) hS.pos hr]
  · exact OrientedAffine.isMoveShape_diagram _ hshape
  · intro x y hx hy hne hp
    rw [precedes_diagram] at hp ⊢
    rw [OrientedAffine.isPositive_diagram]
    exact hty x y hx hy hne hp

/-- There is a model of the third move in each disc. -/
theorem exists_triangleModel (h : HasMoveModels N) (c : ℝ × ℝ) (hr : 0 < r) :
    ∃ S S', IsMoveModel N S S' c r ∧ IsMoveShape S (roundDisc c r) 0 3 3 ∧
      HasTriangleType S (roundDisc c r) 0 true true true := by
  obtain ⟨S, S', c₀, r₀, hS, hshape, hty⟩ := h.2.2
  refine ⟨_, _, hS.moved (c' := c) hr, ?_, ?_⟩ <;>
    rw [← image_dilation (c := c₀) (c' := c) hS.pos hr]
  · exact OrientedAffine.isMoveShape_diagram _ hshape
  · intro x y z hl
    rw [precedes_diagram, OrientedAffine.isPositive_diagram, OrientedAffine.isPositive_diagram,
      OrientedAffine.isPositive_diagram]
    exact hty x y z ((isLayered_diagram _ _ _ _).1 hl)

end FloerLinks.MovePlacement

end
