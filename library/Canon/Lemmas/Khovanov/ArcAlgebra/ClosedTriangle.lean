/-
A move of a strand across a triangle of a tangle code in the cubes of its closings.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.ClosedCube
import Canon.Lemmas.KhovanovR3.FlipPair

/-!
# Triangle moves in the cubes of closed tangle codes

A move of a strand of a tangle code across a crossing is such a move in every closing.  So the
cubes of the closings of the two codes are related as the two sides of a third Reidemeister move,
with the same crossings, inner points and common points for every closing: the common points are
the points of the first code that are no ends of sides of the triangle, and a further end of a
kink always lies on the circle of an end point.

## Main results

* `TangleB.RawPD.isTriangleCube_closedCircle`: the triangle of a closing.
* `TangleB.RawPD.isTrianglePair_closedCircle`: the pair of cubes of a closing.
-/

open Equiv TemperleyLiebB Function

namespace KhovanovR3

/-- The darts on the sides of a triangle are the three corner darts and the darts after them. -/
theorem isInner_iff_eq_corner {D : Diagram.PD} {a b c : D.Dart} (d : D.Dart) :
    IsInner a b c d ↔
      d = a ∨ d = D.rot a ∨ d = b ∨ d = D.rot b ∨ d = c ∨ d = D.rot c := by
  constructor
  · rintro ⟨⟨y, i⟩, hu, rfl⟩
    have hi : i = 0 ∨ i = 1 := by
      unfold LDart.inner at hu
      simpa using hu
    rcases hi with rfl | rfl
    · rw [chart_zero]
      match y with
      | 0 => exact Or.inl rfl
      | 1 => exact Or.inr (Or.inr (Or.inl rfl))
      | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · match y with
      | 0 => exact Or.inr (Or.inl rfl)
      | 1 => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | 2 => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨(0, 0), rfl, (chart_zero 0).symm⟩
    · exact ⟨(0, 1), rfl, rfl⟩
    · exact ⟨(1, 0), rfl, (chart_zero 1).symm⟩
    · exact ⟨(1, 1), rfl, rfl⟩
    · exact ⟨(2, 0), rfl, (chart_zero 2).symm⟩
    · exact ⟨(2, 1), rfl, rfl⟩

end KhovanovR3

namespace TangleB

namespace RawPD

variable {a b : ℕ} {κ : Fin a ⊕ Fin b → Fin a ⊕ Fin b} (hκ : IsDiagram κ) {D D' : RawPD a b}
  (hD : D.IsPlanar) (hD' : D'.IsPlanar)

/-- The points on the sides of the triangle with corners at the ends `p`, `q`, `s`. -/
def trianglePoints (D : RawPD a b) (p q s : D.Crossing × ZMod 4) : Set D.Point :=
  {Sum.inl (Sum.inl p), Sum.inl (Sum.inl (D.rot p)), Sum.inl (Sum.inl q),
    Sum.inl (Sum.inl (D.rot q)), Sum.inl (Sum.inl s), Sum.inl (Sum.inl (D.rot s))}

/-- A point is on a side of the triangle exactly when its arc in a closing is. -/
theorem closedPoint_mem_innerEdges {p q s : D.Crossing × ZMod 4}
    (hT : KhovanovR3.IsTriangle (D.closeWith hκ hD) (D.closedDart hκ (Sum.inl (Sum.inl p)))
      (D.closedDart hκ (Sum.inl (Sum.inl q))) (D.closedDart hκ (Sum.inl (Sum.inl s))))
    (y : D.Point) :
    D.closedPoint hκ hD y ∈ KhovanovR3.innerEdges (D.closeWith hκ hD)
        (D.closedDart hκ (Sum.inl (Sum.inl p))) (D.closedDart hκ (Sum.inl (Sum.inl q)))
        (D.closedDart hκ (Sum.inl (Sum.inl s))) ↔ y ∈ D.trianglePoints p q s := by
  rcases y with d | l
  · refine (KhovanovR3.edgeOf_mem_sides_iff hT _).trans
      ((KhovanovR3.isInner_iff_eq_corner _).trans ?_)
    have hrot : ∀ x : D.Crossing × ZMod 4,
        (D.closeWith hκ hD).rot (D.closedDart hκ (Sum.inl (Sum.inl x))) =
          D.closedDart hκ (Sum.inl (Sum.inl (D.rot x))) := fun _ => rfl
    simp only [hrot, (D.closedDart hκ).injective.eq_iff, trianglePoints, Set.mem_insert_iff,
      Set.mem_singleton_iff, Sum.inl.injEq]
  · refine iff_of_false ?_ (by simp [trianglePoints])
    rintro ⟨d, -, hd⟩
    exact Sum.inr_ne_inl hd

/-- A further end of a kink lies on the circle of an end point. -/
theorem dartCircle_closedDart_inr (t : D.State) (y : Fin (capCount κ) × Bool) :
    (D.closeWith hκ hD).dartCircle (D.closedState κ t) (D.closedDart hκ (Sum.inr y)) =
      (D.closeWith hκ hD).dartCircle (D.closedState κ t)
        (D.closedDart hκ (Sum.inl (Sum.inr (capEnd κ (y.1, !y.2))))) := by
  rw [Diagram.PD.dartCircle_eq_iff_linked]
  have h := Diagram.linked_right (D.closeWith hκ hD).edge
    ((D.closeWith hκ hD).smooth (D.closedState κ t)) (D.closedDart hκ (Sum.inr y))
  rwa [D.closeWith_smooth hκ hD] at h

/-- The strand in front at an end and at the opposite one agree. -/
theorem isOver_opp_closeWith (hκ : IsDiagram κ) (hD : D.IsPlanar) (x : D.Crossing × ZMod 4) :
    D.isOver (D.opp x) = D.isOver x := by
  rw [← D.isOver_closeWith hκ hD, ← D.isOver_closeWith hκ hD]
  exact KhovanovR3.isOver_opp (D.closeWith hκ hD) (D.closedDart hκ (Sum.inl (Sum.inl x)))

open KhovanovR3 in
/-- **The triangle of a closing.**  A triangle of a tangle code, with the strand in front at `p`
and behind at `s`, is a triangle of the cube of every closing. -/
theorem isTriangleCube_closedCircle {p q s : D.Crossing × ZMod 4}
    (hT : IsTriangle (D.closeWith hκ hD) (D.closedDart hκ (Sum.inl (Sum.inl p)))
      (D.closedDart hκ (Sum.inl (Sum.inl q))) (D.closedDart hκ (Sum.inl (Sum.inl s))))
    (hop : D.isOver p = true) (hos : D.isOver s = false) :
    IsTriangleCube (D.closedCircle hκ hD) D.markFirst D.markSecond p.1 s.1 q.1 (D.isOver q)
      (D.trianglePoints p q s) := by
  have hE := isTriangleCube_of_isTriangle hT (D.closeWith hκ hD).isPlanar (x₁ := 0) (x₂ := 2)
    (x₃ := 1) (by decide) (by decide) (by decide) ((D.isOver_closeWith hκ hD p).trans hop)
    ((D.isOver_closeWith hκ hD s).trans hos)
  have hmem := closedPoint_mem_innerEdges hκ hD hT
  refine
    { surj := D.closedCircle_surjective hκ hD
      ne₁₂ := fun h => hT.ne_ac (congrArg (Fin.castAdd _) h)
      ne₁₃ := fun h => hT.ne_ab (congrArg (Fin.castAdd _) h)
      ne₂₃ := fun h => hT.ne_bc (congrArg (Fin.castAdd _) h).symm
      nonempty := ⟨_, Or.inl rfl⟩
      small := fun t h1 h2 h3 w hw y => ?_
      pq₁ := ?_
      pq₂ := ?_
      pq₃ := ?_
      pq_other := fun c h1 h2 h3 => ?_
      ms := fun t c hc => D.mergeOrSplit_closedCircle hκ hD t c hc }
  · refine (hE.small (D.closedState κ t) ?_ ?_ ?_ _ ((hmem w).2 hw) _).trans (hmem y)
    · simpa [KhovanovR3.corner, closedState, closedDart_inl_inl] using h1
    · simpa [KhovanovR3.corner, closedState, closedDart_inl_inl] using h2
    · refine Eq.trans ?_ (D.isOver_closeWith hκ hD q).symm
      simpa [KhovanovR3.corner, closedState, closedDart_inl_inl] using h3
  · rw [← hmem, ← hmem]
    exact hE.pq₁
  · rw [← hmem, ← hmem]
    exact hE.pq₂
  · rw [← hmem, ← hmem]
    exact hE.pq₃
  · rw [← hmem, ← hmem]
    exact hE.pq_other (Fin.castAdd _ c) (fun h => h1 (Fin.castAdd_injective _ _ h))
      (fun h => h2 (Fin.castAdd_injective _ _ h)) (fun h => h3 (Fin.castAdd_injective _ _ h))

/-- The point of the code with a strand moved across the triangle that corresponds to a point:
the exchange of passages followed by the relabelling. -/
def flipPoint (e : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4)
    (p q s : D.Crossing × ZMod 4) (hl : D.loops = D'.loops) : D.Point → D'.Point :=
  Sum.map (fun d => dartMap e r (D.trianglePerm p q s d)) (Fin.cast hl)

/-- The corner of the new triangle opposite to a corner of the old one. -/
def flipEnd (e : D.Crossing → D'.Crossing) (r : D.Crossing → ZMod 4)
    (x : D.Crossing × ZMod 4) : D'.Crossing × ZMod 4 :=
  (e x.1, x.2 + 2 + r x.1)

/-- The exchange of passages keeps the end points. -/
theorem trianglePerm_inr (p q s : D.Crossing × ZMod 4) (y : Fin a ⊕ Fin b) :
    D.trianglePerm p q s (Sum.inr y) = Sum.inr y := by
  simp [trianglePerm, Equiv.swap_apply_of_ne_of_ne]

/-- The closed state of a state carried along a bijection of the crossings. -/
theorem closedState_comp_symm (e : D.Crossing ≃ D'.Crossing)
    (e' : Fin (D.numCrossings + capCount κ) ≃ Fin (D'.numCrossings + capCount κ))
    (he : ∀ c, e' c = closedCrossing κ e c) (t : D.State) :
    D.closedState κ t ∘ e'.symm = D'.closedState κ (t ∘ e.symm) := by
  funext c
  obtain ⟨x, rfl⟩ := e'.surjective c
  rw [Function.comp_apply, Equiv.symm_apply_apply, he]
  induction x using Fin.addCases with
  | left x => simp [closedState, closedCrossing]
  | right x => simp [closedState, closedCrossing]

/-- The closed state of a state with two crossings exchanged. -/
theorem closedState_comp_swap (t : D.State) (c c' : D.Crossing) :
    D.closedState κ t ∘ Equiv.swap (Fin.castAdd (capCount κ) c) (Fin.castAdd (capCount κ) c') =
      D.closedState κ (t ∘ Equiv.swap c c') := by
  funext x
  induction x using Fin.addCases with
  | left x =>
    rw [Function.comp_apply, (Fin.castAdd_injective _ _).swap_apply]
    simp [closedState]
  | right x =>
    have hne : ∀ y : D.Crossing, Fin.natAdd D.numCrossings x ≠ Fin.castAdd (capCount κ) y := by
      intro y h
      simp only [Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h
      omega
    rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne (hne c) (hne c')]
    simp [closedState]

open KhovanovR3 in
/-- **A triangle move of tangle codes** gives, for every closing, a pair of cubes related as the
two sides of a third Reidemeister move, with the same crossings and points for every closing. -/
theorem isTrianglePair_closedCircle {p q s : D.Crossing × ZMod 4} (hpq : p.1 ≠ q.1)
    (hqs : q.1 ≠ s.1) (hps : p.1 ≠ s.1) (h₁ : D.edge (Sum.inl (D.rot p)) = Sum.inl q)
    (h₂ : D.edge (Sum.inl (D.rot q)) = Sum.inl s) (h₃ : D.edge (Sum.inl (D.rot s)) = Sum.inl p)
    (hop : D.isOver p = true) (hos : D.isOver s = false)
    {e : D.Crossing ≃ D'.Crossing} {r : D.Crossing → ZMod 4} (hl : D.loops = D'.loops)
    (hedge : ∀ d : (D.flipTriangle p q s).Dart,
      D'.edge (@dartMap a b (D.flipTriangle p q s) D' e r d) =
        @dartMap a b (D.flipTriangle p q s) D' e r ((D.flipTriangle p q s).edge d))
    (hov : ∀ x : D.Crossing × ZMod 4, D'.isOver (e x.1, x.2 + r x.1) = D.isOver x) :
    IsTrianglePair (D.closedCircle hκ hD) D.markFirst D.markSecond
      (pullCircle e (D'.closedCircle hκ hD')) (D'.markFirst ∘ e) (D'.markSecond ∘ e)
      p.1 s.1 q.1 (D.isOver q) (D.trianglePoints p q s)
      (D'.trianglePoints (flipEnd e r p) (flipEnd e r q) (flipEnd e r s))
      (Subtype.val : {y : D.Point // y ∉ D.trianglePoints p q s} → D.Point)
      (fun y => flipPoint e r p q s hl y.1) := by
  have hT := isTriangle_closeWith hκ hD hpq hqs hps h₁ h₂ h₃
  obtain ⟨e', Φ, he', hΦ, hF⟩ :=
    isFlipVia_closeWith hκ hD hD' hpq hqs hps h₁ h₂ h₃ hedge hov
  have hT' := hF.isTriangle hT
  have hcorner : ∀ x : D.Crossing × ZMod 4,
      Φ ((D.closeWith hκ hD).opp (D.closedDart hκ (Sum.inl (Sum.inl x)))) =
        D'.closedDart hκ (Sum.inl (Sum.inl (flipEnd e r x))) := fun x =>
    hΦ (Sum.inl (Sum.inl (D.opp x)))
  rw [hcorner, hcorner, hcorner] at hT'
  have hmem := closedPoint_mem_innerEdges hκ hD hT
  have hmem' := closedPoint_mem_innerEdges hκ hD' hT'
  have hov' : ∀ x : D.Crossing × ZMod 4, D'.isOver (flipEnd e r x) = D.isOver x := fun x =>
    (hov (D.opp x)).trans (isOver_opp_closeWith hκ hD x)
  -- the images of the common points
  have himg : ∀ d : D.Dart,
      Φ ((D.closeWith hκ hD).trianglePerm (D.closedDart hκ (Sum.inl (Sum.inl p)))
          (D.closedDart hκ (Sum.inl (Sum.inl q))) (D.closedDart hκ (Sum.inl (Sum.inl s)))
          (D.closedDart hκ (Sum.inl d))) =
        D'.closedDart hκ (Sum.inl (dartMap e r (D.trianglePerm p q s d))) := fun d => by
    rw [trianglePerm_closeWith, hΦ]
    rfl
  have hnot : ∀ d : D.Dart, Sum.inl d ∈ D.trianglePoints p q s ↔
      IsInner (D := D.closeWith hκ hD) (D.closedDart hκ (Sum.inl (Sum.inl p)))
        (D.closedDart hκ (Sum.inl (Sum.inl q)))
        (D.closedDart hκ (Sum.inl (Sum.inl s))) (D.closedDart hκ (Sum.inl d)) := fun d =>
    (hmem (Sum.inl d)).symm.trans (edgeOf_mem_sides_iff hT (D.closedDart hκ (Sum.inl d)))
  have hnot' : ∀ d : D.Dart,
      Sum.inl (dartMap e r (D.trianglePerm p q s d)) ∈
          D'.trianglePoints (flipEnd e r p) (flipEnd e r q) (flipEnd e r s) ↔
        Sum.inl d ∈ D.trianglePoints p q s := fun d => by
    rw [hnot, ← hF.isInner_iff hT, himg, hcorner, hcorner, hcorner]
    exact (hmem' _).symm.trans (edgeOf_mem_sides_iff hT' _)
  have hend : ∀ z : Fin a ⊕ Fin b,
      (Sum.inl (Sum.inr z) : D.Point) ∉ D.trianglePoints p q s := fun z => by
    simp [trianglePoints]
  -- matchings of the circles of the closed codes restrict to the points
  have restrict : ∀ (t : D.State) (t' : D'.State),
      Matches (outerEdge (D.closeWith hκ hD) (D.closedDart hκ (Sum.inl (Sum.inl p)))
          (D.closedDart hκ (Sum.inl (Sum.inl q))) (D.closedDart hκ (Sum.inl (Sum.inl s))))
        (flipOuterEdge Φ hl) ((D.closeWith hκ hD).circleOf (D.closedState κ t))
        ((D'.closeWith hκ hD').circleOf (D'.closedState κ t')) →
      Matches (Subtype.val : {y : D.Point // y ∉ D.trianglePoints p q s} → D.Point)
        (fun y => flipPoint e r p q s hl y.1) (D.closedCircle hκ hD t)
        (D'.closedCircle hκ hD' t') := by
    intro t t' hM
    refine ⟨fun x => ?_, fun x => ?_, fun y₁ y₂ => ?_⟩
    · obtain ⟨⟨w, hw⟩ | l, hy⟩ := hM.cover (D.closedPoint hκ hD x)
      · obtain ⟨d | z, rfl⟩ := (D.closedDart hκ).surjective w
        · exact ⟨⟨Sum.inl d, fun h => hw ((hnot d).1 h)⟩, hy⟩
        · exact ⟨⟨_, hend _⟩, hy.trans (dartCircle_closedDart_inr hκ hD t z)⟩
      · exact ⟨⟨Sum.inr l, by simp [trianglePoints]⟩, hy⟩
    · obtain ⟨⟨w, hw⟩ | l, hy⟩ := hM.cover' (D'.closedPoint hκ hD' x)
      · obtain ⟨d | z, rfl⟩ := (D.closedDart hκ).surjective w
        · refine ⟨⟨Sum.inl d, fun h => hw ((hnot d).1 h)⟩, hy.trans ?_⟩
          show (D'.closeWith hκ hD').circleOf _ ((D'.closeWith hκ hD').edgeOf (Φ _)) = _
          rw [himg]
          rfl
        · refine ⟨⟨Sum.inl (Sum.inr (capEnd κ (z.1, !z.2))), hend _⟩, hy.trans ?_⟩
          show (D'.closeWith hκ hD').circleOf _ ((D'.closeWith hκ hD').edgeOf (Φ _)) = _
          rw [trianglePerm_closeWith, hΦ]
          refine (dartCircle_closedDart_inr hκ hD' t' z).trans ?_
          show _ = D'.closedCircle hκ hD' t'
            (Sum.inl (dartMap e r (D.trianglePerm p q s (Sum.inr _))))
          rw [trianglePerm_inr]
          rfl
      · exact ⟨⟨Sum.inr l, by simp [trianglePoints]⟩, hy⟩
    · -- two common points
      have hlift : ∀ y : {y : D.Point // y ∉ D.trianglePoints p q s},
          ∃ z : Outer (D.closeWith hκ hD) (D.closedDart hκ (Sum.inl (Sum.inl p)))
              (D.closedDart hκ (Sum.inl (Sum.inl q))) (D.closedDart hκ (Sum.inl (Sum.inl s))),
            outerEdge _ _ _ _ z = D.closedPoint hκ hD y.1 ∧
              flipOuterEdge Φ hl z = D'.closedPoint hκ hD' (flipPoint e r p q s hl y.1) := by
        rintro ⟨d | l, hy⟩
        · refine ⟨Sum.inl ⟨_, fun h => hy ((hnot d).2 h)⟩, rfl, ?_⟩
          show (D'.closeWith hκ hD').edgeOf (Φ _) = _
          rw [himg]
          rfl
        · exact ⟨Sum.inr l, rfl, rfl⟩
      obtain ⟨z₁, h1, h1'⟩ := hlift y₁
      obtain ⟨z₂, h2, h2'⟩ := hlift y₂
      have h := hM.iff z₁ z₂
      rw [h1, h2, h1', h2'] at h
      exact h
  have hcast : ∀ (t : D.State) (c : D.Crossing),
      D.closedState κ t (Fin.castAdd (capCount κ) c) = t c := fun t c => by simp [closedState]
  refine
    { tri := isTriangleCube_closedCircle hκ hD hT hop hos
      tri' := IsTriangleCube.pull e (by
        have h := isTriangleCube_closedCircle hκ hD' hT' ((hov' p).trans hop)
          ((hov' s).trans hos)
        rw [hov'] at h
        exact h)
      notMem := fun y => y.2
      notMem' := ?_
      surj := fun x hx => ⟨⟨x, hx⟩, rfl⟩
      surj' := fun x hx => ?_
      kept := fun t h1 h2 h3 => ?_
      layer := fun t h3 => ?_ }
  · rintro ⟨d | l, hy⟩
    · exact fun h => hy ((hnot' d).1 h)
    · simp [flipPoint, trianglePoints]
  · rcases x with u | l
    · obtain ⟨w, hw⟩ := Φ.surjective (D'.closedDart hκ (Sum.inl u))
      obtain ⟨v, hv⟩ := ((D.closeWith hκ hD).trianglePerm (D.closedDart hκ (Sum.inl (Sum.inl p)))
          (D.closedDart hκ (Sum.inl (Sum.inl q)))
          (D.closedDart hκ (Sum.inl (Sum.inl s)))).surjective w
      obtain ⟨d | z, rfl⟩ := (D.closedDart hκ).surjective v
      · rw [← hv, himg] at hw
        have hu : dartMap e r (D.trianglePerm p q s d) = u :=
          Sum.inl_injective ((D'.closedDart hκ).injective hw)
        exact ⟨⟨Sum.inl d, fun h => hx (hu ▸ (hnot' d).2 h)⟩, congrArg Sum.inl hu⟩
      · rw [← hv, trianglePerm_closeWith, hΦ] at hw
        exact absurd ((D'.closedDart hκ).injective hw) Sum.inr_ne_inl
    · exact ⟨⟨Sum.inr (Fin.cast hl.symm l), by simp [trianglePoints]⟩, rfl⟩
  · refine restrict t (t ∘ e.symm) ?_
    rw [← closedState_comp_symm e e' he' t]
    exact hF.matches_kept hT hl (x₁ := 0) (x₂ := 2) (x₃ := 1) (by decide) (by decide)
      (by decide) ((D.isOver_closeWith hκ hD p).trans hop)
      ((D.isOver_closeWith hκ hD s).trans hos) ((hcast t p.1).trans h1)
      ((hcast t s.1).trans h2) ((hcast t q.1).trans (h3.trans (D.isOver_closeWith hκ hD q).symm))
  · refine restrict t ((t ∘ Equiv.swap p.1 s.1) ∘ e.symm) ?_
    rw [← closedState_comp_symm e e' he', ← closedState_comp_swap]
    exact hF.matches_open hT hl (x₁ := 0) (x₂ := 2) (x₃ := 1) (by decide) (by decide)
      (by decide) ((D.isOver_closeWith hκ hD p).trans hop)
      ((D.isOver_closeWith hκ hD s).trans hos) ((hcast t q.1).trans (by
        show t q.1 = !(D.closeWith hκ hD).isOver (D.closedDart hκ (Sum.inl (Sum.inl q)))
        rw [D.isOver_closeWith hκ hD q]
        revert h3
        cases t q.1 <;> cases D.isOver q <;> simp))

end RawPD

end TangleB
