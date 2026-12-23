import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Chord
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.ChordCrossing
import Canon.Lemmas.LatticeConjectures.WalkerWang.Integer.Outflow

/-!
# The phase along one chord

The end of a string that goes along a chord carries the flow `s` from the dart of the first point
to that of the second. If `c` is the flow out of the vertices without the end, every swing sees
`c` at its dart, plus `s` where the end comes in along an edge without turning back, and a turn
sees `s` alone. So the phase of the steps of the chord pairs `s` with the difference of the
potentials of `c` at the ends of the chord, the total at the vertex if the chord passes the cut,
and `s` once where the chord starts at the middle of an edge that comes in.

## Main definitions

* `LatticeConjectures.PointedLift.sheetPairing`: the pairing of a flow with the string in one
  sheet.
* `LatticeConjectures.PointedLift.stepValue`: the flow that is paired at one step.

## Main results

* `LatticeConjectures.PointedLift.walk_slides`: a walk round a vertex by slides and swings.
* `LatticeConjectures.PointedLift.ofMul_walkPhase_chordSteps`: the phase along a chord.
* `LatticeConjectures.PointedLift.flow_labelsAfter_chordSteps`: the flows after a chord.
-/

namespace LatticeConjectures.PointedLift

open FusionTheory CombinatorialMapB

universe u

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {B : T.Braiding}
  {A : Type*} [AddCommGroup A] (K : PointedLift B A)
  {D : Type u} [Fintype D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (b : {dir : E → D // Γ.IsBranching dir}) (s : A)

/-- The pairing of a flow with a string of label `s` that passes in one sheet: over, the inverse
exchange with the string first, under, the exchange with the string second. -/
noncomputable def sheetPairing (top : Bool) : A →+ Additive Circle :=
  if top then -(K.bichar s) else K.bichar.flip s

/-- In either sheet the pairing is the bicharacter, less both orders in the upper sheet. -/
theorem sheetPairing_apply (top : Bool) (g : A) :
    K.sheetPairing s top g = K.bichar g s - if top then K.bichar g s + K.bichar s g else 0 := by
  cases top <;> simp [sheetPairing]

/-- The flow that a step sees, when `c` is the flow without the moving end. -/
def stepValue (c : D → A) (a : LoopStep D) : A :=
  swingValue c a + (entryCount Γ b a : ℕ) • s

/-- A step that keeps the end at the dart `d`: a swing there or a turn, in the sheet `top`. -/
def StaysAt (d : D) (top : Bool) (a : LoopStep D) : Prop :=
  (∃ back, a = Sum.inl (Sum.inr (d, top, back))) ∨ a = Sum.inr (Sum.inl top)

/-- The labels carry the flow `c` and the flow `s` of the end at the dart `d`. -/
def CarriesAt (c : D → A) (d : D) (ℓ : D → A) : Prop :=
  ∀ d', flow Γ b.1 d' (ℓ d') = c d' + if d' = d then s else 0

variable {b s}

/-- The phase of a step that keeps the end at its dart pairs its value, and keeps the labels. -/
theorem walk_staysAt {c : D → A} {d : D} {top : Bool} {l : List (LoopStep D)}
    (hl : ∀ a ∈ l, StaysAt d top a) {ℓ : D → A} (hℓ : CarriesAt b s c d ℓ) :
    labelsAfter Γ b.1 s l ℓ = ℓ ∧ Additive.ofMul (K.walkPhase Γ b.1 s l ℓ) =
      K.sheetPairing s top ((l.map (stepValue b s c)).sum) := by
  induction l with
  | nil => exact ⟨rfl, by simp [walkPhase]⟩
  | cons a l ih =>
    obtain ⟨ih₁, ih₂⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rcases hl a List.mem_cons_self with ⟨back, rfl⟩ | rfl
    · refine ⟨ih₁, ?_⟩
      simp only [walkPhase, labelsAfter, stepPhase, List.map_cons, List.sum_cons, map_add,
          ofMul_mul,
        ih₂]
      congr 1
      rw [ofMul_swingPhase, sheetPairing_apply, hℓ d, if_pos rfl]
      by_cases ho : b.1 (Γ.edge d) = d <;> cases back <;>
        simp [ho, stepValue, swingValue, entryCount]
    · refine ⟨ih₁, ?_⟩
      simp only [walkPhase, labelsAfter, stepPhase, List.map_cons, List.sum_cons, map_add,
          ofMul_mul,
        ih₂]
      congr 1
      cases top <;> simp [turnPhase, stepValue, swingValue, entryCount, sheetPairing, bichar_apply]

/-- A slide moves the end to the next dart. -/
theorem CarriesAt.slide {c : D → A} {d : D} {ℓ : D → A} (hℓ : CarriesAt b s c d ℓ) :
    CarriesAt b s c (Γ.rot d) (slideLabels Γ b.1 s d ℓ) := fun d' => by
  rw [flow_slideLabels, hℓ d', add_sub_cancel_right]

/-- A walk round a vertex by slides, each followed by steps that stay at the new dart, pairs the
sum of the values of its steps and carries the end along. -/
theorem walk_slides {c : D → A} {x : D} {top : Bool} (g : ℕ → List (LoopStep D))
    (hg : ∀ j, ∀ a ∈ g j, StaysAt ((Γ.rot ^ (j + 1)) x) top a) {ℓ : D → A}
    (hℓ : CarriesAt b s c x ℓ) (n : ℕ) :
    CarriesAt b s c ((Γ.rot ^ n) x)
        (labelsAfter Γ b.1 s
          ((List.range n).flatMap fun j => Sum.inl (Sum.inl ((Γ.rot ^ j) x)) :: g j) ℓ) ∧
      Additive.ofMul (K.walkPhase Γ b.1 s
          ((List.range n).flatMap fun j => Sum.inl (Sum.inl ((Γ.rot ^ j) x)) :: g j) ℓ) =
        K.sheetPairing s top
          ((((List.range n).flatMap fun j => Sum.inl (Sum.inl ((Γ.rot ^ j) x)) :: g j).map
            (stepValue b s c)).sum) := by
  induction n with
  | zero => exact ⟨by simpa [labelsAfter] using hℓ, by simp [walkPhase]⟩
  | succ n ih =>
    obtain ⟨ih₁, ih₂⟩ := ih
    have hs := ih₁.slide
    rw [show Γ.rot ((Γ.rot ^ n) x) = (Γ.rot ^ (n + 1)) x by
      rw [pow_succ', Equiv.Perm.mul_apply]] at hs
    obtain ⟨h₁, h₂⟩ := K.walk_staysAt (hg n) hs
    simp only [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, labelsAfter_append, walkPhase_append, labelsAfter, walkPhase, stepPhase,
      one_mul, ofMul_mul, List.map_append, List.map_cons, List.sum_append, List.sum_cons, map_add,
      ih₂, h₁, h₂]
    exact ⟨hs, by simp [stepValue, swingValue, entryCount]⟩

variable {P : Type*} (L : PlaquetteCurves Γ P)

/-- Along a chord the end is carried from the dart of its first point to that of the second, and
the phase pairs the sum of the values of the steps. -/
theorem walk_chordSteps {c : D → A} {x y : Γ.SidePoint L.mid L.corner}
    (hv : Γ.vert y.1 = Γ.vert x.1) {ℓ : D → A} (hℓ : CarriesAt b s c x.1 ℓ) :
    CarriesAt b s c y.1 (labelsAfter Γ b.1 s (L.chordSteps b x y) ℓ) ∧
      Additive.ofMul (K.walkPhase Γ b.1 s (L.chordSteps b x y) ℓ) =
        K.sheetPairing s x.2.2.1 (((L.chordSteps b x y).map (stepValue b s c)).sum) := by
  have hk := L.trivalent.rot_pow_legsPassed (x := x) (y := y) hv
  unfold PlaquetteCurves.chordSteps
  by_cases ht : legsPassed x y = 0 ∧ x.2.1 = false ∧ y.2.1 = false
  · rw [if_pos ht]
    rw [ht.1, pow_zero, Equiv.Perm.one_apply] at hk
    rw [← hk]
    have h := K.walk_staysAt (c := c) (d := x.1) (top := x.2.2.1)
      (l := if b.1 (Γ.edge x.1) = x.1 then [] else [Sum.inr (Sum.inl x.2.2.1)])
      (fun a ha => by
        split_ifs at ha
        · simp at ha
        · exact Or.inr (List.mem_singleton.1 ha)) hℓ
    exact ⟨h.1.symm ▸ hℓ, h.2⟩
  · rw [if_neg ht]
    set pre : List (LoopStep D) := if x.2.1 = false ∧ b.1 (Γ.edge x.1) ≠ x.1 then
      [Sum.inl (Sum.inr (x.1, x.2.2.1, false))] else [] with hpre
    obtain ⟨h₁, h₂⟩ := K.walk_staysAt (c := c) (d := x.1) (top := x.2.2.1) (l := pre)
      (fun a ha => by
        rw [hpre] at ha
        split_ifs at ha
        · exact Or.inl ⟨false, List.mem_singleton.1 ha⟩
        · simp at ha) hℓ
    obtain ⟨h₃, h₄⟩ := K.walk_slides (c := c) (x := x.1) (top := x.2.2.1)
      (fun j => if j + 1 = legsPassed x y ∧ y.2.1 = false then
          if b.1 (Γ.edge y.1) = y.1 then [Sum.inl (Sum.inr (y.1, x.2.2.1, false))] else []
        else [Sum.inl (Sum.inr ((Γ.rot ^ (j + 1)) x.1, x.2.2.1, true))])
      (fun j a ha => by
        split_ifs at ha with h h'
        · refine Or.inl ⟨false, ?_⟩
          rw [List.mem_singleton.1 ha, h.1, hk]
        · simp at ha
        · exact Or.inl ⟨true, List.mem_singleton.1 ha⟩) hℓ (legsPassed x y)
    rw [hk] at h₃
    simp only [labelsAfter_append, walkPhase_append, ofMul_mul, List.map_append, List.sum_append,
      map_add, h₁, h₂, h₄]
    exact ⟨h₃, trivial⟩

/-- **The phase along a chord.** For labels that carry `c` and the end at the first point, the
steps of the chord pair the difference of the potentials of `c` at its ends, the total at the
vertex if it passes the cut, and the string once if it starts at the middle of an incoming
edge. -/
theorem ofMul_walkPhase_chordSteps {r : V → D} (hr : ∀ v, Γ.vert (r v) = v) {c : D → A}
    {x y : Γ.SidePoint L.mid L.corner} (hv : Γ.vert y.1 = Γ.vert x.1) {ℓ : D → A}
    (hℓ : ∀ d, flow Γ b.1 d (ℓ d) = c d + if d = x.1 then s else 0) :
    Additive.ofMul (K.walkPhase Γ b.1 s (L.chordSteps b x y) ℓ) =
      K.sheetPairing s x.2.2.1
        (pointPotential Γ r b.1 c y - pointPotential Γ r b.1 c x +
          (if hexagonKey Γ r y < hexagonKey Γ r x then
            c x.1 + c (Γ.rot x.1) + c (Γ.rot (Γ.rot x.1)) else 0) +
          ((1 : ℤ) - pointShift Γ b.1 x) • s) := by
  rw [(K.walk_chordSteps L hv hℓ).2]
  congr 1
  have hsplit : ∀ l : List (LoopStep D), (l.map (stepValue b s c)).sum =
      (l.map (swingValue c)).sum + ((l.map (entryCount Γ b)).sum : ℕ) • s := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, ih, stepValue, add_nsmul]
      abel
  rw [hsplit, sum_swingValue_chordSteps Γ r L b hr c hv, sum_entryCount_chordSteps Γ L b x y]
  congr 1
  rw [← natCast_zsmul, Nat.cast_sub (pointShift_le_one Γ b.1 x), Nat.cast_one]

include K in
/-- After a chord the end sits at the dart of the second point. -/
theorem flow_labelsAfter_chordSteps {c : D → A} {x y : Γ.SidePoint L.mid L.corner}
    (hv : Γ.vert y.1 = Γ.vert x.1) {ℓ : D → A}
    (hℓ : ∀ d, flow Γ b.1 d (ℓ d) = c d + if d = x.1 then s else 0) (d : D) :
    flow Γ b.1 d (labelsAfter Γ b.1 s (L.chordSteps b x y) ℓ d) =
      c d + if d = y.1 then s else 0 :=
  (K.walk_chordSteps L hv hℓ).1 d

end LatticeConjectures.PointedLift
