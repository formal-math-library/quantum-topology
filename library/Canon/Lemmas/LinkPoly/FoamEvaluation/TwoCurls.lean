/-
A closed curve with two curls on its right, drawn with segments, and its code.
-/
import Canon.Diagram.Basic
import Canon.LinkPoly.FoamEvaluation.Resolution
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams
import Mathlib.Data.Set.Card
import Mathlib.Logic.Relation

/-!
# A curve with two curls on one side

A closed curve crosses itself twice, positively, and each time it runs through a small loop on its
right: it arrives at the crossing at the lower left end, both strands pointing up, leaves at the
upper right end, comes back through the loop to the lower right end, and goes on from the upper left
end to the other crossing.

On the curve run through backwards, and on the curve seen from behind, the loops are on the left. So
this curve tells the code of a drawing apart from the codes of these two.  A curve with one crossing
does not, nor do two circles that cross twice.

## Main definitions

* `FurtherNotions.TwoCurls.diagram`: the curve, drawn with eleven segments.
* `FurtherNotions.TwoCurls.code`, `FurtherNotions.TwoCurls.orientation`: its oriented code.

## Main results

* `FurtherNotions.TwoCurls.arc_iff`: where the arcs of the curve lead.
* `FurtherNotions.TwoCurls.exists_reading`: the code is read off the drawing.
-/

open GlFoam GlFoam.Witness

namespace FurtherNotions.TwoCurls

/-- The starts of the segments of the curve. -/
def start : Fin 11 → ℤ × ℤ :=
  ![(0, 0), (2, 2), (3, 1), (2, 0), (0, 2), (0, 4), (2, 6), (3, 5), (2, 4), (0, 6), (-3, 3)]

/-- The corners of the squares in which the curve crosses itself. -/
def corners : Fin 2 → List (ℤ × ℤ) :=
  ![[(0, 0), (2, 2), (2, 0), (0, 2)], [(0, 4), (2, 6), (2, 4), (0, 6)]]

/-- Two segments of the curve cross at a crossing or pass the criterion for segments. -/
theorem apart : ∀ e e' : Fin 11, e ≠ e' →
    (e = 0 ∧ e' = 3 ∨ e = 3 ∧ e' = 0 ∨ e = 5 ∧ e' = 8 ∨ e = 8 ∧ e' = 5) ∨
      Apart (start e) (start (e + 1)) (start e') (start (e' + 1)) ∨
      Apart (start e') (start (e' + 1)) (start e) (start (e + 1)) := by
  decide +kernel

/-- A segment away from a crossing passes the criterion for the square of that crossing. -/
theorem outside : ∀ (c : Fin 2) (e : Fin 11), e ≠ ![0, 5] c → e ≠ ![3, 8] c →
    ∃ t ∈ [((1 : ℤ), (0 : ℤ), (2 : ℤ)), (-1, 0, 0), (0, 1, 2), (0, -1, -4)],
      OutsideBox (corners c) (start e) (start (e + 1)) t.1 t.2.1 t.2.2 := by
  decide +kernel

/-- The corners of the two squares are the ends of the segments that cross there. -/
theorem image_corners (c : Fin 2) : intPoint '' {z | z ∈ corners c} =
    ({intPoint (start (![0, 5] c)), intPoint (start (![0, 5] c + 1)),
      intPoint (start (![3, 8] c)), intPoint (start (![3, 8] c + 1))} : Set (ℝ × ℝ)) := by
  have hl : corners c = [start (![0, 5] c), start (![0, 5] c + 1), start (![3, 8] c),
      start (![3, 8] c + 1)] := by
    revert c
    decide
  rw [hl]
  ext x
  simp [eq_comm]

/-- The two squares lie on different sides of the line at height `3`. -/
theorem height (z : ℝ × ℝ) :
    (z ∈ convexHull ℝ (intPoint '' {z | z ∈ corners 0}) → z.2 ≤ 2) ∧
      (z ∈ convexHull ℝ (intPoint '' {z | z ∈ corners 1}) → 4 ≤ z.2) := by
  constructor
  · refine fun hz => convexHull_min (t := {z : ℝ × ℝ | z.2 ≤ 2}) ?_ ?_ hz
    · rintro _ ⟨w, hw, rfl⟩
      have h : ∀ w ∈ corners 0, w.2 ≤ 2 := by decide
      show ((w.2 : ℤ) : ℝ) ≤ 2
      exact_mod_cast h w hw
    · intro u hu v hv a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hu hv ⊢
      nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]
  · refine fun hz => convexHull_min (t := {z : ℝ × ℝ | 4 ≤ z.2}) ?_ ?_ hz
    · rintro _ ⟨w, hw, rfl⟩
      have h : ∀ w ∈ corners 1, 4 ≤ w.2 := by decide
      show (4 : ℝ) ≤ ((w.2 : ℤ) : ℝ)
      exact_mod_cast h w hw
    · intro u hu v hv a b ha hb hab
      simp only [Set.mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hu hv ⊢
      nlinarith [mul_le_mul_of_nonneg_left hu ha, mul_le_mul_of_nonneg_left hv hb]

/-- The closed curve with two positive crossings and a small loop on its right at each of them. -/
noncomputable abbrev diagram : DrawnDiagram where
  numEdges := 11
  tail e := intPoint (start e)
  head e := intPoint (start (e + 1))
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := intPoint_injective.ne (by revert e; decide)
  existsUnique_next e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    revert e
    decide
  existsUnique_prev e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    revert e
    decide
  colour_next _ _ _ := rfl
  numCrossings := 2
  overEdge := ![0, 5]
  underEdge := ![3, 8]
  crossing_injective := by decide
  crosses c := by
    fin_cases c
    · refine ⟨by simp [det2, intPoint, start], (1, 1), ?_, ?_⟩ <;>
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩ <;>
          simp [intPoint, start]
    · refine ⟨by simp [det2, intPoint, start]; norm_num, (1, 5), ?_, ?_⟩ <;>
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩ <;>
          simp [intPoint, start] <;> norm_num
  meet e e' h hc := by
    rcases apart e e' h with h' | h' | h'
    · exfalso
      have h0 := hc 0
      have h1 := hc 1
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp at h0 h1
    · exact segment_meet_of_apart h'
    · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact segment_meet_of_apart h'
  quad_edge c e h1 h2 := by
    obtain ⟨t, -, ht⟩ := outside c e h1 h2
    have := hull_inter_segment_of_outside ht
    rw [image_corners c] at this
    exact this
  quad_quad c c' h := by
    have e := image_corners c
    have e' := image_corners c'
    rintro z ⟨hz, hz'⟩
    rw [← e] at hz
    rw [← e'] at hz'
    fin_cases c <;> fin_cases c'
    · exact absurd rfl h
    · linarith [(height z).1 hz, (height z).2 hz']
    · linarith [(height z).2 hz, (height z).1 hz']
    · exact absurd rfl h

/-- Both crossings are positive. -/
theorem isPositive (c : Fin 2) : diagram.IsPositive c := by
  fin_cases c
  · simp [DrawnDiagram.IsPositive, det2, intPoint, start]
  · simp [DrawnDiagram.IsPositive, det2, intPoint, start]
    norm_num

/-- The curve arrives at the crossings first along the segments `0` and `5`, at their lower left
ends. -/
theorem leftStrand_eq (c : Fin 2) : diagram.leftStrand c = (![0, 5] c : Fin 11) :=
  if_pos (isPositive c)

/-- It comes back from the small loops along the segments `3` and `8`, at the lower right ends. -/
theorem rightStrand_eq (c : Fin 2) : diagram.rightStrand c = (![3, 8] c : Fin 11) :=
  if_pos (isPositive c)

/-- The other segments take part in no crossing. -/
theorem isPlain_iff (e : Fin 11) : diagram.IsPlain e ↔ e ∉ [0, 3, 5, 8] := by
  have h : ∀ e : Fin 11, (∀ c : Fin 2, ![0, 5] c ≠ e ∧ ![3, 8] c ≠ e) ↔ e ∉ [0, 3, 5, 8] := by
    decide
  exact h e

/-- Each segment is followed by the next one. -/
theorem tail_eq_head_iff (e e' : Fin 11) : diagram.tail e' = diagram.head e ↔ e' = e + 1 := by
  have h : ∀ e e' : Fin 11, start e' = start (e + 1) ↔ e' = e + 1 := by decide
  exact intPoint_injective.eq_iff.trans (h e e')

/-- The segment at a crossing that the curve reaches next from the end of a given one. -/
def reach : Fin 11 → Fin 11 := ![3, 3, 3, 5, 5, 8, 8, 8, 0, 0, 0]

/-- Where the arcs of the curve lead: after segments in no crossing the curve reaches the segment
`reach e`. -/
theorem arc_iff (e e' : Fin 11) :
    (¬ diagram.IsPlain e' ∧ ∃ e₁, diagram.tail e₁ = diagram.head e ∧ Relation.ReflTransGen
      (fun x y => diagram.IsPlain x ∧ diagram.tail y = diagram.head x) e₁ e') ↔ e' = reach e := by
  have follows : ∀ x : Fin 11, x ∉ [0, 3, 5, 8] →
      diagram.IsPlain x ∧ diagram.tail (x + 1) = diagram.head x := fun x hx =>
    ⟨(isPlain_iff x).2 hx, (tail_eq_head_iff x (x + 1)).2 rfl⟩
  constructor
  · rintro ⟨he', e₁, h₁, h⟩
    obtain rfl := (tail_eq_head_iff e e₁).1 h₁
    have last : ∀ x : Fin 11, ¬ x ∉ [0, 3, 5, 8] → x = reach (x - 1) := by decide
    have step : ∀ x : Fin 11, x ∉ [0, 3, 5, 8] → reach (x + 1 - 1) = reach (x - 1) := by decide
    have key : ∀ x : Fin 11, Relation.ReflTransGen
        (fun x y => diagram.IsPlain x ∧ diagram.tail y = diagram.head x) x e' →
          e' = reach (x - 1) := fun x hx => by
      induction hx using Relation.ReflTransGen.head_induction_on with
      | refl => exact last e' (mt (isPlain_iff e').2 he')
      | head h _ ih =>
        obtain rfl := (tail_eq_head_iff _ _).1 h.2
        exact ih.trans (step _ ((isPlain_iff _).1 h.1))
    exact (key _ h).trans (congrArg reach (add_sub_cancel_right e 1))
  · rintro rfl
    have ends : ∀ e : Fin 11, ¬ reach e ∉ [0, 3, 5, 8] := by decide
    have steps : ∀ e : Fin 11, reach e = e + 1 ∨ e + 1 ∉ [0, 3, 5, 8] ∧
        (reach e = e + 1 + 1 ∨ e + 1 + 1 ∉ [0, 3, 5, 8] ∧ reach e = e + 1 + 1 + 1) := by decide
    refine ⟨mt (isPlain_iff _).1 (ends e), e + 1, (tail_eq_head_iff e _).2 rfl, ?_⟩
    rcases steps e with h | ⟨h₁, h | ⟨h₂, h⟩⟩ <;> rw [h]
    · exact .single (follows _ h₁)
    · exact .tail (.single (follows _ h₁)) (follows _ h₂)

/-- The arcs of the code of the curve: at each crossing the small loop joins the ends `1` and `2`,
and the ends `3` and `0` are joined with the other crossing. -/
def edge : Fin 2 × ZMod 4 → Fin 2 × ZMod 4
  | (c, 0) => (1 - c, 3)
  | (c, 1) => (c, 2)
  | (c, 2) => (c, 1)
  | (c, 3) => (1 - c, 0)

instance : Fact (Diagram.IsPlanarPairing edge) := ⟨by decide +kernel⟩

/-- The code of the curve: the strand through the ends `0` and `2` passes over at both crossings. -/
def code : Diagram.PD where
  numCrossings := 2
  edge := edge
  isOver := Diagram.PD.overOfOdd fun _ => false
  isOver_rot := Diagram.PD.overOfOdd_rot _
  loops := 0

/-- The direction of the curve: it arrives at the ends `0` and `1` and leaves at the ends `2` and
`3`. -/
def orientation : code.Orientation where
  out d := decide (d.2 = 2 ∨ d.2 = 3)
  out_edge := by decide
  out_opp := by decide
  loopDir i := i.elim0

/-- **The code is read off the drawing.**  The ends `0`, `1`, `2`, `3` of the code are the lower
left, lower right, upper right and upper left end of the crossing, both strands pointing up.  The
curve arrives at the two lower ends, the strand from the lower left passes over, and each arc of the
curve is an arc of the code. -/
theorem exists_reading :
    ∃ (σ : code.Crossing ≃ Fin diagram.numCrossings) (k : code.Crossing → ZMod 4),
      (∀ c, orientation.out (c, k c) = false ∧ orientation.out (c, k c + 1) = false) ∧
      (∀ c, code.isOver (c, k c) = true ↔ diagram.IsPositive (σ c)) ∧
      (∀ c c' (l l' : Bool),
        (¬ diagram.IsPlain (bif l' then diagram.leftStrand (σ c') else diagram.rightStrand (σ c')) ∧
          ∃ e₁, diagram.tail e₁ =
              diagram.head (bif l then diagram.leftStrand (σ c) else diagram.rightStrand (σ c)) ∧
            Relation.ReflTransGen
              (fun x y => diagram.IsPlain x ∧ diagram.tail y = diagram.head x) e₁
              (bif l' then diagram.leftStrand (σ c') else diagram.rightStrand (σ c'))) →
          code.edge (c, k c + bif l then 2 else 3) = (c', k c' + bif l' then 0 else 1)) ∧
      code.loops = Set.ncard {S : Set (Fin diagram.numEdges) | ∃ e,
        S = {x | Relation.ReflTransGen (fun x y => diagram.tail y = diagram.head x) e x} ∧
          ∀ x ∈ S, diagram.IsPlain x} := by
  refine ⟨Equiv.refl _, fun _ => 0, by decide, fun c => iff_of_true (by revert c; decide)
    (isPositive c), fun c c' l l' h => ?_, ?_⟩
  · have key : ∀ (c c' : Fin 2) (l l' : Bool),
        (bif l' then ![0, 5] c' else ![3, 8] c' : Fin 11) =
          reach (bif l then ![0, 5] c else ![3, 8] c) →
        edge (c, 0 + bif l then 2 else 3) = (c', 0 + bif l' then 0 else 1) := by decide
    refine key c c' l l' ?_
    have h' := (arc_iff _ _).1 h
    simp only [leftStrand_eq, rightStrand_eq] at h'
    exact h'
  · refine ((congrArg Set.ncard (Set.eq_empty_iff_forall_notMem.2 ?_)).trans
      (Set.ncard_empty _)).symm
    rintro S ⟨e, rfl, hS⟩
    obtain ⟨hr, e₁, h₁, h⟩ := (arc_iff e (reach e)).2 rfl
    exact hr (hS _ (.head h₁ (Relation.ReflTransGen.mono (fun _ _ => And.right) _ _ h)))

end FurtherNotions.TwoCurls
