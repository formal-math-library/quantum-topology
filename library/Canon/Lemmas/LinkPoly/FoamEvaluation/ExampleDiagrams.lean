/-
Small coloured link diagrams drawn with segments, as examples.
-/
import Canon.LinkPoly.FoamEvaluation.Diagram
import Canon.Lemmas.LinkPoly.FoamEvaluation.LadderGeometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Small drawn diagrams

Examples for tests of drawn diagrams, their resolutions and invariants.

* `GlFoam.Witness.circleDiagram`: a triangle directed anticlockwise, without crossings.
* `GlFoam.Witness.curl`: a closed curve with one crossing, positive or negative as wished.
* `GlFoam.Witness.overlap`: two circles of two colours, one lying over the other.
* `GlFoam.Witness.twoCircles`: two circles that cross twice, linked or not.
-/

namespace GlFoam.Witness

/-- A circle of colour `k` directed anticlockwise, drawn as a triangle. -/
abbrev circleDiagram (k : ℕ) (hk : 0 < k) : DrawnDiagram where
  numEdges := 3
  tail := ![(0, 0), (2, 0), (0, 2)]
  head := ![(2, 0), (0, 2), (0, 0)]
  colour _ := k
  colour_pos _ := hk
  tail_ne_head e := by fin_cases e <;> simp
  existsUnique_next e := by
    fin_cases e <;> simp [ExistsUnique, Fin.forall_fin_succ, Prod.ext_iff]
  existsUnique_prev e := by
    fin_cases e <;> simp [ExistsUnique, Fin.forall_fin_succ, Prod.ext_iff]
  colour_next _ _ _ := rfl
  numCrossings := 0
  overEdge := Fin.elim0
  underEdge := Fin.elim0
  crossing_injective x := x.elim (fun c => c.elim0) fun c => c.elim0
  crosses c := c.elim0
  meet e e' h _ := by
    rintro ⟨x, y⟩ ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl h
        | (simp [Prod.ext_iff] at hx hy ⊢
           constructor <;>
             first
               | (left; constructor <;> linarith)
               | (right; constructor <;> linarith))
  quad_edge c := c.elim0
  quad_quad c := c.elim0

/-- A closed curve with one crossing, of colour `k`: two diagonals of a square, one from the lower
left to the upper right and one from the lower right to the upper left, joined by two arcs.  The
first passes over, and the crossing is positive, exactly if `pos` is true. -/
abbrev curl (pos : Bool) (k : ℕ) (hk : 0 < k) : DrawnDiagram where
  numEdges := 6
  tail := ![(0, 0), (2, 2), (3, 1), (2, 0), (0, 2), (-1, 1)]
  head := ![(2, 2), (3, 1), (2, 0), (0, 2), (-1, 1), (0, 0)]
  colour _ := k
  colour_pos _ := hk
  tail_ne_head e := by fin_cases e <;> simp
  existsUnique_next e := by
    fin_cases e <;> simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ, Prod.ext_iff] <;>
      norm_num
  existsUnique_prev e := by
    fin_cases e <;> simp [ExistsUnique, Fin.exists_fin_succ, Fin.forall_fin_succ, Prod.ext_iff] <;>
      norm_num
  colour_next _ _ _ := rfl
  numCrossings := 1
  overEdge _ := if pos then 0 else 3
  underEdge _ := if pos then 3 else 0
  crossing_injective := by cases pos <;> decide
  crosses c := by
    cases pos <;> refine ⟨by simp [det2] <;> norm_num, (1, 1), ?_, ?_⟩ <;>
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩ <;> simp
  meet e e' h hc := by
    rintro ⟨x, y⟩ ⟨⟨a, b, ha, hb, hab, hx⟩, ⟨a', b', ha', hb', hab', hy⟩⟩
    have hc' := hc 0
    fin_cases e <;> fin_cases e' <;>
      first
        | exact absurd rfl h
        | (cases pos <;> simp at hc' <;> done)
        | (simp [Prod.ext_iff] at hx hy ⊢
           constructor <;>
             first
               | (left; constructor <;> linarith)
               | (right; constructor <;> linarith))
  quad_edge c e h1 h2 := by
    have hsub : ∀ z ∈ convexHull ℝ ({(0, 0), (2, 2), (2, 0), (0, 2)} : Set (ℝ × ℝ)),
        (0 ≤ z.1 ∧ z.1 ≤ 2) ∧ (0 ≤ z.2 ∧ z.2 ≤ 2) := by
      intro z hz
      refine convexHull_min (t := {z : ℝ × ℝ | (0 ≤ z.1 ∧ z.1 ≤ 2) ∧ (0 ≤ z.2 ∧ z.2 ≤ 2)})
        ?_ ?_ hz
      · rintro w (rfl | rfl | rfl | rfl) <;> norm_num
      · rintro u ⟨⟨h1, h2⟩, h3, h4⟩ v ⟨⟨h5, h6⟩, h7, h8⟩ a b ha hb hab
        obtain rfl : a = 1 - b := by linarith
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> (simp; nlinarith)
    rintro ⟨x, y⟩ ⟨hq, ⟨a, b, ha, hb, hab, hy⟩⟩
    have hbox := hsub (x, y) (by
      refine convexHull_mono ?_ hq
      cases pos <;> intro w <;> simp <;> tauto)
    fin_cases e <;> cases pos <;> simp at h1 h2 <;>
      (simp [Prod.ext_iff] at hy hbox ⊢
       obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hbox
       obtain ⟨hx', hy'⟩ := hy
       rcases hb.eq_or_lt with hb0 | hb0
       · subst hb0
         norm_num at hab
         subst hab
         norm_num at hx' hy'
         subst hx' hy'
         first
           | linarith
           | norm_num
       · rcases ha.eq_or_lt with ha0 | ha0
         · subst ha0
           norm_num at hab
           subst hab
           norm_num at hx' hy'
           subst hx' hy'
           first
             | linarith
             | norm_num
         · exfalso
           linarith)
  quad_quad c c' h := absurd (Subsingleton.elim c c') h

/-- The real point with the given integer coordinates. -/
noncomputable def intPoint (z : ℤ × ℤ) : ℝ × ℝ :=
  ((z.1 : ℝ), (z.2 : ℝ))

/-- Different integer coordinates give different points. -/
theorem intPoint_injective : Function.Injective intPoint := fun z w h => by
  simpa [intPoint, Prod.ext_iff] using h

/-- Twice the oriented area of a triangle with integer corners. -/
def intArea (P Q R : ℤ × ℤ) : ℤ :=
  (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)

/-- A criterion, to be computed, for two segments with integer ends to meet only in a common
end: the second lies on one side of the line of the first, or they leave a common end in
different directions. -/
def Apart (P Q R S : ℤ × ℤ) : Prop :=
  0 < intArea P Q R ∧ 0 < intArea P Q S ∨ intArea P Q R < 0 ∧ intArea P Q S < 0 ∨
    P = R ∧ intArea P Q S ≠ 0 ∨ P = S ∧ intArea P Q R ≠ 0 ∨ Q = R ∧ intArea Q P S ≠ 0 ∨
      Q = S ∧ intArea Q P R ≠ 0

instance (P Q R S : ℤ × ℤ) : Decidable (Apart P Q R S) := by
  unfold Apart
  infer_instance

/-- Segments that pass the criterion meet only in common ends. -/
theorem segment_meet_of_apart {P Q R S : ℤ × ℤ} (h : Apart P Q R S) :
    segment ℝ (intPoint P) (intPoint Q) ∩ segment ℝ (intPoint R) (intPoint S) ⊆
      ({intPoint P, intPoint Q} : Set (ℝ × ℝ)) ∩ {intPoint R, intPoint S} := by
  rintro x ⟨hx, hy⟩
  have turn : ∀ {A B C : ℤ × ℤ}, intArea A B C ≠ 0 →
      ((intPoint B).1 - (intPoint A).1) * ((intPoint C).2 - (intPoint A).2) -
        ((intPoint B).2 - (intPoint A).2) * ((intPoint C).1 - (intPoint A).1) ≠ 0 := by
    intro A B C hA e
    refine hA ?_
    simp only [intPoint] at e
    unfold intArea
    exact_mod_cast e
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩
  · have e1 : (0 : ℝ) < intArea P Q R := by exact_mod_cast h1
    have e2 : (0 : ℝ) < intArea P Q S := by exact_mod_cast h2
    refine (GlFoam.LadderGeometry.segment_disjoint_of_separated
      (-((Q.2 : ℝ) - P.2)) ((Q.1 : ℝ) - P.1) ?_ ?_ ?_ ?_ hx hy).elim <;>
      simp [intPoint, intArea] at e1 e2 ⊢ <;> linarith
  · have e1 : (intArea P Q R : ℝ) < 0 := by exact_mod_cast h1
    have e2 : (intArea P Q S : ℝ) < 0 := by exact_mod_cast h2
    refine (GlFoam.LadderGeometry.segment_disjoint_of_separated
      ((Q.2 : ℝ) - P.2) (-((Q.1 : ℝ) - P.1)) ?_ ?_ ?_ ?_ hx hy).elim <;>
      simp [intPoint, intArea] at e1 e2 ⊢ <;> linarith
  · obtain rfl := GlFoam.LadderGeometry.segment_meet_of_turn (turn h1) hx hy
    simp
  · rw [segment_symm] at hy
    obtain rfl := GlFoam.LadderGeometry.segment_meet_of_turn (turn h1) hx hy
    simp
  · rw [segment_symm] at hx
    obtain rfl := GlFoam.LadderGeometry.segment_meet_of_turn (turn h1) hx hy
    simp
  · rw [segment_symm] at hx hy
    obtain rfl := GlFoam.LadderGeometry.segment_meet_of_turn (turn h1) hx hy
    simp

/-- A criterion, to be computed, for a segment to meet a box only in one of four given points:
a linear form is at most `m` on the box, at least `m` at both ends of the segment, greater at one
of them, and an end where it equals `m` is one of the points. -/
def OutsideBox (K : List (ℤ × ℤ)) (P Q : ℤ × ℤ) (α β m : ℤ) : Prop :=
  (∀ z ∈ K, α * z.1 + β * z.2 ≤ m) ∧ m ≤ α * P.1 + β * P.2 ∧ m ≤ α * Q.1 + β * Q.2 ∧
    (m < α * P.1 + β * P.2 ∧ (m = α * Q.1 + β * Q.2 → Q ∈ K) ∨
      m < α * Q.1 + β * Q.2 ∧ (m = α * P.1 + β * P.2 → P ∈ K))

instance (K : List (ℤ × ℤ)) (P Q : ℤ × ℤ) (α β m : ℤ) : Decidable (OutsideBox K P Q α β m) := by
  unfold OutsideBox
  infer_instance

/-- A segment that passes the criterion for a box meets it only at corners that are its ends. -/
theorem hull_inter_segment_of_outside {K : List (ℤ × ℤ)} {P Q : ℤ × ℤ} {α β m : ℤ}
    (h : OutsideBox K P Q α β m) :
    convexHull ℝ (intPoint '' {z | z ∈ K}) ∩ segment ℝ (intPoint P) (intPoint Q) ⊆
      (intPoint '' {z | z ∈ K}) ∩ {intPoint P, intPoint Q} := by
  obtain ⟨hK, hP, hQ, hside⟩ := h
  rintro x ⟨hx, a, b, ha, hb, hab, rfl⟩
  have hm : ∀ z ∈ convexHull ℝ (intPoint '' {z | z ∈ K}),
      (α : ℝ) * z.1 + (β : ℝ) * z.2 ≤ m := by
    intro z hz
    refine convexHull_min (t := {z : ℝ × ℝ | (α : ℝ) * z.1 + (β : ℝ) * z.2 ≤ m}) ?_ ?_ hz
    · rintro w ⟨k, hk, rfl⟩
      simp only [Set.mem_ofPred_eq, intPoint]
      exact_mod_cast hK k hk
    · intro u hu v hv c d hc hd hcd
      simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul] at hu hv ⊢
      have hsum : c * (m : ℝ) + d * m = m := by rw [← add_mul, hcd, one_mul]
      nlinarith [mul_le_mul_of_nonneg_left hu hc, mul_le_mul_of_nonneg_left hv hd]
  have h0 := hm _ hx
  obtain rfl : a = 1 - b := by linarith
  have hP' : (m : ℝ) ≤ α * P.1 + β * P.2 := by exact_mod_cast hP
  have hQ' : (m : ℝ) ≤ α * Q.1 + β * Q.2 := by exact_mod_cast hQ
  simp only [intPoint, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul] at h0
  rcases hside with ⟨hs, hmem⟩ | ⟨hs, hmem⟩
  · have hs' : (m : ℝ) < α * P.1 + β * P.2 := by exact_mod_cast hs
    obtain rfl : b = 1 := by nlinarith
    have hq : m = α * Q.1 + β * Q.2 := by
      refine le_antisymm hQ ?_
      norm_num at h0
      exact_mod_cast h0
    simp only [sub_self, zero_smul, one_smul, zero_add]
    exact ⟨⟨Q, hmem hq, rfl⟩, .inr rfl⟩
  · have hs' : (m : ℝ) < α * Q.1 + β * Q.2 := by exact_mod_cast hs
    obtain rfl : b = 0 := by nlinarith
    have hp : m = α * P.1 + β * P.2 := by
      refine le_antisymm hP ?_
      norm_num at h0
      exact_mod_cast h0
    simp only [sub_zero, zero_smul, one_smul, add_zero]
    exact ⟨⟨P, hmem hp, rfl⟩, .inl rfl⟩

/-- The starts of the segments of two overlapping circles: five segments each. -/
def overlapTail : Fin 10 → ℤ × ℤ :=
  ![(0, 0), (2, 2), (6, 2), (8, 0), (4, -3), (2, 0), (0, 2), (4, 6), (8, 2), (6, 0)]

/-- The ends of the segments of two overlapping circles. -/
def overlapHead : Fin 10 → ℤ × ℤ :=
  ![(2, 2), (6, 2), (8, 0), (4, -3), (0, 0), (0, 2), (4, 6), (8, 2), (6, 0), (2, 0)]

/-- The corners of the squares in which two overlapping circles cross. -/
def overlapCorners : Fin 2 → List (ℤ × ℤ) :=
  ![[(0, 0), (2, 2), (2, 0), (0, 2)], [(6, 2), (8, 0), (8, 2), (6, 0)]]

/-- Two segments of the overlapping circles cross at a crossing or pass the criterion for
segments. -/
theorem overlap_apart : ∀ e e' : Fin 10, e ≠ e' →
    (e = 0 ∧ e' = 5 ∨ e = 5 ∧ e' = 0 ∨ e = 2 ∧ e' = 8 ∨ e = 8 ∧ e' = 2) ∨
      Apart (overlapTail e) (overlapHead e) (overlapTail e') (overlapHead e') ∨
      Apart (overlapTail e') (overlapHead e') (overlapTail e) (overlapHead e) := by
  decide +kernel

/-- A segment away from a crossing passes the criterion for the square of that crossing. -/
theorem overlap_outside : ∀ (c : Fin 2) (e : Fin 10),
    e ≠ ![0, 2] c → e ≠ ![5, 8] c →
      ∃ t ∈ [((1 : ℤ), (0 : ℤ), (2 : ℤ)), (1, 0, 8), (-1, 0, 0), (-1, 0, -6), (0, 1, 2), (0, -1,
          0)],
        OutsideBox (overlapCorners c) (overlapTail e) (overlapHead e) t.1 t.2.1 t.2.2 := by
  decide +kernel

/-- Two circles, of colours `a` and `b`, that cross twice, the first lying over the second: at the
first crossing, a positive one, the first comes from the lower left, and at the second, a
negative one, from the lower right. -/
noncomputable abbrev overlap (a b : ℕ) (ha : 0 < a) (hb : 0 < b) : DrawnDiagram where
  numEdges := 10
  tail e := intPoint (overlapTail e)
  head e := intPoint (overlapHead e)
  colour e := if (e : ℕ) < 5 then a else b
  colour_pos e := by split_ifs <;> assumption
  tail_ne_head e := intPoint_injective.ne (by fin_cases e <;> decide)
  existsUnique_next e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    fin_cases e <;> decide
  existsUnique_prev e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    fin_cases e <;> decide
  colour_next e e' h := by
    have key : ∀ e e' : Fin 10, overlapTail e' = overlapHead e →
        ((e' : ℕ) < 5 ↔ (e : ℕ) < 5) := by decide +kernel
    simp only [key e e' (intPoint_injective h)]
  numCrossings := 2
  overEdge := ![0, 2]
  underEdge := ![5, 8]
  crossing_injective := by decide
  crosses c := by
    fin_cases c
    · refine ⟨by simp [det2, intPoint, overlapTail, overlapHead], (1, 1), ?_, ?_⟩ <;>
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩ <;>
          simp [intPoint, overlapTail, overlapHead]
    · refine ⟨by simp [det2, intPoint, overlapTail, overlapHead]; norm_num, (7, 1), ?_, ?_⟩ <;>
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩ <;>
          simp [intPoint, overlapTail, overlapHead] <;> norm_num
  meet e e' h hc := by
    rcases overlap_apart e e' h with h' | h' | h'
    · exfalso
      have h0 := hc 0
      have h1 := hc 1
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp at h0 h1
    · exact segment_meet_of_apart h'
    · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact segment_meet_of_apart h'
  quad_edge c e h1 h2 := by
    obtain ⟨t, -, ht⟩ := overlap_outside c e h1 h2
    have hset : ∀ c : Fin 2, intPoint '' {z | z ∈ overlapCorners c} =
        ({intPoint (overlapTail (![0, 2] c)), intPoint (overlapHead (![0, 2] c)),
          intPoint (overlapTail (![5, 8] c)), intPoint (overlapHead (![5, 8] c))} :
          Set (ℝ × ℝ)) := by
      intro c
      have hl : overlapCorners c = [overlapTail (![0, 2] c), overlapHead (![0, 2] c),
          overlapTail (![5, 8] c), overlapHead (![5, 8] c)] := by
        revert c
        decide
      rw [hl]
      ext x
      simp [eq_comm]
    have := hull_inter_segment_of_outside ht
    rw [hset c] at this
    exact this
  quad_quad c c' h := by
    have left : ∀ z ∈ convexHull ℝ ({intPoint (0, 0), intPoint (2, 2), intPoint (2, 0),
        intPoint (0, 2)} : Set (ℝ × ℝ)), z.1 ≤ 2 := fun z hz => by
      refine convexHull_min (t := {z : ℝ × ℝ | z.1 ≤ 2}) ?_ ?_ hz
      · rintro w (rfl | rfl | rfl | rfl) <;> norm_num [intPoint]
      · intro u hu v hv c d hc hd hcd
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hu hv ⊢
        nlinarith [mul_le_mul_of_nonneg_left hu hc, mul_le_mul_of_nonneg_left hv hd]
    have right : ∀ z ∈ convexHull ℝ ({intPoint (6, 2), intPoint (8, 0), intPoint (8, 2),
        intPoint (6, 0)} : Set (ℝ × ℝ)), 6 ≤ z.1 := fun z hz => by
      refine convexHull_min (t := {z : ℝ × ℝ | 6 ≤ z.1}) ?_ ?_ hz
      · rintro w (rfl | rfl | rfl | rfl) <;> norm_num [intPoint]
      · intro u hu v hv c d hc hd hcd
        simp only [Set.mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hu hv ⊢
        nlinarith [mul_le_mul_of_nonneg_left hu hc, mul_le_mul_of_nonneg_left hv hd]
    rintro z ⟨hz, hz'⟩
    fin_cases c <;> fin_cases c' <;>
      first
        | exact absurd rfl h
        | (simp [overlapTail, overlapHead] at hz hz'
           exfalso
           first
             | linarith [left z hz, right z hz']
             | linarith [left z hz', right z hz])

/-- Four corners may be listed starting with the third. -/
theorem corners_swap (w x y z : ℝ × ℝ) : ({w, x, y, z} : Set (ℝ × ℝ)) = {y, z, w, x} := by
  ext p
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Two circles of colours `a` and `b` that cross twice: linked, with both crossings positive,
or, as in `overlap`, one lying over the other. -/
noncomputable abbrev twoCircles (linked : Bool) (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    DrawnDiagram :=
  { overlap a b ha hb with
    overEdge := ![0, if linked then 8 else 2]
    underEdge := ![5, if linked then 2 else 8]
    crossing_injective :=
      (by decide : ∀ l : Bool, Function.Injective (Sum.elim
        (![0, if l then 8 else 2] : Fin 2 → Fin 10) ![5, if l then 2 else 8])) linked
    crosses := fun c => by
      cases linked
      · exact (overlap a b ha hb).crosses c
      fin_cases c
      · exact (overlap a b ha hb).crosses 0
      · obtain ⟨h1, h2⟩ := (overlap a b ha hb).crosses 1
        refine ⟨?_, by rwa [Set.inter_comm]⟩
        simp only [det2] at h1 ⊢
        intro h
        apply h1
        linarith!
    meet := fun e e' h hc => (overlap a b ha hb).meet e e' h fun c => by
      cases linked
      · exact hc c
      fin_cases c
      · exact hc 0
      · exact ⟨fun x => (hc 1).2 ⟨x.2, x.1⟩, fun x => (hc 1).1 ⟨x.2, x.1⟩⟩
    quad_edge := fun c e h1 h2 => by
      cases linked
      · exact (overlap a b ha hb).quad_edge c e h1 h2
      fin_cases c
      · exact (overlap a b ha hb).quad_edge 0 e h1 h2
      · have := (overlap a b ha hb).quad_edge 1 e h2 h1
        rwa [corners_swap] at this
    quad_quad := fun c c' h => by
      cases linked
      · exact (overlap a b ha hb).quad_quad c c' h
      fin_cases c <;> fin_cases c'
      · exact absurd rfl h
      · have := (overlap a b ha hb).quad_quad 0 1 Fin.zero_ne_one
        rwa [corners_swap (intPoint (overlapTail (![0, 2] 1)))] at this
      · have := (overlap a b ha hb).quad_quad 1 0 Fin.zero_ne_one.symm
        rwa [corners_swap (intPoint (overlapTail (![0, 2] 1)))] at this
      · exact absurd rfl h }

end GlFoam.Witness
