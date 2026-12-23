/-
Standard diagrams of the two sides of a saddle.
-/
import Canon.Lemmas.FloerLinks.MorseFlat.SaddleStep
import Canon.Lemmas.FloerLinks.MoveStep.Placement.ArcIndex
import Canon.Lemmas.FloerLinks.MoveStep.Placement.Collar
import Canon.Lemmas.FoamCategories.Lasagna.Insertion
import Canon.Lemmas.LinkPoly.FoamEvaluation.ExampleDiagrams

/-!
# Standard diagrams of a saddle

The two insides of a saddle on the square with corners `(±1, ±1)` in the disc of radius five are
closed up outside by two bends, run in either sense.  They have no crossings, agree outside the
disc, and inside are two arcs with the ends joined in the two ways.

## Main definitions

* `FloerLinks.MorseFlat.standardSquare`: the square and the four points of the rim.
* `FloerLinks.MorseFlat.saddleDiagram`: the diagrams.
* `FloerLinks.MorseFlat.exchangeExits`: the change of the ends of the arcs.

## Main results

* `FloerLinks.MorseFlat.agreeOutside_saddleDiagram`: they agree outside.
* `FloerLinks.MorseFlat.isArcIndex_saddleDiagram`: their arcs.
* `FloerLinks.MorseFlat.rimPoint_saddleDiagram`: the ends are exchanged.
-/

open Set GlFoam GlFoam.Witness FoamCat
open FloerLinks.MovePlacement (IsArcIndex)

noncomputable section

namespace FloerLinks.MorseFlat

/-- The square with corners `(±1, ±1)` and the points `(±3, ±4)`. -/
def standardSquare : SquareInDisc where
  lam := 1
  u := 3
  v := 4
  r := 5
  lam_pos := one_pos
  two_lam_le := by norm_num
  u_le := by norm_num
  r_pos := by norm_num
  sq_add_sq := by norm_num

/-- The coordinates of the points with an index. -/
def squareIndexPoint (i : Fin 4 × Bool) : ℤ × ℤ :=
  if i.2 then ![(3, 4), (-3, 4), (-3, -4), (3, -4)] i.1
  else ![(1, 1), (-1, 1), (-1, -1), (1, -1)] i.1

theorem point_standardSquare (i : Fin 4 × Bool) :
    standardSquare.point i = intPoint (squareIndexPoint i) := by
  obtain ⟨j, b⟩ := i
  fin_cases j <;> cases b <;>
    simp [standardSquare, SquareInDisc.point, SquareInDisc.rimPoint, SquareInDisc.squareCorner,
      squareIndexPoint, intPoint]

/-- The ends of the two bends outside, run to close up the insides run in the sense `b`. -/
def bendEnds (b : Bool) : Fin 4 → (ℤ × ℤ) × (ℤ × ℤ) :=
  if b then ![((3, -4), (9, 0)), ((9, 0), (3, 4)), ((-3, 4), (-9, 0)), ((-9, 0), (-3, -4))]
  else ![((3, 4), (9, 0)), ((9, 0), (3, -4)), ((-3, -4), (-9, 0)), ((-9, 0), (-3, 4))]

/-- The ends of the segments of a standard diagram. -/
def saddleEnds (b u : Bool) : (Fin 4 ⊕ Fin 2) ⊕ Fin 4 → (ℤ × ℤ) × (ℤ × ℤ) :=
  Sum.elim (fun e => (squareIndexPoint (tailIndex b e), squareIndexPoint (headIndex b u e)))
    (bendEnds b)

/-- The segments of a standard diagram, numbered. -/
def saddleEdge (e : Fin 10) : (Fin 4 ⊕ Fin 2) ⊕ Fin 4 :=
  ![.inl (.inl 0), .inl (.inl 1), .inl (.inl 2), .inl (.inl 3), .inl (.inr 0), .inl (.inr 1),
    .inr 0, .inr 1, .inr 2, .inr 3] e

theorem saddleEdge_bijective : Function.Bijective saddleEdge := by decide

theorem saddleEdge_spec : ∀ b u,
    (∀ e, (saddleEnds b u (saddleEdge e)).1 ≠ (saddleEnds b u (saddleEdge e)).2) ∧
    (∀ e, ∃ e', (saddleEnds b u (saddleEdge e')).1 = (saddleEnds b u (saddleEdge e)).2 ∧
      ∀ f, (saddleEnds b u (saddleEdge f)).1 = (saddleEnds b u (saddleEdge e)).2 → f = e') ∧
    (∀ e, ∃ e', (saddleEnds b u (saddleEdge e')).2 = (saddleEnds b u (saddleEdge e)).1 ∧
      ∀ f, (saddleEnds b u (saddleEdge f)).2 = (saddleEnds b u (saddleEdge e)).1 → f = e') ∧
    ∀ e e', e ≠ e' → Apart (saddleEnds b u (saddleEdge e)).1 (saddleEnds b u (saddleEdge e)).2
        (saddleEnds b u (saddleEdge e')).1 (saddleEnds b u (saddleEdge e')).2 ∨
      Apart (saddleEnds b u (saddleEdge e')).1 (saddleEnds b u (saddleEdge e')).2
        (saddleEnds b u (saddleEdge e)).1 (saddleEnds b u (saddleEdge e)).2 := by
  decide +kernel

/-- A side of a saddle, closed up outside. -/
abbrev saddleDiagram (b u : Bool) : DrawnDiagram where
  numEdges := 10
  tail e := intPoint (saddleEnds b u (saddleEdge e)).1
  head e := intPoint (saddleEnds b u (saddleEdge e)).2
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := intPoint_injective.ne ((saddleEdge_spec b u).1 e)
  existsUnique_next e := by
    obtain ⟨e', h, hu⟩ := (saddleEdge_spec b u).2.1 e
    exact ⟨e', congrArg intPoint h, fun f hf => hu f (intPoint_injective hf)⟩
  existsUnique_prev e := by
    obtain ⟨e', h, hu⟩ := (saddleEdge_spec b u).2.2.1 e
    exact ⟨e', congrArg intPoint h, fun f hf => hu f (intPoint_injective hf)⟩
  colour_next _ _ _ := rfl
  numCrossings := 0
  overEdge := Fin.elim0
  underEdge := Fin.elim0
  crossing_injective := by decide
  crosses c := c.elim0
  meet e e' h _ := by
    rcases (saddleEdge_spec b u).2.2.2 e e' h with h' | h'
    · exact segment_meet_of_apart h'
    · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact segment_meet_of_apart h'
  quad_edge c := c.elim0
  quad_quad c := c.elim0

variable (b u : Bool)

theorem crossingsApart_saddleDiagram : CrossingsApart (saddleDiagram b u) :=
  fun _ _ _ => Or.inl fun c => c.elim0

/-- The disc of the standard square. -/
abbrev saddleDisc : Set (ℝ × ℝ) := FoamCat.roundDisc 0 standardSquare.r

/-- A bend meets the disc in no interior point and starts or ends outside. -/
theorem bend_outside (k : Fin 4) :
    segment ℝ (intPoint (bendEnds b k).1) (intPoint (bendEnds b k).2) ∩ interior saddleDisc = ∅ ∧
      ¬(intPoint (bendEnds b k).1 ∈ saddleDisc ∧ intPoint (bendEnds b k).2 ∈ saddleDisc) := by
  constructor
  · refine eq_empty_iff_forall_notMem.2 fun p ⟨hp, hint⟩ => ?_
    have hlt :=
      (mem_interior_iff_discFun (show standardSquare.r ≠ 0 by simp [standardSquare])).1 hint
    rw [segment_eq_image] at hp
    obtain ⟨t, ⟨h₀, h₁⟩, rfl⟩ := hp
    revert hlt
    cases b <;> fin_cases k <;>
      simp [bendEnds, intPoint, discFun, standardSquare] <;> nlinarith
  · cases b <;> fin_cases k <;>
      norm_num [bendEnds, intPoint, roundDisc, standardSquare]

theorem inside_mem (e : Fin 4 ⊕ Fin 2) :
    intPoint (saddleEnds b u (.inl e)).1 ∈ saddleDisc ∧
      intPoint (saddleEnds b u (.inl e)).2 ∈ saddleDisc := by
  simp only [saddleEnds, Sum.elim_inl, ← point_standardSquare]
  exact ⟨standardSquare.point_mem_disc _, standardSquare.point_mem_disc _⟩

theorem inDisc_saddleDiagram (e : Fin 10) :
    InDisc (saddleDiagram b u) saddleDisc e ↔ ∃ x, saddleEdge e = .inl x := by
  rcases h : saddleEdge e with x | k
  · refine iff_of_true ?_ ⟨x, rfl⟩
    show intPoint (saddleEnds b u (saddleEdge e)).1 ∈ _ ∧
      intPoint (saddleEnds b u (saddleEdge e)).2 ∈ _
    rw [h]
    exact inside_mem b u x
  · refine iff_of_false (fun hin => ?_) (by simp)
    have : intPoint (saddleEnds b u (saddleEdge e)).1 ∈ saddleDisc ∧
        intPoint (saddleEnds b u (saddleEdge e)).2 ∈ saddleDisc := hin
    rw [h] at this
    exact (bend_outside b k).2 this

/-- Inside are the chords and sides of the standard square. -/
theorem discSegments_saddleDiagram :
    discSegments (saddleDiagram b u) saddleDisc =
      range fun e => ((standardSquare.inside b u).tail e, (standardSquare.inside b u).head e) := by
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨y, hy⟩ := (inDisc_saddleDiagram b u e).1 he
    exact ⟨y, by simp [hy, saddleEnds, SquareInDisc.inside, point_standardSquare]⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨e, he⟩ := saddleEdge_bijective.2 (.inl y)
    exact ⟨e, (inDisc_saddleDiagram b u e).2 ⟨y, he⟩,
      by simp [he, saddleEnds, SquareInDisc.inside, point_standardSquare]⟩

theorem fitsDisc_saddleDiagram : FitsDisc (saddleDiagram b u) saddleDisc 0 :=
  ⟨le_rfl, fun e => (em (InDisc (saddleDiagram b u) saddleDisc e)).imp_right fun he => by
    rcases h : saddleEdge e with x | k
    · exact absurd ((inDisc_saddleDiagram b u e).2 ⟨x, h⟩) he
    · show segment ℝ (intPoint (saddleEnds b u (saddleEdge e)).1)
        (intPoint (saddleEnds b u (saddleEdge e)).2) ∩ _ = ∅
      rw [h]
      exact (bend_outside b k).1, fun c => c.elim0, fun c => c.elim0⟩

/-- **The two sides agree outside.** -/
theorem agreeOutside_saddleDiagram :
    AgreeOutside (saddleDiagram b false) (saddleDiagram b true) saddleDisc 0 := by
  refine ⟨strictConvex_roundDisc _ _, isCompact_roundDisc _ _,
    ⟨0, lt_mem_interior (by simp [standardSquare])⟩, fun _ => rfl, fun _ => rfl,
    fitsDisc_saddleDiagram b _, fitsDisc_saddleDiagram b _, ?_, fun c => c.elim0⟩
  ext x
  constructor <;> rintro ⟨e, he, rfl⟩ <;>
    refine ⟨e, fun h => he ?_, ?_⟩ <;>
    first
      | exact (inDisc_saddleDiagram b _ e).2 ((inDisc_saddleDiagram b _ e).1 h)
      | (rcases h : saddleEdge e with x | k
         · exact absurd ((inDisc_saddleDiagram b _ e).2 ⟨x, h⟩) he
         · simp [h, saddleEnds])

theorem touchesRimAtEnds_saddleDiagram : TouchesRimAtEnds (saddleDiagram b u) saddleDisc := by
  have table : ∀ b u, ∀ e : Fin 10, ∀ x, saddleEdge e = .inl x →
      ((tailIndex b x).2 = false ∨ ∃ e' k, saddleEdge e' = .inr k ∧
        (saddleEnds b u (.inr k)).2 = (saddleEnds b u (saddleEdge e)).1) ∧
      ((headIndex b u x).2 = false ∨ ∃ e' k, saddleEdge e' = .inr k ∧
        (saddleEnds b u (.inr k)).1 = (saddleEnds b u (saddleEdge e)).2) := by
    decide +kernel
  intro e he
  obtain ⟨x, hx⟩ := (inDisc_saddleDiagram b u e).1 he
  have hint : ∀ i : Fin 4 × Bool, i.2 = false →
      intPoint (squareIndexPoint i) ∈ interior saddleDisc := fun i hi =>
    point_standardSquare i ▸ (standardSquare.point_mem_interior_iff i).2 hi
  have hbend : ∀ e' k, saddleEdge e' = .inr k → ¬InDisc (saddleDiagram b u) saddleDisc e' :=
    fun e' k hk hin => by
      obtain ⟨y, hy⟩ := (inDisc_saddleDiagram b u e').1 hin
      simp [hk] at hy
  refine ⟨(table b u e x hx).1.imp (fun h => ?_) ?_, (table b u e x hx).2.imp (fun h => ?_) ?_⟩
  · simpa [hx, saddleEnds] using hint _ h
  · rintro ⟨e', k, hk, h⟩
    exact ⟨e', hbend e' k hk, by simp [hk, h]⟩
  · simpa [hx, saddleEnds] using hint _ h
  · rintro ⟨e', k, hk, h⟩
    exact ⟨e', hbend e' k hk, by simp [hk, h]⟩

/-- The segments of an arc: the chord in, the side, the chord out. -/
def saddleArc (b u : Bool) (i : Fin 2) : ℕ → Fin 10
  | 0 => Fin.castLE (by norm_num) (source b i)
  | 1 => Fin.natAdd 4 (Fin.castLE (by norm_num : 2 ≤ 6) i)
  | _ => Fin.castLE (by norm_num) (partner u (source b i))

/-- The arcs as a table. -/
theorem saddleArc_spec : ∀ b u, ∀ i : Fin 2,
    (∀ k : Fin 3, ∃ x, saddleEdge (saddleArc b u i k) = .inl x) ∧
    (∀ e x, saddleEdge e = .inl x → (saddleEnds b u (saddleEdge e)).2 ≠
      (saddleEnds b u (saddleEdge (saddleArc b u i 0))).1) ∧
    (∀ k : Fin 2, (saddleEnds b u (saddleEdge (saddleArc b u i (k + 1 : ℕ)))).1 =
      (saddleEnds b u (saddleEdge (saddleArc b u i k))).2) ∧
    (∀ e x, saddleEdge e = .inl x → (saddleEnds b u (saddleEdge e)).1 ≠
      (saddleEnds b u (saddleEdge (saddleArc b u i 2))).2) ∧
    ∀ j : Fin 2, ∀ k l : Fin 3, saddleArc b u i k = saddleArc b u j l → i = j ∧ k = l := by
  decide +kernel

theorem saddleArc_cover : ∀ b u, ∀ e : Fin 10, ∀ x, saddleEdge e = .inl x →
    ∃ i : Fin 2, ∃ k : Fin 3, saddleArc b u i k = e := by
  decide +kernel

/-- **The inside is two arcs.** -/
theorem isArcIndex_saddleDiagram :
    IsArcIndex (saddleDiagram b u) saddleDisc (fun _ => 3) (saddleArc b u) := by
  have hin : ∀ i, ∀ k < 3, InDisc (saddleDiagram b u) saddleDisc (saddleArc b u i k) :=
    fun i k hk => (inDisc_saddleDiagram b u _).2 ((saddleArc_spec b u i).1 ⟨k, hk⟩)
  refine ⟨fun _ => by norm_num, hin, fun i => ⟨hin i 0 (by norm_num), fun e he hn => ?_⟩,
    fun i k hk => congrArg intPoint ((saddleArc_spec b u i).2.2.1 ⟨k, by omega⟩),
    fun i => ⟨hin i 2 (by norm_num), fun e he hn => ?_⟩, fun e he => ?_, fun i j k hk l hl h => ?_⟩
  · obtain ⟨x, hx⟩ := (inDisc_saddleDiagram b u e).1 hn
    exact (saddleArc_spec b u i).2.1 e x hx (intPoint_injective he)
  · obtain ⟨x, hx⟩ := (inDisc_saddleDiagram b u e).1 hn
    exact (saddleArc_spec b u i).2.2.2.1 e x hx (intPoint_injective he)
  · obtain ⟨x, hx⟩ := (inDisc_saddleDiagram b u e).1 he
    obtain ⟨i, k, hk⟩ := saddleArc_cover b u e x hx
    exact ⟨i, k, k.2, hk⟩
  · simpa [Fin.ext_iff] using (saddleArc_spec b u i).2.2.2.2 j ⟨k, hk⟩ ⟨l, hl⟩ h

/-- The exchange of the exits of two arcs. -/
def exchangeExits : Equiv.Perm (Fin 2 × Bool) where
  toFun x := (if x.2 then 1 - x.1 else x.1, x.2)
  invFun x := (if x.2 then 1 - x.1 else x.1, x.2)
  left_inv := by decide
  right_inv := by decide

theorem exchangeExits_snd (x : Fin 2 × Bool) : (exchangeExits x).2 = x.2 := rfl

/-- **The ends of the arcs after the saddle are those before with the exits exchanged.** -/
theorem rimPoint_saddleDiagram (x : Fin 2 × Bool) :
    (isArcIndex_saddleDiagram b true).rimPoint x =
      (isArcIndex_saddleDiagram b false).rimPoint (exchangeExits x) := by
  have table : ∀ b, ∀ i : Fin 2,
      (saddleEnds b true (saddleEdge (saddleArc b true i 0))).1 =
        (saddleEnds b false (saddleEdge (saddleArc b false i 0))).1 ∧
      (saddleEnds b true (saddleEdge (saddleArc b true i 2))).2 =
        (saddleEnds b false (saddleEdge (saddleArc b false (1 - i) 2))).2 := by
    decide +kernel
  obtain ⟨i, _ | _⟩ := x
  · exact congrArg intPoint (table b i).1
  · exact congrArg intPoint (table b i).2

end FloerLinks.MorseFlat

end
