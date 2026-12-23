/-
A curl whose loop turns right, in the standard position.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.StandardCurl

/-!
# A curl turning right

The standard curl mirrored in the middle line of its disc: the strand runs from the upper right to
the lower right and the loop, still round the left side, turns right.  The two segments outside
are those of the standard curl, run the other way.

* `FloerLinks.RightCurl.curl`, `FloerLinks.RightCurl.strand`: the two diagrams.
* `FloerLinks.RightCurl.agreeOutside`: they agree outside the disc.
* `FloerLinks.RightCurl.isMoveShape_strand`, `FloerLinks.RightCurl.isMoveShape_curl`: they
  are one arc, without a crossing and with one.
-/

open GlFoam GlFoam.Witness FoamCat

namespace FloerLinks.RightCurl

open FoamCat.StandardCurl (disc curlPoints strandPoints segment_outside)

/-- The mirror image in the middle line of the disc. -/
def mirrored (p : ℤ × ℤ) : ℤ × ℤ := (p.1, 4 - p.2)

/-- Two segments of the curl are the two of the crossing or pass the criterion for segments. -/
theorem curl_apart : ∀ (e e' : Fin 6), e ≠ e' →
    (e = 0 ∧ e' = 3 ∨ e = 3 ∧ e' = 0) ∨
      Apart (mirrored (curlPoints e)) (mirrored (curlPoints (e + 1))) (mirrored (curlPoints e'))
          (mirrored (curlPoints (e' + 1))) ∨
      Apart (mirrored (curlPoints e')) (mirrored (curlPoints (e' + 1))) (mirrored (curlPoints e))
          (mirrored (curlPoints (e + 1))) := by
  decide +kernel

/-- The other segments pass the criterion for the square of the crossing. -/
theorem curl_outside : ∀ (e : Fin 6), e ≠ 0 → e ≠ 3 →
    ∃ t ∈ [((-1 : ℤ), (0 : ℤ), (0 : ℤ)), (1, 0, 4)],
      OutsideBox [(0, 0), (4, 4), (4, 0), (0, 4)] (mirrored (curlPoints e))
        (mirrored (curlPoints (e + 1))) t.1 t.2.1 t.2.2 := by
  decide +kernel

/-- The segments of the strand pass the criterion for segments. -/
theorem strand_apart : ∀ (e e' : Fin 5), e ≠ e' →
    Apart (mirrored (strandPoints e)) (mirrored (strandPoints (e + 1)))
        (mirrored (strandPoints e')) (mirrored (strandPoints (e' + 1))) ∨
      Apart (mirrored (strandPoints e')) (mirrored (strandPoints (e' + 1)))
        (mirrored (strandPoints e)) (mirrored (strandPoints (e + 1))) := by
  decide +kernel

/-- The strand, closed outside the disc. -/
noncomputable abbrev strand : DrawnDiagram where
  numEdges := 5
  tail e := intPoint (mirrored (strandPoints e))
  head e := intPoint (mirrored (strandPoints (e + 1)))
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := intPoint_injective.ne (by fin_cases e <;> decide)
  existsUnique_next e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    fin_cases e <;> decide
  existsUnique_prev e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    fin_cases e <;> decide
  colour_next _ _ _ := rfl
  numCrossings := 0
  overEdge := Fin.elim0
  underEdge := Fin.elim0
  crossing_injective := by decide
  crosses c := c.elim0
  meet e e' h _ := by
    rcases strand_apart e e' h with h' | h'
    · exact segment_meet_of_apart h'
    · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact segment_meet_of_apart h'
  quad_edge c := c.elim0
  quad_quad c := c.elim0

/-- The curl, closed outside the disc; it is positive exactly if `pos` is true. -/
noncomputable abbrev curl (pos : Bool) : DrawnDiagram where
  numEdges := 6
  tail e := intPoint (mirrored (curlPoints e))
  head e := intPoint (mirrored (curlPoints (e + 1)))
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := intPoint_injective.ne (by fin_cases e <;> decide)
  existsUnique_next e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    fin_cases e <;> decide
  existsUnique_prev e := by
    simp only [intPoint_injective.eq_iff, ExistsUnique]
    fin_cases e <;> decide
  colour_next _ _ _ := rfl
  numCrossings := 1
  overEdge _ := if pos then 0 else 3
  underEdge _ := if pos then 3 else 0
  crossing_injective := by cases pos <;> decide
  crosses c := by
    cases pos <;> refine ⟨by simp [det2, intPoint, mirrored, curlPoints] <;> norm_num, (2, 2),
        ?_, ?_⟩ <;>
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩ <;>
      simp [intPoint, mirrored, curlPoints] <;> norm_num
  meet e e' h hc := by
    rcases curl_apart e e' h with h' | h' | h'
    · obtain ⟨h₁, h₂⟩ := hc 0
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> cases pos <;> simp at h₁ h₂
    · exact segment_meet_of_apart h'
    · rw [Set.inter_comm (segment ℝ _ _), Set.inter_comm ({intPoint _, intPoint _} : Set (ℝ × ℝ))]
      exact segment_meet_of_apart h'
  quad_edge c e h₁ h₂ := by
    obtain ⟨t, -, ht⟩ := curl_outside e (by cases pos <;> simp_all)
      (by cases pos <;> simp_all)
    have := hull_inter_segment_of_outside ht
    cases pos <;> convert this using 3 <;> ext x <;> simp [mirrored, curlPoints] <;> tauto
  quad_quad c c' h := absurd (Subsingleton.elim c c') h

/-- The curl has the sign that is asked for. -/
theorem isPositive_curl (pos : Bool) (c : Fin (curl pos).numCrossings) :
    (curl pos).IsPositive c ↔ pos = true := by
  unfold DrawnDiagram.IsPositive
  cases pos <;> simp [det2, intPoint, mirrored, curlPoints]

/-- The points of the curl in the disc. -/
theorem curlPoints_mem (i : Fin 6) :
    intPoint (mirrored (curlPoints i)) ∈ disc ↔ i ≠ 5 := by
  fin_cases i <;> simp [disc, roundDisc, intPoint, mirrored, curlPoints] <;> norm_num

/-- The points of the strand in the disc. -/
theorem strandPoints_mem (i : Fin 5) :
    intPoint (mirrored (strandPoints i)) ∈ disc ↔ i ≠ 4 := by
  fin_cases i <;> simp [disc, roundDisc, intPoint, mirrored, strandPoints] <;> norm_num

/-- The segments of the curl in the disc. -/
theorem inDisc_curl (pos : Bool) (e : Fin 6) : InDisc (curl pos) disc e ↔
    e ≠ 4 ∧ e ≠ 5 := by
  show intPoint _ ∈ disc ∧ intPoint _ ∈ disc ↔ _
  rw [curlPoints_mem, curlPoints_mem]
  revert e
  decide

/-- The segments of the strand in the disc. -/
theorem inDisc_strand (e : Fin 5) : InDisc (strand) disc e ↔ e ≠ 3 ∧ e ≠ 4 := by
  show intPoint _ ∈ disc ∧ intPoint _ ∈ disc ↔ _
  rw [strandPoints_mem, strandPoints_mem]
  revert e
  decide

/-- The curl fits the disc, its crossing inside. -/
theorem fitsDisc_curl (pos : Bool) : FitsDisc (curl pos) disc 0 := by
  refine ⟨Nat.zero_le _, fun (e : Fin 6) => ?_, fun _ h => absurd h (Nat.not_lt_zero _),
    fun c _ => ?_⟩
  · by_cases h : e ≠ 4 ∧ e ≠ 5
    · exact .inl ((inDisc_curl pos e).2 h)
    · refine .inr ?_
      rcases not_and_or.1 h with h | h <;> obtain rfl := not_not.1 h <;>
        rw [segment_symm] <;> exact segment_outside (by decide)
  · constructor <;> cases pos <;> refine (inDisc_curl _ _).2 ?_ <;> simp

/-- The strand fits the disc. -/
theorem fitsDisc_strand : FitsDisc (strand) disc 0 := by
  refine ⟨Nat.zero_le _, fun e => ?_, fun _ h => absurd h (Nat.not_lt_zero _), fun c => c.elim0⟩
  by_cases h : e ≠ 3 ∧ e ≠ 4
  · exact .inl ((inDisc_strand e).2 h)
  · refine .inr ?_
    rcases not_and_or.1 h with h | h <;> obtain rfl := not_not.1 h <;>
      rw [segment_symm] <;> exact segment_outside (by decide)

/-- The two diagrams agree outside the disc. -/
theorem agreeOutside (pos : Bool) : AgreeOutside (strand) (curl pos) disc 0 := by
  refine ⟨strictConvex_roundDisc _ _, isCompact_roundDisc _ _, ⟨(4 / 3, 2), lt_mem_interior (by
    norm_num)⟩, fun _ => rfl, fun _ => rfl, fitsDisc_strand, fitsDisc_curl pos, ?_,
    fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  ext x
  constructor
  · rintro ⟨e, he, rfl⟩
    rw [inDisc_strand, not_and_or, not_not, not_not] at he
    rcases he with rfl | rfl
    · exact ⟨(4 : Fin 6), by rw [inDisc_curl]; decide, rfl⟩
    · exact ⟨(5 : Fin 6), by rw [inDisc_curl]; decide, rfl⟩
  · rintro ⟨e, he, rfl⟩
    rw [inDisc_curl, not_and_or, not_not, not_not] at he
    rcases he with rfl | rfl
    · exact ⟨(3 : Fin 5), by rw [inDisc_strand]; decide, rfl⟩
    · exact ⟨(4 : Fin 5), by rw [inDisc_strand]; decide, rfl⟩

/-- The curl is one arc with one crossing. -/
theorem isMoveShape_curl (pos : Bool) : IsMoveShape (curl pos) disc 0 1 1 := by
  have nxt : ∀ e : Fin 6, e ≠ 4 ∧ e ≠ 5 → e + 1 ≠ 4 ∧ e + 1 ≠ 5 →
      DiscNeighbours (curl pos) disc e (e + 1) := fun e h h' =>
    ⟨(inDisc_curl pos e).2 h, (inDisc_curl pos _).2 h', .inl rfl⟩
  have hent : {e | InDisc (curl pos) disc e ∧
      ∀ e', (curl pos).head e' = (curl pos).tail e →
      ¬InDisc (curl pos) disc e'} = {(0 : Fin 6)} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, inDisc_curl, intPoint_injective.eq_iff]
    change Fin 6 at e
    revert e
    decide
  refine ⟨rfl, ?_, ?_, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  · rw [hent, Set.ncard_singleton]
  · intro e he
    refine ⟨(0 : Fin 6), by rw [hent]; rfl, ?_⟩
    rw [inDisc_curl] at he
    have s₁ : SameArc (curl pos) disc (0 : Fin 6) 1 :=
      Relation.ReflTransGen.single (nxt 0 (by decide) (by decide))
    have s₂ := s₁.tail (nxt 1 (by decide) (by decide))
    have s₃ := s₂.tail (nxt 2 (by decide) (by decide))
    fin_cases e <;>
      first | exact Relation.ReflTransGen.refl | exact s₁ | exact s₂ | exact s₃ | simp at he

/-- The strand is one arc without a crossing. -/
theorem isMoveShape_strand : IsMoveShape (strand) disc 0 1 0 := by
  have nxt : ∀ e : Fin 5, e ≠ 3 ∧ e ≠ 4 → e + 1 ≠ 3 ∧ e + 1 ≠ 4 →
      DiscNeighbours (strand) disc e (e + 1) := fun e h h' =>
    ⟨(inDisc_strand e).2 h, (inDisc_strand _).2 h', .inl rfl⟩
  have hent : {e | InDisc (strand) disc e ∧
      ∀ e', (strand).head e' = (strand).tail e →
      ¬InDisc (strand) disc e'} = {(0 : Fin 5)} := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, inDisc_strand, intPoint_injective.eq_iff]
    revert e
    decide
  refine ⟨rfl, ?_, ?_, fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩
  · rw [hent, Set.ncard_singleton]
  · intro e he
    refine ⟨(0 : Fin 5), by rw [hent]; rfl, ?_⟩
    rw [inDisc_strand] at he
    have s₁ : SameArc (strand) disc (0 : Fin 5) 1 :=
      Relation.ReflTransGen.single (nxt 0 (by decide) (by decide))
    have s₂ := s₁.tail (nxt 1 (by decide) (by decide))
    fin_cases e <;> first | exact Relation.ReflTransGen.refl | exact s₁ | exact s₂ | simp at he

end FloerLinks.RightCurl
