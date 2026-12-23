/-
The map of a parallel second Reidemeister move in a standard position.
-/
import Canon.Lemmas.FloerLinks.MoveStep.LocalMaps
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveDiscs
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveLayers
import Canon.Lemmas.FloerLinks.Reidemeister.SecondMoveMaps
import Canon.Lemmas.FoamCategories.Lasagna.Sheets.ParallelDigon

/-!
# The map of a parallel second move in a standard position

The pieces of a standard parallel bigon give maps of a second move, in both directions, in every
pair of diagrams that agree outside the disc and are the straight strands and the bigon inside.
The two model diagrams keep their crossings apart and reach the rim only at ends.

* `FoamCat.StandardBigon.hasSecondEntries`: the pieces are the entries of a second move.
* `FoamCat.StandardBigon.isTangleEquivalence`: they give equivalences whatever lies outside.
* `FoamCat.StandardBigon.hasLocalMaps`: the maps, in both directions.
* `FoamCat.StandardBigon.touchesRimAtEnds_strands`, `FoamCat.StandardBigon.touchesRimAtEnds_bigon`,
  `FoamCat.StandardBigon.crossingsApart_strands`, `FoamCat.StandardBigon.crossingsApart_bigon`.
-/

open GlFoam GlFoam.Witness FloerLinks

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

namespace StandardBigon

/-- **The pieces of a standard parallel bigon are the entries of a second move.** -/
theorem hasSecondEntries (N : ℕ) (pos : Bool) :
    HasSecondEntries (bigon pos) disc 0 (forth N pos) (back N pos) := by
  refine ⟨fun _ => ⟨⟨_, isDiscs_straightTerm pos, if_pos ⟨rfl, rfl⟩⟩, ?_⟩,
    fun h => absurd (runsParallel_bigon pos) h, fun c hc => ?_, fun s hs => ?_⟩
  · rw [back, if_pos ⟨rfl, rfl⟩]
    exact isIdentity_unstraightTerms pos
  · have sign : (bigon pos).crossingSign c = bif pos then 1 else -1 := by
      have h := isPositive_bigon pos c
      have h0 : c = (0 : Fin 2) := Fin.ext hc
      cases pos
      · exact if_neg fun q => by simpa using (h.1 q).1 h0
      · exact if_pos (h.2 (by simp [h0]))
    rw [sign, forth, back, if_neg (by simp [bothThick]), if_pos (by simp [bothThick]),
      if_neg (by simp [bothThick]), if_pos (by simp [bothThick])]
    cases pos
    exacts [⟨isDigon_intoThick N false, isDigon_fromThick N false⟩,
      ⟨isDigon_intoThick N true, isDigon_fromThick N true⟩]
  · have ne : ∀ k, ¬(s 0 = k ∧ s 1 = k) := fun k h => hs (h.1.trans h.2.symm)
    exact ⟨(if_neg (ne 0)).trans (if_neg (ne 1)), (if_neg (ne 0)).trans (if_neg (ne 1))⟩

/-- The pieces of a standard parallel bigon give equivalences whatever lies outside. -/
theorem isTangleEquivalence (N : ℕ) (pos : Bool) :
    IsTangleEquivalence strands (bigon pos) disc 0 (forth N pos) (back N pos) :=
  fun _ _ _ hA hs hs' => exists_isHomotopyInverse hA hs hs'

/-- **Parallel second moves in a standard position have maps in both directions**, whatever lies
outside the disc and whichever strand is on top. -/
theorem hasLocalMaps (N : ℕ) (pos : Bool) :
    MovePlacement.HasLocalMaps N strands (bigon pos) disc ∧
      MovePlacement.HasLocalMaps N (bigon pos) strands disc :=
  MovePlacement.hasLocalMaps_of_isMoveMatrix (agreeOutside pos) (isTangleEquivalence N pos)
    (.inr (.inr (.inl ⟨isSecondMove pos, hasSecondEntries N pos⟩)))

/-- The straight strands reach the rim only where a segment outside goes on. -/
theorem touchesRimAtEnds_strands : TouchesRimAtEnds strands disc := by
  have key : ∀ e : Fin 18, e ∉ ([7, 8, 16, 17] : List (Fin 18)) →
      ((((strandPoints e).1 - 12) ^ 2 + ((strandPoints e).2 - 16) ^ 2 < 400) ∨
        ∃ f : Fin 18, f ∈ ([7, 8, 16, 17] : List (Fin 18)) ∧
          strandPoints (strandNext f) = strandPoints e) ∧
      ((((strandPoints (strandNext e)).1 - 12) ^ 2 +
          ((strandPoints (strandNext e)).2 - 16) ^ 2 < 400) ∨
        ∃ f : Fin 18, f ∈ ([7, 8, 16, 17] : List (Fin 18)) ∧
          strandPoints f = strandPoints (strandNext e)) := by
    decide +kernel
  intro e he
  obtain ⟨h₁, h₂⟩ := key e ((inDisc_strands e).1 he)
  exact ⟨h₁.imp intPoint_mem_interior fun ⟨f, hf, e₁⟩ =>
      ⟨f, fun hd => (inDisc_strands f).1 hd hf, congrArg intPoint e₁⟩,
    h₂.imp intPoint_mem_interior fun ⟨f, hf, e₁⟩ =>
      ⟨f, fun hd => (inDisc_strands f).1 hd hf, congrArg intPoint e₁⟩⟩

/-- The bigon reaches the rim only where a segment outside goes on. -/
theorem touchesRimAtEnds_bigon (pos : Bool) : TouchesRimAtEnds (bigon pos) disc := by
  have key : ∀ e : Fin 10, e ∈ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) →
      ((((bigonPoints e).1 - 12) ^ 2 + ((bigonPoints e).2 - 16) ^ 2 < 400) ∨
        ∃ f : Fin 10, f ∉ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) ∧
          bigonPoints (bigonNext f) = bigonPoints e) ∧
      ((((bigonPoints (bigonNext e)).1 - 12) ^ 2 +
          ((bigonPoints (bigonNext e)).2 - 16) ^ 2 < 400) ∨
        ∃ f : Fin 10, f ∉ ([0, 1, 2, 5, 6, 7] : List (Fin 10)) ∧
          bigonPoints f = bigonPoints (bigonNext e)) := by
    decide +kernel
  intro e he
  obtain ⟨h₁, h₂⟩ := key e ((inDisc_bigon pos e).1 he)
  exact ⟨h₁.imp intPoint_mem_interior fun ⟨f, hf, e₁⟩ =>
      ⟨f, fun hd => hf ((inDisc_bigon pos f).1 hd), congrArg intPoint e₁⟩,
    h₂.imp intPoint_mem_interior fun ⟨f, hf, e₁⟩ =>
      ⟨f, fun hd => hf ((inDisc_bigon pos f).1 hd), congrArg intPoint e₁⟩⟩

/-- The straight strands have no crossings. -/
theorem crossingsApart_strands : CrossingsApart strands := fun _ _ _ => .inl fun c => c.elim0

/-- The two crossings of the bigon have a plain segment between them. -/
theorem crossingsApart_bigon (pos : Bool) : CrossingsApart (bigon pos) := by
  have key : ∀ (e e' : Fin 10), bigonPoints e' = bigonPoints (bigonNext e) →
      (∀ c : Fin 2, e ≠ firstEdge c ∧ e ≠ secondEdge c) ∨
        ∀ c : Fin 2, e' ≠ firstEdge c ∧ e' ≠ secondEdge c := by
    decide +kernel
  intro e e' h
  refine (key e e' (intPoint_injective h)).imp (fun h c => ?_) fun h c => ?_ <;>
    obtain ⟨h₁, h₂⟩ := h c <;> cases pos
  exacts [⟨h₂.symm, h₁.symm⟩, ⟨h₁.symm, h₂.symm⟩, ⟨h₂.symm, h₁.symm⟩, ⟨h₁.symm, h₂.symm⟩]

end StandardBigon

end FoamCat
