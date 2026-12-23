/-
A turnback among words side by side shows in their diagram.
-/
import Canon.Lemmas.FoamCategories.Kirby.Planar.TurnbackSquares

/-!
# The arc of a turnback

When one of several crossingless words side by side starts with a cap, two neighbouring points
below are joined in the diagram of the words.  So words with a turnback differ as diagrams from
straight strands.

## Main results

* `FoamCat.exists_wordMove_cap`: the cap moves to the bottom.
* `FoamCat.HasSmoothing.ne_id_of_sideWord`: the diagram is not that of straight strands.
-/

open BarNatan

namespace FoamCat

open PlanarPiece

variable {M₁ M₃ : List (ℕ × List PlanarPiece)} {N i : ℕ} {w : List PlanarPiece}

/-- A cap at the bottom of one of the words moves to the bottom of all of them. -/
theorem exists_wordMove_cap (h₁ : IsSide M₁) (hf : Fits N (.cap i :: w)) (h₃ : IsSide M₃) :
    ∃ rest, Fits (sideBottoms (M₁ ++ (N, .cap i :: w) :: M₃)).sum
        (.cap ((sideBottoms M₁).sum + i) :: rest) ∧
      WordMove (sideBottoms (M₁ ++ (N, .cap i :: w) :: M₃)).sum
        (sideWord (M₁ ++ (N, .cap i :: w) :: M₃)) (.cap ((sideBottoms M₁).sum + i) :: rest) ∧
      wordCrossings (.cap ((sideBottoms M₁).sum + i) :: rest) =
        wordCrossings (sideWord (M₁ ++ (N, .cap i :: w) :: M₃)) := by
  obtain ⟨f₁, f₁'⟩ := fits_sideWord h₁
  obtain ⟨f₃, -⟩ := fits_sideWord h₃
  obtain ⟨hi, fw⟩ := hf
  simp only [place, ins] at hi
  have fc : Fits (N + (sideBottoms M₃).sum) [PlanarPiece.cap i] :=
    ⟨by simp only [place, ins]; omega, trivial⟩
  have hside : IsSide (M₁ ++ (N, .cap i :: w) :: M₃) := fun p hp => by
    simp only [List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    exacts [h₁ p hp, ⟨by simp only [place, ins]; omega, fw⟩, h₃ p hp]
  have e := WordMove.interchange f₁ fc
  rw [f₁'] at e
  refine ⟨sideWord M₁ ++ (w ++ (sideWord M₃).map
    (PlanarPiece.move (wordAfter N (.cap i :: w)))).map (PlanarPiece.move (sideTops M₁).sum),
    ?_, ?_, ?_⟩
  · have hb : (sideBottoms (M₁ ++ (N, .cap i :: w) :: M₃)).sum =
        (sideBottoms M₁).sum + (N + (sideBottoms M₃).sum) := by simp
    have hN : (PlanarPiece.cap i).after (N + (sideBottoms M₃).sum) =
        (PlanarPiece.cap i).after N + (sideBottoms M₃).sum := by
      simp only [PlanarPiece.after]; omega
    rw [hb]
    refine ⟨by simp only [place, ins]; omega, ?_⟩
    have ha : (PlanarPiece.cap ((sideBottoms M₁).sum + i)).after
        ((sideBottoms M₁).sum + (N + (sideBottoms M₃).sum)) =
          (sideBottoms M₁).sum + ((PlanarPiece.cap i).after (N + (sideBottoms M₃).sum)) := by
      simp only [PlanarPiece.after]; omega
    rw [ha, hN, fits_append, f₁.wordAfter_pad, f₁']
    refine ⟨f₁.pad _, Fits.move (fits_append.2 ⟨fw.pad _, ?_⟩) _⟩
    rw [fw.wordAfter_pad]
    exact f₃.move _
  · have hb : (sideBottoms (M₁ ++ (N, .cap i :: w) :: M₃)).sum =
        (sideBottoms M₁).sum + (N + (sideBottoms M₃).sum) := by simp
    rw [hb, sideWord_middle]
    refine (WordMove.of_eq ?_).trans ((e.append ((w ++ (sideWord M₃).map
      (PlanarPiece.move (wordAfter N (.cap i :: w)))).map
      (PlanarPiece.move (sideTops M₁).sum))).trans (WordMove.of_eq ?_))
    · simp [List.append_assoc]
    · simp [PlanarPiece.move]
  · rw [sideWord_middle]
    simp [PlanarPiece.crossings]

/-- **A turnback shows**: such words are not straight strands. -/
theorem HasSmoothing.ne_id_of_sideWord {k : Type} [CommRing k] [Nontrivial k] {n l : ℕ}
    {D : TemperleyLiebB.Diagram n n} (h₁ : IsSide M₁) (hf : Fits N (.cap i :: w))
    (h₃ : IsSide M₃) (hn : (sideBottoms (M₁ ++ (N, .cap i :: w) :: M₃)).sum = n)
    (h : HasSmoothing k n (sideWord (M₁ ++ (N, .cap i :: w) :: M₃)) D l) :
    D ≠ TemperleyLiebB.Diagram.id n := by
  obtain ⟨rest, hfit, hm, hcr⟩ := exists_wordMove_cap h₁ hf h₃
  rw [hn] at hfit hm
  have hc := hcr.trans h.1
  have hw := h.of_wordMove hm.symm hc
  obtain ⟨hi, hrest⟩ := hfit
  simp only [place, ins] at hi
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  simp only [wordCrossings_cons, PlanarPiece.crossings, Nat.zero_add] at hc
  obtain ⟨b, D₀, l₀, h₀⟩ := exists_hasSmoothing_of_planar k hrest hc
  have hm' : (PlanarPiece.cap ((sideBottoms M₁).sum + i)).after (m + 2) = m := by
    simp [PlanarPiece.after]
  revert h₀ D₀
  rw [hm']
  intro D₀ h₀
  have hcap := h₀.cons_cap (i := (sideBottoms M₁).sum + i) (by omega)
  obtain rfl : b = m + 2 := hcap.wordAfter_eq.symm.trans hw.wordAfter_eq
  obtain ⟨rfl, -⟩ := hw.unique hcap
  intro e
  have := (TemperleyLiebB.capAtPartner_stack_spec (show (sideBottoms M₁).sum + i ≤ m by omega)
    D₀.isPairing).1
  exact Sum.inl_ne_inr (this.symm.trans (congrFun (congrArg Subtype.val e) _))

end FoamCat
