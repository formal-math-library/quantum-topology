/-
The choices of two coloured resolutions that differ at a straight letter.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidStepEvents
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebStates

/-!
# Choices at the ends of a step

Let two resolutions of a drawn braid closure differ by one thick edge.  Colourings of them have the
same colours at the levels exactly if they start with the same colours, choose alike away from the
new letter and keep the colours at it.  The level below the letters before it is that at it.

* `GlFoam.BraidDrawing.exists_step_choices`: the comparison.
-/

namespace GlFoam

namespace BraidDrawing

open Vinyl

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {u v : (diagram w).State}
  {c : Fin w.length} (hoff : ∀ d, d ≠ c → wide w v d = wide w u d) (hu : wide w u c = false)
  (hv : wide w v c = true)

include hoff hu hv in
/-- **The choices at the ends of a step.** -/
theorem exists_step_choices (a : LevelColouring w N u) (b : LevelColouring w N v) :
    ∃ (U V : List ℕ) (e e' t t' : List Bool) (x : Bool),
      U.length = (Finset.univ.filter fun d => d < c ∧ wide w u d = true).card ∧
      wideWord w u = U ++ V ∧ wideWord w v = U ++ (w.get c).1.1 :: V ∧
      e.length = U.length ∧ e'.length = U.length ∧
      choicesOf (wide w u) a.1 = e ++ t ∧ choicesOf (wide w v) b.1 = e' ++ x :: t' ∧
      (b.1 = a.1 → bottomLevel U (b.1 0) e' = b.1 c.castSucc) ∧
      (b.1 = a.1 ↔ a.1 0 = b.1 0 ∧ e = e' ∧ x = false ∧ t = t') := by
  obtain ⟨A, B, hA, hB, hlev⟩ := exists_split_choicesOf (fun d => (w.get d).1.1) (wide w u)
    (wide w v) c a.1 hoff hu hv (letter_lt w) fun d => (isStep_iff w N u d _ _).2 (a.2.2 d)
  let f : (Fin (w.length + 1) → Fin m → Fin N) → Fin w.length → Bool := fun z d =>
    decide (z d.succ ≠ z d.castSucc)
  refine ⟨A.map fun d => (w.get d).1.1, B.map fun d => (w.get d).1.1, A.map (f a.1), A.map (f b.1),
    B.map (f a.1), B.map (f b.1), f b.1 c, ?_, by simp [wideWord, presentLetters, hA],
    by simp [wideWord, presentLetters, hB], by simp, by simp, by simp [choicesOf, hA, f],
    by simp [choicesOf, hB, f], fun e => by simpa [f, e] using hlev, ?_⟩
  · have hp := List.pairwise_lt_finRange (n := w.length)
    have hfil := hp.filter (wide w v)
    rw [hB, List.pairwise_append] at hfil
    obtain ⟨hAp, hBp, hAB⟩ := hfil
    rw [List.length_map, ← List.toFinset_card_of_nodup (hAp.imp fun h => ne_of_lt h)]
    congr 1
    ext d
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    have hd : d ∈ A ++ B ↔ wide w u d = true := by simp [← hA]
    refine ⟨fun h => ⟨hAB d h c (List.mem_cons_self ..), hd.1 (List.mem_append_left _ h)⟩,
      fun h => (List.mem_append.1 (hd.2 h.2)).resolve_right fun hdB => ?_⟩
    exact lt_asymm h.1 ((List.pairwise_cons.1 hBp).1 d hdB)
  constructor
  · intro e
    refine ⟨by rw [e], by rw [e], ?_, by rw [e]⟩
    have hc := a.2.2 c
    simp only [hu, Bool.false_eq_true, if_false, ← e] at hc
    simp [f, hc]
  · rintro ⟨h₀, hA', hx, hB'⟩
    have hkeep : b.1 c.succ = b.1 c.castSucc := by simpa [f] using hx
    refine eq_of_choicesOf (fun d => (w.get d).1.1) (wide w u) (letter_lt w) b.1 a.1
      (fun d => ?_) (fun d => (isStep_iff w N u d _ _).2 (a.2.2 d)) h₀.symm ?_
    · by_cases hd : d = c
      · subst hd
        simp [IsStep, hu, hkeep]
      · have := (isStep_iff w N v d _ _).2 (b.2.2 d)
        unfold IsStep at this ⊢
        rwa [hoff d hd] at this
    · simp only [choicesOf, hA, List.map_append]
      exact congrArg₂ (· ++ ·) hA'.symm hB'.symm

end BraidDrawing

end GlFoam
