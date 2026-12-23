/-
The strands of components without crossings.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.StrandParameters
import Canon.Lemmas.FoamCategories.Kirby.SlideAssembly.PushedBand

/-!
# Strands of components without crossings

The parameter of a strand changes only in crossings.

## Main results

* `FoamCat.StrandParameters.place_eq`: it is the same on a whole component without crossings.
-/

open Diagram Diagram.Layered

namespace FoamCat

variable {r : ℕ} {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ : ℝ}

/-- **All strands of a component without crossings have the same parameter.** -/
theorem StrandParameters.place_eq (S : StrandParameters T D δ) {i : Fin r}
    (hno : ∀ j a b, ¬D.IsCrossingParam i j a b) {P Q : ℕ × ℕ} {b c : Bool}
    (hP : (levelWord [] T.layers P.1)[P.2]? = some (some i, b))
    (hQ : (levelWord [] T.layers Q.1)[Q.2]? = some (some i, c)) : S.place P = S.place Q := by
  have hseg : ∀ t σ, segmentAt T.layers t = some σ → σ.strand.1 = some i →
      S.place σ.head = S.place σ.tail := by
    have hup : ∀ (x : TangleStrand r) (a b : ℕ × ℕ), S.place a = S.place b →
        S.place (Segment.ofUpward x a b).head = S.place (Segment.ofUpward x a b).tail := by
      intro x a b h
      rw [Segment.ofUpward]
      split
      exacts [h.symm, h]
    intro t σ hσ hi
    obtain ⟨⟨p, e, q⟩, hl, hσ⟩ := segmentAt_eq_some.1 hσ
    have hσ := List.mem_of_getElem? hσ
    simp only [layerSegments, List.mem_append, List.mem_mapIdx] at hσ
    rcases hσ with (⟨s, hs, rfl⟩ | hσ) | ⟨s, hs, rfl⟩
    · exact hup _ _ _ (S.left _ _ _ _ hl s hs)
    · obtain f | x | x | ⟨x, y, o⟩ := e
      · exact f.elim
      · obtain rfl := List.mem_singleton.1 hσ
        exact hup _ _ _ (S.cap _ _ _ _ hl).symm
      · obtain rfl := List.mem_singleton.1 hσ
        exact hup _ _ _ (S.cup _ _ _ _ hl).symm
      · obtain ⟨k, k', hk, hk', hcr, -⟩ := S.crossing _ _ _ _ _ _ hl
        have hstr : ∀ (x : TangleStrand r) (a b : ℕ × ℕ), (Segment.ofUpward x a b).strand = x :=
          fun x a b => by rw [Segment.ofUpward]; split <;> rfl
        rcases List.mem_pair.1 hσ with rfl | rfl
        · rw [hstr, hk] at hi
          exact absurd (Option.some_injective _ hi ▸ hcr) (hno _ _ _)
        · rw [hstr, hk'] at hi
          exact absurd (Option.some_injective _ hi ▸ hcr.symm) (hno _ _ _)
    · exact hup _ _ _ (S.right _ _ _ _ hl s hs)
  obtain ⟨circ, hc⟩ := T.exists_circuit i
  obtain ⟨s, σ, hs, hσ, eσ⟩ := exists_segment_tail T hP rfl hc
  obtain ⟨t, τ, ht, hτ, eτ⟩ := exists_segment_tail T hQ rfl hc
  obtain ⟨l, hl, -, hrun⟩ := exists_run_of_isCycle hc.1 hs hσ
  have key : ∀ {l A B}, IsSegmentRun T.layers (some i) l A B → ∀ t ∈ l, ∀ τ,
      segmentAt T.layers t = some τ → S.place τ.tail = S.place A := by
    intro l A B h
    induction h with
    | single h₁ _ =>
      intro t ht τ hτ
      obtain rfl := List.mem_singleton.1 ht
      rw [Option.some_injective _ (h₁.symm.trans hτ)]
    | cons h₁ h₂ _ ih =>
      intro t ht τ hτ
      rcases List.mem_cons.1 ht with rfl | ht
      · rw [Option.some_injective _ (h₁.symm.trans hτ)]
      · rw [ih t ht τ hτ, hseg _ _ h₁ h₂]
  have := key hrun t (hl.mem_iff.2 ht) τ hτ
  rw [eσ, eτ] at this
  exact this.symm

end FoamCat
