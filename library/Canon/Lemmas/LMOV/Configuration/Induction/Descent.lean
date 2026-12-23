/-
Induction on configurations by descent.
-/
import Canon.Lemmas.LMOV.Cable.Descent
import Canon.Lemmas.LMOV.Configuration.Validity

/-!
# Induction on configurations

A property of configurations holds for all of them when it passes through moves, through the
change of the sign of one letter, and holds for a word that uses its last letter at most once,
each time given for all smaller configurations: those with fewer marked positions, or with no
more of them and fewer positions, or with no more of both and a shorter word.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Config.descent_induction`.
-/

namespace LMOV.Configuration

open Cable Relation

namespace Config

/-- Fewer marked positions, or no more and fewer positions, or no more of both and a shorter
word. -/
def Smaller (C' C : Config) : Prop :=
  C'.markedPositions < C.markedPositions ∨ C'.markedPositions ≤ C.markedPositions ∧
    (C'.k < C.k ∨ C'.k ≤ C.k ∧ C'.word.length < C.word.length)

/-- The bottom of a configuration has no more marked positions. -/
theorem markedPositions_dropTop_le (C : Config) (w : List (ℕ × Bool)) :
    (C.dropTop w).markedPositions ≤ C.markedPositions :=
  Finset.card_le_card (Finset.filter_subset_filter _
    (Finset.range_subset_range.2 (Nat.sub_le C.k 1)))

/-- The bottom of a configuration is smaller. -/
theorem smaller_dropTop {C : Config} {m : ℕ} (hk : C.k = m + 1) (w : List (ℕ × Bool)) :
    (C.dropTop w).Smaller C :=
  Or.inr ⟨C.markedPositions_dropTop_le w, Or.inl (by rw [dropTop, hk]; exact Nat.lt_succ_self _)⟩

/-- The classes of the bottom of a configuration. -/
theorem mem_classes_dropTop {C : Config} {m : ℕ} (hk : C.k = m + 1) (w : List (ℕ × Bool))
    {c : ℕ} : c ∈ (C.dropTop w).classes ↔ ∃ p < m, C.lab p = c := by
  simp [classes, dropTop, hk]

/-- The bottom of a configuration has no more strands. -/
theorem strands_dropTop_le (C : Config) (n : ℕ) (w : List (ℕ × Bool)) :
    (C.dropTop w).strands n (C.dropTop w).classes ≤ C.strands n C.classes := by
  refine le_trans (Finset.sum_le_sum fun p hp => ?_)
    (Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (Nat.sub_le C.k 1)))
  have hp' : p < C.k - 1 := Finset.mem_range.1 hp
  have h1 : p < (C.dropTop w).k ∧ (C.dropTop w).lab p ∈ (C.dropTop w).classes :=
    ⟨hp', Finset.mem_image_of_mem _ hp⟩
  have h2 : p < C.k ∧ C.lab p ∈ C.classes :=
    ⟨by omega, Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))⟩
  rw [sizes, sizes, if_pos h1, if_pos h2]
  rfl

/-- **Induction by descent.** -/
theorem descent_induction {n N : ℕ} {motive : Config → Prop}
    (empty : ∀ C, C.k = 0 → motive C)
    (move : ∀ C w, C.IsValid → C.strands n C.classes ≤ N → WordMove C.k C.word w →
      motive (C.withWord w) → motive C)
    (flip : ∀ C u v i σ, C.IsValid → C.strands n C.classes ≤ N →
      C.word = u ++ (i, σ) :: v →
      (∀ C', C'.IsValid → C'.strands n C'.classes ≤ N → C'.Smaller C → motive C') →
      motive (C.withWord (u ++ (i, !σ) :: v)) → motive C)
    (once : ∀ C m u v σ, C.IsValid → C.strands n C.classes ≤ N → C.k = m + 1 →
      C.word = u ++ (m - 1, σ) :: v → IsWordOn m u → IsWordOn m v →
      (∀ C', C'.IsValid → C'.strands n C'.classes ≤ N → C'.Smaller C → motive C') → motive C)
    (free : ∀ C m, C.IsValid → C.strands n C.classes ≤ N → C.k = m + 1 → IsWordOn m C.word →
      (∀ C', C'.IsValid → C'.strands n C'.classes ≤ N → C'.Smaller C → motive C') → motive C) :
    ∀ C, C.IsValid → C.strands n C.classes ≤ N → motive C := by
  suffices key : ∀ a b c, ∀ C : Config, C.markedPositions = a → C.k = b → C.word.length = c →
      C.IsValid → C.strands n C.classes ≤ N → motive C from
    fun C => key _ _ _ C rfl rfl rfl
  intro a
  induction a using Nat.strong_induction_on with | _ a iha => ?_
  intro b
  induction b using Nat.strong_induction_on with | _ b ihb => ?_
  intro c
  induction c using Nat.strong_induction_on with | _ c ihc => ?_
  rintro C rfl rfl rfl hC hN
  have small : ∀ C', C'.IsValid → C'.strands n C'.classes ≤ N → C'.Smaller C → motive C' := by
    rintro C' hC' hN' (h | ⟨h₁, h⟩)
    · exact iha _ h _ _ C' rfl rfl rfl hC' hN'
    rcases h₁.lt_or_eq with h' | h'
    · exact iha _ h' _ _ C' rfl rfl rfl hC' hN'
    rcases h with h | ⟨h₂, h⟩
    · exact ihb _ h _ C' h' rfl rfl hC' hN'
    rcases h₂.lt_or_eq with h'' | h''
    · exact ihb _ h'' _ C' h' rfl rfl hC' hN'
    · exact ihc _ h C' h' h'' rfl hC' hN'
  rcases hk : C.k with _ | m
  · exact empty C hk
  obtain ⟨w', hchain, -, hcase⟩ := exists_descent hC.isWordOn
  have hsmall : ∀ w : List (ℕ × Bool), w.length ≤ C.word.length →
      ∀ C', C'.IsValid → C'.strands n C'.classes ≤ N → C'.Smaller (C.withWord w) → motive C' := by
    intro w hw C' hC' hN' h
    refine small C' hC' hN' (h.imp_right (And.imp_right (Or.imp_right (And.imp_right fun h => ?_))))
    exact h.trans_le hw
  suffices goal : ∀ w, ReflTransGen (fun a b => WordMove C.k a b ∨ SignFlip a b) w w' →
      (C.withWord w).IsValid → w.length ≤ C.word.length → motive (C.withWord w) from
    goal C.word hchain hC le_rfl
  intro w hw
  induction hw using ReflTransGen.head_induction_on with
  | refl =>
    intro hv hl
    rcases hcase with h | h | ⟨u, σ, v, rfl, hu, hv'⟩
    · exact small _ hv hN (Or.inr ⟨le_rfl, Or.inr ⟨le_rfl, h⟩⟩)
    · refine free _ m hv hN hk ?_ (hsmall _ hl)
      simpa [hk, withWord] using h
    · simp only [hk, Nat.add_sub_cancel] at hu hv'
      refine once _ m u v σ hv hN hk ?_ hu hv' (hsmall _ hl)
      show u ++ (C.k - 2, σ) :: v = u ++ (m - 1, σ) :: v
      rw [hk]
      rfl
  | head hstep hrest ih =>
    intro hv hl
    have hl' := (length_le_of_chain (ReflTransGen.single hstep)).trans hl
    rcases hstep with h | h
    · exact move _ _ hv hN h (ih (hv.withWord_move h) hl')
    · have hv' := hv.withWord_flip h
      cases h with
      | flip u v i σ => exact flip _ u v i σ hv hN rfl (hsmall _ hl) (ih hv' hl')

end Config

end LMOV.Configuration
