/-
The word of a limit of discs with two positive ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DoubleClasses
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.LastLetter
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.Words

/-!
# The word of a limit of discs with two positive ends

Discs with a second positive puncture converge to a building of two levels.  The words of its discs
make up the word of the sequence, which stops before the letter `none` of this puncture.

## Main result

* `KnotContact.DiscKind.HasDoubleDiscs.exists_words`
-/

open Set Filter
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact.DiscKind

open Compactness

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {flip : ι → ι}
  {X Y : Type} {𝒟 : DiscKind (X × X) Y} {second : 𝒟.Disc → ℝ} {x : X → ι} {y : Y → ι} {a : X × X}
  {w : ChordWord Y} {m : ℤ} {v : ℕ → 𝒟.Moduli a w m} {k : ℕ} {b : ℕ → Fin k → ℝ} {b' : ℕ → ℝ}
  {e : Fin k → Y} {u : ℕ → ℂ → Phase}

/-- **The words of the discs of a limit** make up the word of the sequence. -/
theorem HasDoubleDiscs.exists_words (hv : 𝒟.HasDoubleDiscs K p T L R V flip x y v b b' e u)
    (h : IsFramedSetting 𝒯 L R V F) (h𝒟 : 𝒟.IsRealisedDouble second id T L R V F flip x y)
    (s : StarLimit 𝒯 L R V (fun _ => T) (fun n => (Fin.snoc (b n) (b' n) : Fin (k + 1) → ℝ)) u
      (x a.1) (Fin.snoc (fun j => y (e j)) (flip (x a.2)) : Fin (k + 1) → ι))
    {N : ℕ} (τ : Fin N ≃o Fin s.arity) {M : Fin N → ℕ}
    (σ : ∀ j, Fin (M j) ≃o {i // s.source i = τ j}) :
    ∃ (A : Fin (N + 1) → Fin 3 → ℤ) (A' : ∀ j, Fin (M j + 1) → Fin 3 → ℤ),
      S.HasClasses s.map (fun j => s.point (τ j)) (fun j => F (s.chord (τ j))) (F (x a.1)) A ∧
      (∀ j, τ j ∈ s.broken → S.HasClasses (s.lower (τ j)) (fun l => s.lowerPoint (σ j l))
        (fun l => F ((Fin.snoc (fun j => y (e j)) (flip (x a.2)) : Fin (k + 1) → ι) (σ j l)))
          (F (s.chord (τ j))) (A' j)) ∧
      ∀ v : Fin N → ChordWord (Option Y),
        (∀ j, τ j ∈ s.broken → v j = alternatingWord (fun l => ofAdd (A' j l 0, A' j l 1)) fun l =>
          (Fin.snoc (fun i => some (e i)) none : Fin (k + 1) → Option Y) (σ j l)) →
        (∀ i j, s.source i = τ j → τ j ∉ s.broken →
          v j = chordLetter ((Fin.snoc (fun i => some (e i)) none : Fin (k + 1) → Option Y) i)) →
        ∀ t, w = readWord Y (substWord (fun j => ofAdd (A j 0, A j 1)) v) t := by
  obtain rfl : N = s.arity := by simpa using Fintype.card_congr τ.toEquiv
  obtain rfl : τ = .refl _ := Subsingleton.elim _ _
  have hb (n : ℕ) := (hv.isDoubleDisc n).1
  choose B hB using (hv.exists_hasClasses h h𝒟).2
  obtain ⟨A, hA⟩ := (h.isFramedDisc s.isEndDisc).exists_hasClasses s.strictMono_point
  have hA' (j : Fin s.arity) : ∃ A : Fin (M j + 1) → Fin 3 → ℤ, j ∈ s.broken →
      S.HasClasses (s.lower j) (fun l => s.lowerPoint (σ j l))
        (fun l => F ((Fin.snoc (fun j => y (e j)) (flip (x a.2)) : Fin (k + 1) → ι) (σ j l)))
          (F (s.chord j)) A := by
    by_cases hj : j ∈ s.broken
    · obtain ⟨A, hA⟩ := (h.isFramedDisc ((s.isEndDisc_lower j hj).2.comp_equiv
        (σ j).toEquiv)).exists_hasClasses fun l l' hl =>
          s.lowerPoint_lt hb hj (σ j l).2 (σ j l').2 ((σ j).strictMono hl)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose A' hA' using hA'
  obtain ⟨n, hn⟩ := (h.word_eq (κ := 0) s hb (fun n => (hv.isDoubleDisc n).2.1) (.inl rfl)
    (fun n => (hB n).1) hA σ fun i hi => hA' i hi).exists
  refine ⟨A, A', hA, hA', fun v hv hv' t => ?_⟩
  rw [← (hn _ v 0 (fun i hi => ⟨rfl, hv i hi⟩) fun i hi => ⟨rfl, hv' i _ rfl hi⟩).1,
    readWord_alternatingWord]
  exact (hB _).2

end KnotContact.DiscKind
