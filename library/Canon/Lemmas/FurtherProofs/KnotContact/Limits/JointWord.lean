/-
The joint word of a limit of two levels of discs of one word.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Limits.DiscClasses

/-!
# The word of a limit of discs of one word

If discs of one word converge to a building of two levels, this word is that of the upper disc with
the words of the lower ones in place of its letters.

## Main results

* `KnotContact.DiscKind.HasDiscs.exists_words`
-/

open Set Filter Topology
open Multiplicative (ofAdd)

noncomputable section

namespace KnotContact

open Compactness

namespace DiscKind

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {ι : Type} {𝒯 : Set Target}
  {T : Target} {L : Set Phase} {R : ℝ} {V : Cylinders ι} {F : ι → S.FramedChord} {κ : ℤ →+ ℤ}
  {X Y : Type} {𝒟 : DiscKind X Y} {x : X → ι} {y : Y → ι} {a : X} {w : ChordWord Y} {m : ℤ}
  {v : ℕ → 𝒟.Moduli a w m} {k : ℕ} {b : ℕ → Fin k → ℝ} {e : Fin k → Y} {u : ℕ → ℂ → Phase}

/-- **The joint word.**  The discs of a limit of two levels have classes, and these give the word
and the exponent of the discs of the sequence. -/
theorem HasDiscs.exists_words (hv : 𝒟.HasDiscs T L R V x y v b e u)
    (h : IsFramedSetting 𝒯 L R V F) (h𝒟 : 𝒟.IsRealised id T L R V F κ x y)
    (s : StarLimit 𝒯 L R V (fun _ => T) b u (x a) fun j => y (e j)) {n : Fin s.arity → ℕ}
    (σ : ∀ i, Fin (n i) ≃o {j // s.source j = i}) :
    ∃ (A : Fin (s.arity + 1) → Fin 3 → ℤ) (A' : ∀ i, Fin (n i + 1) → Fin 3 → ℤ),
      S.HasClasses s.map s.point (fun i => F (s.chord i)) (F (x a)) A ∧
      (∀ i ∈ s.broken, StrictMono (fun l => s.lowerPoint (σ i l)) ∧
        S.HasClasses (s.lower i) (fun l => s.lowerPoint (σ i l)) (fun l => F (y (e (σ i l))))
          (F (s.chord i)) (A' i)) ∧
      ∀ (v : Fin s.arity → ChordWord Y) (z : Fin s.arity → ℤ),
        (∀ i ∈ s.broken, z i = κ (∑ j, A' i j 2) ∧
          v i = alternatingWord (fun j => ofAdd (A' i j 0, A' i j 1)) fun l => e (σ i l)) →
        (∀ j, s.source j ∉ s.broken → z (s.source j) = 0 ∧ v (s.source j) = chordLetter (e j)) →
          w = substWord (fun j => ofAdd (A j 0, A j 1)) v ∧ m = κ (∑ j, A j 2) + ∑ i, z i := by
  obtain ⟨B, hB⟩ := hv.exists_hasClasses h h𝒟
  obtain ⟨A, hA⟩ := (h.isFramedDisc s.isEndDisc).exists_hasClasses s.strictMono_point
  have hlow i : ∃ A', i ∈ s.broken → StrictMono (fun l => s.lowerPoint (σ i l)) ∧
      S.HasClasses (s.lower i) (fun l => s.lowerPoint (σ i l)) (fun l => F (y (e (σ i l))))
        (F (s.chord i)) A' := by
    by_cases hi : i ∈ s.broken
    · have h1 : StrictMono fun l => s.lowerPoint (σ i l) := fun l l' hl =>
        s.lowerPoint_lt hv.strictMono hi (σ i l).2 (σ i l').2 ((σ i).strictMono hl)
      obtain ⟨A', hA'⟩ := (h.isFramedDisc
        ((s.isEndDisc_lower i hi).2.comp_equiv (σ i).toEquiv)).exists_hasClasses h1
      exact ⟨A', fun _ => ⟨h1, hA'⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose A' hA' using hlow
  refine ⟨A, A', hA, hA', fun v z h1 h2 => ?_⟩
  obtain ⟨n, hn⟩ := (h.word_eq s hv.strictMono hv.isEndDisc
    (h𝒟.eq_zero_or.imp_right fun h n => h (hv.isEndDisc n)) (fun n => (hB n).1) hA σ
      fun i hi => (hA' i hi).2).exists
  obtain ⟨h3, h4⟩ := hn e v z h1 h2
  exact ⟨(hB _).2.1.trans h3, (hB _).2.2.trans h4⟩

end DiscKind

end KnotContact
