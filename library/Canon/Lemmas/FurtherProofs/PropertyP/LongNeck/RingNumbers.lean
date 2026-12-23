/-
Rings with letters, whose numbers depend on the number of the letters only.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.WordNet

/-!
# Rings with letters

A ring is made of two halves of opposite signs, whose ends are joined by plain tubes.  With surfaces
in the tubes, its number of solutions depends on the number of the surfaces only.

## Main definition

* `FurtherProofs.PropertyP.HasRingNumbers`

## Main result

* `FurtherProofs.PropertyP.HasLetters.comp_equiv`: the order of the tubes does not matter.
-/

open scoped Manifold ContDiff Quaternion
open Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- **Surfaces in tubes** which are numbered in another way. -/
theorem HasLetters.comp_equiv {ι κ : Type} [Fintype ι] [Fintype κ] {N : ι → Type}
    {X : Piece (Fin 2 → ℤˣ) pairTwist} {Φ : ∀ i, ℝ × N i → X} {h : ∀ i, ℝ × N i → ℂ} {e : ι ≃ κ}
    {m : κ → ℕ} {l : List (Place X)}
    (hl : HasLetters (fun k => Φ (e.symm k)) (fun k => h (e.symm k)) m l) :
    HasLetters Φ h (fun i => m (e i)) l := by
  obtain ⟨hs, p, hp, hl⟩ := hl
  let u : (Σ i, Fin (m (e i))) ≃ Σ k, Fin (m k) := e.sigmaCongrLeft (β := fun k => Fin (m k))
  refine ⟨hs, fun x => p (u x), ?_, fun x => ?_⟩
  · rw [hp, ← Multiset.map_univ_val_equiv u, Multiset.map_map]
    rfl
  · have h1 : (p (u x)).IsLetter (Φ (e.symm (u x).1)) (h (e.symm (u x).1)) := hl (u x)
    have h2 : e.symm (u x).1 = x.1 := e.symm_apply_apply _
    rwa [h2] at h1

/-- **A ring with letters**: the ends of the half `P (-1)` are joined to those of `P 1` by plain
tubes.  The number of solutions with surfaces in the tubes, which are given by `h`, depends on the
number of the surfaces only, and it is not zero for a large one. -/
def HasRingNumbers {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
    (P : ∀ s : ℤˣ, TwistedHalf (sheetsFrame (fun _ => s) f)
      (fun y => ((s : ℤ) : ℝ) • A (Sheets.proj y)) fun y : Sheets ℤˣ N => c (Sheets.proj y))
    (h : ℝ × N → ℂ) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) S)
    (_ : MulAction (Fin 2 → ℤˣ) S) (F : Fin 3 → (y : S) → TangentSpace (𝓡 3) y)
    (B : S → Matrix (Fin 4) (Fin 4) ℝ) (v : S → ℍ[ℝ]) (U : TwistedHalf F B v)
    (χ : ℤˣ → Sheets ℤˣ N → S) (l : ∀ s, (P s).toPiece → U.toPiece)
    (R : TwistedHalf (fun i y => -F i y) (fun y => -B y) v) (τ : R.toPiece → ℝ)
    (j : OpenPartialHomeomorph (ℝ × Sheets ℤˣ N) R.toPiece) (X : TwistedSpace)
    (i : OpenPartialHomeomorph U.toPiece X) (k : OpenPartialHomeomorph R.toPiece X) (T : ℝ)
    (ρ : ℕ → ℤ), U.IsSum P χ l ∧
      R.IsTube (sheetsFrame (fun _ => 1) f) (fun y => A (Sheets.proj y))
        (fun y => c (Sheets.proj y)) χ τ j ∧ U.IsUnion R X i k T ∧ X.IsConnected ∧
      (∃ n ≥ 10, ρ n ≠ 0) ∧ ∀ (m : ℤˣ → ℕ) (p : List (Place X.toPiece)),
        HasLetters (fun s z => k (j (z.1, Sheets.mk s z.2))) (fun _ => h) m p →
          number X p = ρ (∑ s, m s)

end FurtherProofs.PropertyP
