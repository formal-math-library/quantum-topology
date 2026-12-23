import Canon.Hecke.Wenzl.Diagram
import Canon.Lemmas.KazhdanWenzl.AlcoveWall

/-!
# Alcove diagrams and Wenzl's diagrams

For `n ≤ l` the alcove diagrams of the proofs are the official `(n, l)`-diagrams. One of them lies
on the wall of the alcove exactly when it is not an `(n, ℓ)`-diagram for any smaller `ℓ`.
-/

namespace Published3.Links.KazhdanWenzl

open _root_.KazhdanWenzl

variable {n l m : ℕ}

/-- The alcove diagrams with `m` cells are the `(n, l)`-diagrams with `m` cells. -/
theorem exists_alc_iff (h : n ≤ l) (μ : YoungDiagram) :
    (∃ ν : Alc n l m, ν.1.1 = μ) ↔ μ.card = m ∧ μ.IsWenzlDiagram n l := by
  refine ⟨?_, fun hμ => ⟨⟨⟨μ, hμ.1, hμ.2.1⟩, ?_⟩, rfl⟩⟩
  · rintro ⟨ν, rfl⟩
    exact ⟨ν.1.2.1, ν.1.2.2, by have := ν.2; omega⟩
  · have := hμ.2.2
    show μ.rowLen 0 ≤ μ.rowLen (n - 1) + (l - n)
    omega

/-- **The wall of the alcove.** For `n ≤ l` an alcove diagram lies on the wall exactly when `l` is
the least number `ℓ` for which it is an `(n, ℓ)`-diagram. -/
theorem isWall_iff (h : n ≤ l) (μ : Alc n l m) :
    μ.IsWall ↔ IsLeast {ℓ | μ.1.1.IsWenzlDiagram n ℓ} l := by
  have h₁ := μ.1.2.2
  have h₂ := μ.2
  refine ⟨fun hμ => ⟨⟨h₁, by omega⟩, fun ℓ hℓ => ?_⟩, fun hμ => ?_⟩
  · have := hℓ.2
    unfold Alc.IsWall at hμ
    omega
  · by_contra hne
    have : l ≤ l - 1 := hμ.2 ⟨h₁, by unfold Alc.IsWall at hne; omega⟩
    unfold Alc.IsWall at hne
    obtain rfl : l = 0 := by omega
    obtain rfl : n = 0 := by omega
    exact hne rfl

end Published3.Links.KazhdanWenzl
