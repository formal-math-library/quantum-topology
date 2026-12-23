/-
The number of components of a connected sum of links.
-/
import Canon.Knot.PrimeLink

/-!
# Components of a connected sum

A connected sum of two links fuses one component of each and keeps all the others, so the numbers
`n₁`, `n₂` and `n` of components of the summands and of the sum satisfy `n + 1 = n₁ + n₂`.
-/

namespace Knot

namespace Link

open scoped Manifold

variable {n₁ n₂ n : ℕ} {L₁ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
  {L₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- A connected sum fuses one component of each summand and keeps all the others: the numbers of
components satisfy `n + 1 = n₁ + n₂`. -/
theorem IsConnectedSum.card_eq (hs : L₁.IsConnectedSum L₂ L) : n + 1 = n₁ + n₂ := by
  obtain ⟨l₁, l₂, l, i₁, i₂, i, -, -, -, -, hl, hr, hall⟩ := hs
  classical
  choose f hf using fun j : {j : Fin n₁ // j ≠ i₁} => (hl j.1 j.2).2
  choose g hg using fun j : {j : Fin n₂ // j ≠ i₂} => (hr j.1 j.2).2
  let φ : {j : Fin n₁ // j ≠ i₁} ⊕ {j : Fin n₂ // j ≠ i₂} → {j : Fin n // j ≠ i} :=
    Sum.elim (fun j => ⟨f j, (hf j).1⟩) (fun j => ⟨g j, (hg j).1⟩)
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (a | a) (b | b) hab
      · have e : f a = f b := congrArg Subtype.val hab
        have e' : l₁ a.1 = l₁ b.1 := by rw [← (hf a).2, ← (hf b).2, e]
        exact congrArg Sum.inl (Subtype.ext (l₁.injective (congrFun e' 0)).1)
      · exfalso
        have e : f a = g b := congrArg Subtype.val hab
        have e' : l₁ a.1 = l₂ b.1 := by rw [← (hf a).2, ← (hg b).2, e]
        have h1 := (hl a.1 a.2).1 0
        have h2 := (hr b.1 b.2).1 0
        rw [e'] at h1
        exact lt_asymm h1 h2
      · exfalso
        have e : g a = f b := congrArg Subtype.val hab
        have e' : l₂ a.1 = l₁ b.1 := by rw [← (hg a).2, ← (hf b).2, e]
        have h1 := (hr a.1 a.2).1 0
        have h2 := (hl b.1 b.2).1 0
        rw [e'] at h1
        exact lt_asymm h1 h2
      · have e : g a = g b := congrArg Subtype.val hab
        have e' : l₂ a.1 = l₂ b.1 := by rw [← (hg a).2, ← (hg b).2, e]
        exact congrArg Sum.inr (Subtype.ext (l₂.injective (congrFun e' 0)).1)
    · rintro ⟨j', hj'⟩
      rcases hall j' hj' with ⟨j, hj, e⟩ | ⟨j, hj, e⟩
      · refine ⟨Sum.inl ⟨j, hj⟩, Subtype.ext ?_⟩
        have e' : l (f ⟨j, hj⟩) = l j' := by rw [(hf ⟨j, hj⟩).2, e]
        exact (l.injective (congrFun e' 0)).1
      · refine ⟨Sum.inr ⟨j, hj⟩, Subtype.ext ?_⟩
        have e' : l (g ⟨j, hj⟩) = l j' := by rw [(hg ⟨j, hj⟩).2, e]
        exact (l.injective (congrFun e' 0)).1
  have hcard := Fintype.card_of_bijective hφ
  have c : ∀ (m : ℕ) (k : Fin m), Fintype.card {j : Fin m // j ≠ k} = m - 1 := by
    intro m k
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]
  rw [Fintype.card_sum, c, c, c] at hcard
  have p₁ := i₁.pos
  have p₂ := i₂.pos
  have p := i.pos
  omega

end Link

end Knot
