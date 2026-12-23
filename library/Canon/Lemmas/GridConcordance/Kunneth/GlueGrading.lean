/-
The grading and the level of a glued pair of generators.
-/
import Canon.Lemmas.GridConcordance.Hat.Basis
import Canon.Lemmas.GridConcordance.Kunneth.BlockGrading
import Canon.Lemmas.GridConcordance.Kunneth.BlockTensor

/-!
# The gradings of glued generators

A generator of a grid complex and a generator of the inner lines of a second diagram glue to a
generator of the block sum with the decorations exchanged, the latter being read in the second
diagram through its lower left corner, with exponent zero there.  Its Maslov grading and its
Alexander level are the sums of those of the two.

## Main results

* `GridConcordance.hatDegree_glueGen`, `GridConcordance.hatLevel_glueGen`.
-/

open Fin Equiv

namespace GridConcordance

open Grid

variable {o k : ℕ} {G₁ : Diagram (o + 1)} {G₂ : Diagram (k + 1)}

/-- The exponents of a glued generator add up to those of the two parts. -/
theorem sum_glueGen_snd (g₁ : Perm (Fin (o + 1)) × (Fin (o + 1) → ℕ))
    (v : Perm (Fin k) × (Fin k → ℕ)) :
    ∑ j, ((glueGen g₁ v).2 j : ℤ) =
      ∑ j, (g₁.2 j : ℤ) + ∑ j, ((Fin.cons 0 v.2 : Fin (k + 1) → ℕ) j : ℤ) := by
  rw [sum_block, Fin.sum_univ_succ (n := k)]
  simp [glueGen]

/-- **The grading of a glued generator is the sum.** -/
theorem hatDegree_glueGen (h₂ : G₂.IsBlockRight) {F : Diagram (o + 1 + k)}
    {F₁ : Diagram (o + 1)} {F₂ : Diagram (k + 1)} (hF : F.O = (Diagram.blockSum G₁ h₂).X)
    (hF₁ : F₁.O = G₁.X) (hF₂ : F₂.O = G₂.X) (g₁ : Perm (Fin (o + 1)) × (Fin (o + 1) → ℕ))
    (v : Perm (Fin k) × (Fin k → ℕ)) :
    hatDegree F (glueGen g₁ v) =
      hatDegree F₁ g₁ + hatDegree F₂ (cornerState v.1, Fin.cons 0 v.2) := by
  unfold hatDegree
  rw [sum_glueGen_snd,
    show F.maslov (glueGen g₁ v).1 = F₁.maslov g₁.1 + F₂.maslov (cornerState v.1) by
      simp only [glueGen]
      rw [maslov_blockSum_of_exchange h₂ hF hF₁ hF₂]]
  ring

/-- **The level of a glued generator is the sum**, for diagrams of knots. -/
theorem hatLevel_glueGen (h₂ : G₂.IsBlockRight) {F : Diagram (o + 1 + k)}
    {F₁ : Diagram (o + 1)} {F₂ : Diagram (k + 1)} (hFO : F.O = (Diagram.blockSum G₁ h₂).X)
    (hFX : F.X = (Diagram.blockSum G₁ h₂).O) (hF₁O : F₁.O = G₁.X) (hF₁X : F₁.X = G₁.O)
    (hF₂O : F₂.O = G₂.X) (hF₂X : F₂.X = G₂.O)
    (hG₁ : ∀ i j, G₁.next.SameCycle i j) (hG₂ : ∀ i j, G₂.next.SameCycle i j)
    (g₁ : Perm (Fin (o + 1)) × (Fin (o + 1) → ℕ)) (v : Perm (Fin k) × (Fin k → ℕ)) :
    hatLevel F (glueGen g₁ v) =
      hatLevel F₁ g₁ + hatLevel F₂ (cornerState v.1, Fin.cons 0 v.2) := by
  unfold hatLevel
  rw [sum_glueGen_snd,
    show F.totalAlexander (glueGen g₁ v).1 =
        F₁.totalAlexander g₁.1 + F₂.totalAlexander (cornerState v.1) by
      simp only [glueGen]
      rw [totalAlexander_blockSum_of_exchange h₂ hFO hFX hF₁O hF₁X hF₂O hF₂X hG₁ hG₂]]
  ring

end GridConcordance
