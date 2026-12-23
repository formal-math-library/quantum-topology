import Canon.Lemmas.DAHA.GenusTwo.MacdonaldBasis
import Canon.Published3.DAHA.PieriSum
import Canon.Published3.DAHA.TwistFormula

/-!
# Pieri sums and twist formulas of the genus two spherical DAHA

The proofs about the genus two spherical DAHA have their own q-commutator and twist formulas for the
six knot operators, equal to the official ones, and a Pieri sum for families indexed by the excesses
`(x, y, z)` of a triple `(y + z, x + z, x + y)`. After a rescaling of the family by one factor for
each entry of the triple this is the official Pieri sum.

## Main results

* `Published3.Links.GenusTwoTwists.qCommutator_eq`
* `Published3.Links.GenusTwoTwists.twistImage_eq`
* `Published3.Links.GenusTwoTwists.genusTwoPieriSum_eq`
-/

open GenusTwoDAHA

namespace Published3.Links.GenusTwoTwists

variable {K : Type*} [Field K] (u w : Kˣ)

/-- The two q-commutators are equal. -/
theorem qCommutator_eq (f g : Module.End K (RatFun K)) :
    GenusTwoDAHA.qCommutator u f g = Published3.qCommutator u f g := by
  simp [GenusTwoDAHA.qCommutator, Published3.qCommutator, deformedCommutator, zpow_neg]

/-- The image of the operator of the loop `m` under the twist along the loop `l` is the official
one. -/
theorem twistImage_eq (l m : Loop) : twistImage u w l m = twistedKnotOperator u w l m := by
  have key : ∀ i k : Fin 3, (i = k) = (k = i) := fun i k => propext eq_comm
  rcases l with k | k <;> rcases m with i | i
  · rfl
  · simp [twistImage, twistedKnotOperator, loopsCross, qCommutator_eq, key i k]
  · simp [twistImage, twistedKnotOperator, loopsCross, qCommutator_eq]
  · rfl

variable {u w} {V : Type*} [AddCommGroup V] [Module K V]

/-- **The two Pieri sums.** For generic parameters, if the member of a family `Ψ` at the triple
`(y + z, x + z, x + y)` is that of `G` at the excesses `(x, y, z)`, multiplied by the factors of the
three entries, then so are the Pieri sums at triples with non-negative excesses. -/
theorem genusTwoPieriSum_eq (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2))
    (h₂ : qtBracket ((u : K) ^ 2) ((w : K) ^ 2) (-1) 2 ≠ 0) {Ψ G : ℤ → ℤ → ℤ → V}
    (hΨ : ∀ x y z, Ψ (y + z) (x + z) (x + y) =
      (labelFactor u w (y + z) * labelFactor u w (x + z) * labelFactor u w (x + y)) • G x y z)
    {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    genusTwoPieriSum u w Ψ (y + z) (x + z) (x + y) =
      (labelFactor u w (y + z) * labelFactor u w (x + z) * labelFactor u w (x + y)) •
        pieriSum ((u : K) ^ 2) ((w : K) ^ 2) G x y z := by
  obtain ⟨c₁, c₂, c₃, c₄⟩ := pieriCoefficient_rescale h h₂ hx hy hz
  have e₁ := hΨ x y (z + 1)
  have e₂ := hΨ (x + 1) (y - 1) z
  have e₃ := hΨ (x - 1) (y + 1) z
  have e₄ := hΨ x y (z - 1)
  rw [show y + (z + 1) = y + z + 1 by ring, show x + (z + 1) = x + z + 1 by ring] at e₁
  rw [show y - 1 + z = y + z + -1 by ring, show x + 1 + z = x + z + 1 by ring,
    show x + 1 + (y - 1) = x + y by ring] at e₂
  rw [show y + 1 + z = y + z + 1 by ring, show x - 1 + z = x + z + -1 by ring,
    show x - 1 + (y + 1) = x + y by ring] at e₃
  rw [show y + (z - 1) = y + z + -1 by ring, show x + (z - 1) = x + z + -1 by ring] at e₄
  simp only [sub_eq_add_neg] at c₁ c₂ c₃ c₄
  simp only [genusTwoPieriSum, Finset.sum_pair (show (1 : ℤ) ≠ -1 by decide), e₁, e₂, e₃, e₄,
    pieriSum]
  set L := labelFactor u w (x + y)
  linear_combination (norm := module) c₁ • (L • G x y (z + 1)) +
    c₂ • (L • G (x + 1) (y - 1) z) + c₃ • (L • G (x - 1) (y + 1) z) + c₄ • (L • G x y (z - 1))

end Published3.Links.GenusTwoTwists
