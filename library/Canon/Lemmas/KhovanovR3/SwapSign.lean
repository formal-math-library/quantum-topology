/-
Signs of the edges of a cube of smoothings after an exchange of two crossings.
-/
import Canon.Lemmas.Khovanov.CubeGauge
import Canon.Lemmas.KhovanovR3.CubePullback

/-!
# Signs of a cube after an exchange of two crossings

The standard signs `KhovanovB.CubeCommutes.edgeSign` of the edges of the cube of smoothings depend
on the order of the crossings.  This file collects what the third Reidemeister move needs about
the signs obtained from the standard ones by a relabelling of the crossings, in particular by the
exchange of two crossings.

## Main definitions and results

* `KhovanovR3.pullSign`: the standard signs read through a bijection of the crossings.
* `KhovanovR3.swapSign`: the standard signs with two crossings exchanged.
* `KhovanovR3.pullSign_mul_self`, `KhovanovR3.pullSign_antisymm`, and the same for `swapSign`:
  these signs have square one and their two products around every square of the cube are
  opposite.
* `KhovanovR3.exists_gauge_of_antisymm`: two systems of signs with these two properties differ by
  signs of the states at the two ends of every edge.
-/

namespace KhovanovR3

open Function KhovanovB KhovanovB.CubeCommutes

variable {n n' : ℕ}

/-- The standard signs of the cube on the crossings `Fin n'`, read on the crossings `Fin n`
through the bijection `e`: the edge that changes the crossing `c` in the state `s` gets the
standard sign of the edge that changes `e c` in the state `s ∘ e.symm`. -/
def pullSign (e : Fin n ≃ Fin n') (s : Fin n → Bool) (c : Fin n) : ℤ :=
  edgeSign (s ∘ e.symm) (e c)

/-- The standard signs of the cube with the crossings `k₁` and `k₂` exchanged. -/
def swapSign (k₁ k₂ : Fin n) (s : Fin n → Bool) (c : Fin n) : ℤ :=
  edgeSign (s ∘ Equiv.swap k₁ k₂) (Equiv.swap k₁ k₂ c)

/-- The standard signs read through a bijection of the crossings have square one. -/
theorem pullSign_mul_self (e : Fin n ≃ Fin n') (s : Fin n → Bool) (c : Fin n) :
    pullSign e s c * pullSign e s c = 1 :=
  CubeRelabel.edgeSign_mul_self _ _

/-- The two products of the standard signs, read through a bijection of the crossings, around a
square of the cube are opposite. -/
theorem pullSign_antisymm (e : Fin n ≃ Fin n') (s : Fin n → Bool) (c c' : Fin n) (hne : c ≠ c')
    (hc : s c = false) (hc' : s c' = false) :
    pullSign e s c * pullSign e (update s c true) c' =
      -(pullSign e s c' * pullSign e (update s c' true) c) := by
  unfold pullSign
  rw [update_comp_equiv_symm, update_comp_equiv_symm]
  refine edgeSign_antisymm (s ∘ e.symm) (fun h => hne (e.injective h)) ?_ ?_
  · rw [comp_apply, Equiv.symm_apply_apply, hc]
  · rw [comp_apply, Equiv.symm_apply_apply, hc']

/-- The standard signs with two crossings exchanged have square one. -/
theorem swapSign_mul_self (k₁ k₂ : Fin n) (s : Fin n → Bool) (c : Fin n) :
    swapSign k₁ k₂ s c * swapSign k₁ k₂ s c = 1 :=
  CubeRelabel.edgeSign_mul_self _ _

/-- The two products of the standard signs with two crossings exchanged around a square of the
cube are opposite. -/
theorem swapSign_antisymm (k₁ k₂ : Fin n) (s : Fin n → Bool) (c c' : Fin n) (hne : c ≠ c')
    (hc : s c = false) (hc' : s c' = false) :
    swapSign k₁ k₂ s c * swapSign k₁ k₂ (update s c true) c' =
      -(swapSign k₁ k₂ s c' * swapSign k₁ k₂ (update s c' true) c) :=
  pullSign_antisymm (Equiv.swap k₁ k₂) s c c' hne hc hc'

/-- **Two systems of signs on the cube differ by a gauge.**  If two systems of signs on the edges
of the cube have square one and their two products around every square are opposite, then they
differ by the signs `η` of the states at the two ends of every edge. -/
theorem exists_gauge_of_antisymm (sgn sgn' : (Fin n → Bool) → Fin n → ℤ)
    (h1 : ∀ s c, sgn s c * sgn s c = 1)
    (hanti : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sgn s c * sgn (update s c true) c' = -(sgn s c' * sgn (update s c' true) c))
    (h1' : ∀ s c, sgn' s c * sgn' s c = 1)
    (hanti' : ∀ s c c', c ≠ c' → s c = false → s c' = false →
      sgn' s c * sgn' (update s c true) c' = -(sgn' s c' * sgn' (update s c' true) c)) :
    ∃ η : (Fin n → Bool) → ℤ, (∀ s, η s * η s = 1) ∧
      ∀ s c, s c = false → sgn s c = η s * sgn' s c * η (update s c true) := by
  obtain ⟨η, hη, h⟩ := CubeGauge.exists_gauge sgn h1 hanti
  obtain ⟨η', hη', h'⟩ := CubeGauge.exists_gauge sgn' h1' hanti'
  refine ⟨fun s => η s * η' s, fun s => ?_, fun s c hc => ?_⟩
  · linear_combination (η' s * η' s) * hη s + hη' s
  · rw [h s c hc, h' s c hc]
    linear_combination (-(η s * edgeSign s c * η (update s c true))) *
      ((η' s * η' s) * hη' (update s c true) + hη' s)

end KhovanovR3
