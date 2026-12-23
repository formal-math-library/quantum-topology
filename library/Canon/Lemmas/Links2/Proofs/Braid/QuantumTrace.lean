import Canon.Bridge.Proofs.KnotPolynomial.ColouredTrace
import Canon.Lemmas.LaurentPolynomial.Units

/-!
# The state sum of a coloured closed braid and the quantum trace

`Canon.BraidWord.braidValue` sums, in any commutative ring with a unit `A`, over the labels of the
strands of a closed braid word whose components have given dimensions. It is the quantum trace
`ColoredJones.quantumTraceB` of the word, read at `T = A⁻¹`.

## Main results

* `Published2.Links.Braid.braidValue_eq_quantumTraceB`
-/

noncomputable section

open LaurentPolynomial

namespace Published2.Links.Braid

open Canon.BraidWord (braidValue)
open ColoredJones (colourAfter quantumTraceB)

variable {m : ℕ} {C : Type*} [Fintype C]

/-- In the ring of Laurent polynomials, for colours that are constant along the components. -/
private theorem braidValue_laurentVariable (w : List (Fin (m - 1) × Bool)) (c : Fin m → C)
    (n : C → ℕ) (hc : colourAfter w c = c) :
    braidValue Canon.laurentVariable w c n = invert (quantumTraceB w (n ∘ c)) := by
  classical
  exact Canon.QHolonomicity.intLaurentToRatFunc_injective
    (ColoredJones.intLaurentToRatFunc_braidValue n w c hc)

/-- **The state sum is the quantum trace.** Let the positions at the top of the word `w` carry the
dimensions `n (c p)`, and let these come back to their places at the bottom, so that every component
of the closed braid has one dimension. For every unit `A` of a commutative ring the state sum
`Canon.BraidWord.braidValue` is the value of the quantum trace `ColoredJones.quantumTraceB` at
`T = A⁻¹`. -/
theorem braidValue_eq_quantumTraceB {R : Type*} [CommRing R] (A : Rˣ)
    (w : List (Fin (m - 1) × Bool)) (c : Fin m → C) (n : C → ℕ)
    (h : colourAfter w (n ∘ c) = n ∘ c) :
    braidValue A w c n = eval₂ (Int.castRingHom R) A⁻¹ (quantumTraceB w (n ∘ c)) := by
  -- colours of the same dimension get one representative
  obtain ⟨r, hr, hc⟩ : ∃ r : C → C, (∀ q, n (r q) = n q) ∧ colourAfter w (r ∘ c) = r ∘ c := by
    obtain hC | hC := isEmpty_or_nonempty C
    · exact ⟨id, fun _ => rfl, funext fun p => isEmptyElim (c p)⟩
    · refine ⟨Function.invFun n ∘ n, fun q => Function.invFun_eq ⟨q, rfl⟩, ?_⟩
      rw [Function.comp_assoc, ColoredJones.colourAfter_comp, h]
  have hv : braidValue A w (r ∘ c) n = braidValue A w c n := by
    simp only [braidValue, Canon.BraidWord.colourBox, Canon.BraidWord.closedSum,
      Function.comp_apply, hr]
  have hn : n ∘ r ∘ c = n ∘ c := funext fun p => hr (c p)
  have hA : Units.map (eval₂ (Int.castRingHom R) A : ℤ[T;T⁻¹] →* R) Canon.laurentVariable = A :=
    Units.ext ((eval₂_T _ A 1).trans (congrArg Units.val (zpow_one A)))
  rw [← hv, ← hn, ← LaurentPolynomial.eval₂_invert, ← braidValue_laurentVariable w (r ∘ c) n hc,
    Canon.BraidWord.map_braidValue, hA]

end Published2.Links.Braid
