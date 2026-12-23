/-
The complex structure of pairs of operators which are complex linear on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.ComplexPairs

/-!
# The complex structure of pairs

Let `A` be a complex structure on the ends of a manifold, cut off in the interior, and let `s` be
the function with `s ^ 2 - A ^ 2 = 1`.  Then `(u, v) ↦ (A u - s v, s u - A v)` is a complex
structure of pairs.  It respects two operators side by side if these are complex linear on the ends
and differ there only.

## Main definition

* `FurtherProofs.InstantonKnot.pairStructure A s`: the complex structure.

## Main results

* `FurtherProofs.InstantonKnot.pairStructure_comp_self`: its square.
* `FurtherProofs.InstantonKnot.isAlmostComplex_pairStructure`: operators side by side.
-/

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {A s : E →L[ℝ] E} {A' s' : F →L[ℝ] F} {D D' : E →L[ℝ] F}

/-- The complex structure of pairs: `A` and `-A` on the ends, the exchange off the ends. -/
def pairStructure (A s : E →L[ℝ] E) : E × E →L[ℝ] E × E :=
  (A ∘L .fst ℝ E E - s ∘L .snd ℝ E E).prod (s ∘L .fst ℝ E E - A ∘L .snd ℝ E E)

theorem pairStructure_apply (x : E × E) :
    pairStructure A s x = (A x.1 - s x.2, s x.1 - A x.2) := rfl

/-- **The square of the complex structure.** -/
theorem pairStructure_comp_self (h : ∀ u, A (s u) = s (A u)) (hA : ∀ u, A (A u) = s (s u) - u) :
    pairStructure A s ∘L pairStructure A s = -.id ℝ (E × E) := by
  refine ContinuousLinearMap.ext fun x => Prod.ext ?_ ?_
  · change A (A x.1 - s x.2) - s (s x.1 - A x.2) = -x.1
    simp only [map_sub, h, hA]
    abel
  · change s (A x.1 - s x.2) - A (s x.1 - A x.2) = -x.2
    simp only [map_sub, h, hA]
    abel

/-- **Operators side by side respect the complex structure** up to limits of operators of finite
rank. -/
theorem isAlmostComplex_pairStructure (hA : IsAlmostComplex A A' D) (hA' : IsAlmostComplex A A' D')
    (h : D ∘L s - s' ∘L D' ∈ approximable E F) (h' : D' ∘L s - s' ∘L D ∈ approximable E F) :
    IsAlmostComplex (pairStructure A s) (pairStructure A' s') (D.prodMap D') := by
  have h1 := sub_mem (mem_approximable_comp hA (.fst ℝ E E)) (mem_approximable_comp h (.snd ℝ E E))
  have h2 := sub_mem (mem_approximable_comp h' (.fst ℝ E E))
    (mem_approximable_comp hA' (.snd ℝ E E))
  refine mem_approximable_prod ((congrArg (· ∈ approximable (E × E) F)
    (ContinuousLinearMap.ext fun x => ?_)).mp h1) ((congrArg (· ∈ approximable (E × E) F)
      (ContinuousLinearMap.ext fun x => ?_)).mp h2)
  · change D (A x.1) - A' (D x.1) - (D (s x.2) - s' (D' x.2)) =
      D (A x.1 - s x.2) - (A' (D x.1) - s' (D' x.2))
    rw [map_sub]
    abel
  · change D' (s x.1) - s' (D x.1) - (D' (A x.2) - A' (D' x.2)) =
      D' (s x.1 - A x.2) - (s' (D x.1) - A' (D' x.2))
    rw [map_sub]
    abel

end FurtherProofs.InstantonKnot
