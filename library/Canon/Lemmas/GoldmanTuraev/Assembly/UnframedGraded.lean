/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.GoldmanTuraev.Assembly.AssociatedGraded

/-!
# Turaev's cobracket on the associated graded space

Turaev's cobracket is the framed cobracket modulo the pairs with a trivial loop. So the associated
graded cobracket `GoldmanTuraev.gradedCobracket` is the framed one, read at the pairs of nonempty
words: it is the map that Turaev's cobracket induces, and it is `δ^alg` there.

## Main results

* `GoldmanTuraev.IsSpecialExpansion.gradedCobracket_extendLoops`: the associated graded cobracket is
  the map induced by Turaev's cobracket.
* `GoldmanTuraev.IsSpecialExpansion.gradedCobracket_eq_divCobracket`: for every special expansion it
  is `δ^alg` at the pairs of nonempty words.
-/

open scoped TensorProduct

noncomputable section

set_option maxSynthPendingDepth 3

namespace GoldmanTuraev

open KV GradedCompletion

variable {K : Type*} [Field K] [CharZero K] {n : ℕ} {P : PlanarSurface n} {γ : Fin n → P.Pi}
  {θ : P.Pi →* Ass K (Fin n)} {f : Goldman.FreeLoopClass P.carrier → CyclicSeries K (Fin n)}

/-- At a pair of nonempty words every representative of a value of Turaev's cobracket has the
coefficient of the framed cobracket. -/
theorem IsInducedMap.pairCoeff_eq_framed (hf : IsInducedMap θ f) (hγ : P.IsStandardSystem γ)
    {x : LoopModule K P} {z : LoopModule K P ⊗[K] LoopModule K P}
    (hz : (trivialPairs K P).mkQ z = turaevCobracket K P x) {cd : Cycle (Fin n) × Cycle (Fin n)}
    (hcd : cd.1.length ≠ 0 ∧ cd.2.length ≠ 0) :
    pairCoeff f cd z = pairCoeff f cd (framedTuraevCobracket K P x) := by
  obtain ⟨c, -, hT⟩ := exists_hasFormulas K hγ
  rw [← sub_eq_zero, ← map_sub]
  exact pairCoeff_eq_zero_of_mem_trivialPairs hf
    ((Submodule.Quotient.eq _).1 (hz.trans (LinearMap.congr_fun hT x))) hcd

/-- The associated graded cobracket is the associated graded framed one, read at the pairs of
nonempty words. -/
theorem IsSpecialExpansion.gradedCobracket_eq_framed (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) (s : CyclicSeries K (Fin n)) {cd : Cycle (Fin n) × Cycle (Fin n)}
    (hcd : cd.1.length ≠ 0 ∧ cd.2.length ≠ 0) :
    gradedCobracket hθ hf s cd = gradedFramedCobracket hθ hf s cd :=
  (if_neg (not_or.2 hcd)).trans <| Finset.sum_congr rfl fun u _ => congrArg (s u * ·) <|
    hf.pairCoeff_eq_framed hθ.2.2.2.1 (Quotient.out_eq _) hcd

/-- **The associated graded cobracket is the map induced by Turaev's cobracket**: if `x` lies in the
step `m` of the filtration, it sends the part of length `m` of the image of `x` to the part of total
length `m - 1` of the image of the cobracket of `x`, read at the pairs of nonempty words. -/
theorem IsSpecialExpansion.gradedCobracket_extendLoops (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) {cd : Cycle (Fin n) × Cycle (Fin n)}
    (hcd : cd.1.length ≠ 0 ∧ cd.2.length ≠ 0) {x : LoopModule K P}
    (hx : x ∈ loopFiltration K P (cd.1.length + cd.2.length + 1))
    {z : LoopModule K P ⊗[K] LoopModule K P}
    (hz : (trivialPairs K P).mkQ z = turaevCobracket K P x) :
    gradedCobracket hθ hf (extendLoops f x) cd = pairCoeff f cd z := by
  rw [hθ.gradedCobracket_eq_framed hf _ hcd, hθ.gradedFramedCobracket_extendLoops hf hx,
    hf.pairCoeff_eq_framed hθ.2.2.2.1 hz hcd]

/-- **The associated graded cobracket is `δ^alg`** at the pairs of nonempty words, for every special
expansion. -/
theorem IsSpecialExpansion.gradedCobracket_eq_divCobracket (hθ : IsSpecialExpansion γ θ)
    (hf : IsInducedMap θ f) (s : CyclicSeries K (Fin n)) {cd : Cycle (Fin n) × Cycle (Fin n)}
    (hcd : cd.1.length ≠ 0 ∧ cd.2.length ≠ 0) :
    gradedCobracket hθ hf s cd = divCobracket s cd := by
  rw [hθ.gradedCobracket_eq_framed hf s hcd, hθ.gradedFramedCobracket_eq_divCobracket hf]

end GoldmanTuraev

end
