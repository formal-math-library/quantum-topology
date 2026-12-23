/-
Primitive first cohomology of cyclic covers of the double cover of a pretzel knot.
-/
import Canon.Lemmas.CassonGordon.PrimitiveCrossed.Cohomology
import Canon.Lemmas.Knot.PretzelCover.Generators

/-!
# Primitive first cohomology over the glued space

Let a cyclic quotient covering of the glued space have the values `α i` on the circles round the
centres and `η` on the fibre.  If `η ≠ 1` its first cohomology has no primitive part.  If
`η = 1`, some `α i ≠ 1` and no parameter is zero, the primitive part has dimension at most
`φ(N)`, and none if some `α i = 1`.

## Main results

* `Knot.PretzelCover.primitivePart_one_eq_bot`.
* `Knot.PretzelCover.finrank_primitivePart_one_le`.
-/

open AlgebraicTopology FundamentalGroup

noncomputable section

namespace Knot.PretzelCover

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p : Fin 3 → ℤ} {E : Type} [TopologicalSpace E]
  {G : Type} [CommGroup G] [MulAction G E] [ContinuousConstSMul G E] {q : E → space σ p}
  (hq : IsQuotientCoveringMap q G) {e : E} {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g)
  (hfin : IsOfFinOrder g) (χ : FundamentalGroup (space σ p) (q e) →* G)
  (hχ : ∀ γ, hq.fundamentalGroupToMulOpposite ⟨e, rfl⟩ γ = MulOpposite.op (χ γ))
include hσ hσ1 hg hfin hχ

/-- **A fibre that does not lift kills the primitive first cohomology.** -/
theorem primitivePart_one_eq_bot
    (hf : ∀ x, RepresentsLoop x (fibreLoop hσ hσ1 p) → χ x ≠ 1) :
    CassonGordon.primitivePart (orderOf g) (cohomologyRep G E 1 g) = ⊥ := by
  have := pathConnectedSpace_space hσ hσ1 (p := p)
  obtain ⟨c, k, -, hk, hgen, hcomm, -, -⟩ := exists_generators hσ hσ1 (q e)
  refine CassonGordon.primitivePart_one_eq_bot_of_central hq e hg hfin χ hχ hgen ?_ (hf k hk)
  rintro a (rfl | rfl | rfl)
  exacts [hcomm 0, hcomm 1, Commute.refl a]

/-- **A fibre that lifts**: with a centre circle that does not lift the primitive first
cohomology has dimension at most `φ(N)`, and is zero when another one lifts. -/
theorem finrank_primitivePart_one_le (hp : ∀ i, p i ≠ 0) {α : Fin 3 → G}
    (hc : ∀ i x, RepresentsLoop x (centreLoop hσ hσ1 p i) → χ x = α i)
    (hf : ∀ x, RepresentsLoop x (fibreLoop hσ hσ1 p) → χ x = 1) {i : Fin 3} (hi : α i ≠ 1) :
    FiniteDimensional ℚ
        (CassonGordon.primitivePart (orderOf g) (cohomologyRep G E 1 g)) ∧
      Module.finrank ℚ (CassonGordon.primitivePart (orderOf g) (cohomologyRep G E 1 g)) ≤
        (orderOf g).totient ∧
      ((∃ j, α j = 1) →
        CassonGordon.primitivePart (orderOf g) (cohomologyRep G E 1 g) = ⊥) := by
  have := pathConnectedSpace_space hσ hσ1 (p := p)
  obtain ⟨c, k, hcl, hk, hgen, hcomm, hrel, hprod⟩ := exists_generators hσ hσ1 (q e)
  have hrot : ∀ j, c j * c (j + 1) * c (j + 2) = 1 := by
    have h1 : c 1 * c 2 * c 0 = 1 := by
      calc c 1 * c 2 * c 0 = (c 0)⁻¹ * (c 0 * c 1 * c 2) * c 0 := by group
        _ = 1 := by rw [hprod, mul_one, inv_mul_cancel]
    have h2 : c 2 * c 0 * c 1 = 1 := by
      calc c 2 * c 0 * c 1 = c 2 * (c 0 * c 1 * c 2) * (c 2)⁻¹ := by group
        _ = 1 := by rw [hprod, mul_one, mul_inv_cancel]
    intro j
    fin_cases j
    exacts [hprod, h1, h2]
  have hmem : ∀ j, c j ∈ ({c i, c (i + 1), c (i + 2), k} : Set _) := by
    intro j
    obtain rfl | rfl | rfl : j = i ∨ j = i + 1 ∨ j = i + 2 := by
      fin_cases i <;> fin_cases j <;> decide
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))]
  have hgen' : Subgroup.closure {c i, c (i + 1), c (i + 2), k} = ⊤ := by
    refine eq_top_iff.2 (hgen.symm.le.trans (Subgroup.closure_mono ?_))
    rintro x (rfl | rfl | rfl)
    exacts [hmem 0, hmem 1, Or.inr (Or.inr (Or.inr rfl))]
  obtain ⟨hfd, hle, hbot⟩ := CassonGordon.finrank_primitivePart_one_le hq e hg hfin χ hχ hgen'
    (hrot i) (hcomm i) (hf k hk) (fun h => hi ((hc i _ (hcl i)).symm.trans h)) (hp (i + 1))
    (hp (i + 2)) (hrel _) (hrel _)
  refine ⟨hfd, hle, fun ⟨j, hj⟩ => hbot ?_⟩
  rw [hc _ _ (hcl _), hc _ _ (hcl _)]
  obtain rfl | rfl | rfl : j = i ∨ j = i + 1 ∨ j = i + 2 := by
    fin_cases i <;> fin_cases j <;> decide
  exacts [absurd hj hi, Or.inl hj, Or.inr hj]

end Knot.PretzelCover
