/-
Operators on the fixed points of the Hilbert schemes that add boxes one after the other.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.PieriFactor

/-!
# Chains of Young diagrams

The operators of all slopes on the localised K-theory of the Hilbert schemes of points of the plane
are sums over the chains of Young diagrams, each with one box more than the one before.  The factors
link every box to the one that is added before it, so the last box of a diagram is remembered: a
diagram with a marked box is a pair of diagrams, without this box and with it.

## Main definitions

* `FurtherNotions.HilbertAction.addedWeight q t ν μ`: the weight of the box of `μ` outside `ν`.
* `FurtherNotions.HilbertAction.coverFactor q t ν μ`: the coefficient of the addition of one box.
* `FurtherNotions.HilbertAction.chainOperator q t S`: the operator that adds as many boxes as there are
  exponents in the list `S`.

## Main results

* `FurtherNotions.HilbertAction.chainOperator_single_apply`,
  `FurtherNotions.HilbertAction.chainVector_cons_apply`: the coefficients, by the last box.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

variable {K : Type*} [Field K] (q t : K)

/-- The weight `q^j t^i` of the box `(i, j)` of `μ` outside `ν`, the product if there are more. -/
def addedWeight (ν μ : YoungDiagram) : K :=
  ∏ b ∈ μ.cells \ ν.cells, q ^ b.2 * t ^ b.1

/-- The coefficient of the class of `μ` in the image of that of `ν` under the correspondence of the
pairs of ideals, for a diagram `μ` with one box more than `ν`. -/
def coverFactor (ν μ : YoungDiagram) : K :=
  q⁻¹ * ((1 - q⁻¹) * (1 - t⁻¹))⁻¹ * pieriRatio q t⁻¹ ν μ

/-- A box is added and marked. -/
def addMarked : (YoungDiagram →₀ K) →ₗ[K] (YoungDiagram × YoungDiagram →₀ K) :=
  Finsupp.linearCombination K fun ν =>
    ∑ μ ∈ ν.upperCovers, Finsupp.single (ν, μ) (coverFactor q t ν μ)

/-- A box of the weight `x` is added and marked instead of the box of the weight `w`, with the factor
`1 / (1 - q t w / x)`. -/
def moveMark : Module.End K (YoungDiagram × YoungDiagram →₀ K) :=
  Finsupp.linearCombination K fun p => ∑ μ ∈ p.2.upperCovers, Finsupp.single (p.2, μ)
    (coverFactor q t p.2 μ / (1 - q * t * (addedWeight q t p.1 p.2 / addedWeight q t p.2 μ)))

/-- The multiplication by the power of the weight of the marked box. -/
def markWeight (s : ℤ) : Module.End K (YoungDiagram × YoungDiagram →₀ K) :=
  Finsupp.linearCombination K fun p => Finsupp.single p (addedWeight q t p.1 p.2 ^ s)

/-- The image of the class of `ν` when boxes are added, with the last box marked: the weight of the
box that is added as the `i`th from the end has the `i`th exponent of the list. -/
def chainVector (ν : YoungDiagram) : List ℤ → (YoungDiagram × YoungDiagram →₀ K)
  | [] => 0
  | [s] => markWeight q t s (addMarked q t (Finsupp.single ν 1))
  | s :: s' :: S => markWeight q t s (moveMark q t (chainVector ν (s' :: S)))

/-- **The operator that adds boxes one after the other**, as many as the list `S` has exponents:
`|ν⟩ ↦ ∑ ∏ χ_i^(S_i) K(λ_i, λ_(i-1)) / ∏ (1 - q t χ_(i+1) / χ_i) |μ⟩`, the sum over the chains
`ν = λ_N ⋖ ⋯ ⋖ λ_0 = μ`, where `χ_i` is the weight of the box of `λ_(i-1)` outside `λ_i` and `K`
stands for `coverFactor`. -/
def chainOperator (S : List ℤ) : Module.End K (YoungDiagram →₀ K) :=
  Finsupp.linearCombination K fun ν => (chainVector q t ν S).mapDomain Prod.snd

/-- The operator on the class of a fixed point. -/
theorem chainOperator_single (S : List ℤ) (ν : YoungDiagram) :
    chainOperator q t S (Finsupp.single ν 1) = (chainVector q t ν S).mapDomain Prod.snd := by
  rw [chainOperator, Finsupp.linearCombination_single, one_smul]

/-- The coefficients of the multiplication by a weight. -/
theorem markWeight_apply (s : ℤ) (v : YoungDiagram × YoungDiagram →₀ K)
    (p : YoungDiagram × YoungDiagram) :
    markWeight q t s v p = addedWeight q t p.1 p.2 ^ s * v p := by
  classical
  rw [markWeight, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.smul_single, smul_eq_mul, Finsupp.single_apply]
  rw [Finset.sum_ite_eq' v.support p]
  split_ifs with h
  · ring
  · rw [Finsupp.notMem_support_iff.1 h, mul_zero]

open Classical in
/-- One box: the coefficients. -/
theorem chainVector_singleton_apply (ν : YoungDiagram) (s : ℤ) (lam μ : YoungDiagram) :
    chainVector q t ν [s] (lam, μ) =
      if lam = ν ∧ ν ⋖ μ then addedWeight q t ν μ ^ s * coverFactor q t ν μ else 0 := by
  rw [chainVector, markWeight_apply, addMarked, Finsupp.linearCombination_single, one_smul,
    Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply, Prod.mk.injEq]
  split_ifs with h
  · obtain ⟨rfl, h⟩ := h
    rw [Finset.sum_eq_single μ (fun κ _ hκ => if_neg fun h => hκ h.2) fun hμ =>
      absurd (YoungDiagram.mem_upperCovers.2 (YoungDiagram.covBy_iff.1 h)) hμ, if_pos ⟨rfl, rfl⟩]
  · rw [Finset.sum_eq_zero fun κ hκ => if_neg fun e => h ⟨e.1.symm, ?_⟩, mul_zero]
    rw [← e.2]
    exact YoungDiagram.covBy_iff.2 (YoungDiagram.mem_upperCovers.1 hκ)

open Classical in
/-- The coefficients when the mark moves to a new box. -/
theorem moveMark_apply {v : YoungDiagram × YoungDiagram →₀ K}
    (hv : ∀ p, v p ≠ 0 → p.1 ⋖ p.2) (lam μ : YoungDiagram) :
    moveMark q t v (lam, μ) = if lam ⋖ μ then coverFactor q t lam μ * ∑ κ ∈ lam.lowerCovers,
      v (κ, lam) / (1 - q * t * (addedWeight q t κ lam / addedWeight q t lam μ)) else 0 := by
  rw [moveMark, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [Finset.smul_sum, Finsupp.smul_single, smul_eq_mul, Finsupp.finsetSum_apply,
    Finsupp.single_apply, Prod.mk.injEq]
  split_ifs with h
  · have h1 : ∀ p ∈ v.support, (∑ κ ∈ p.2.upperCovers, if p.2 = lam ∧ κ = μ then
        v p * (coverFactor q t p.2 κ /
          (1 - q * t * (addedWeight q t p.1 p.2 / addedWeight q t p.2 κ))) else 0) =
        if p.2 = lam then v p * (coverFactor q t lam μ /
          (1 - q * t * (addedWeight q t p.1 lam / addedWeight q t lam μ))) else 0 := by
      rintro ⟨κ, ρ⟩ -
      dsimp only
      split_ifs with hp
      · subst hp
        rw [Finset.sum_eq_single μ (fun κ _ hκ => if_neg fun h => hκ h.2) fun hμ =>
          absurd (YoungDiagram.mem_upperCovers.2 (YoungDiagram.covBy_iff.1 h)) hμ,
          if_pos ⟨rfl, rfl⟩]
      · exact Finset.sum_eq_zero fun _ _ => if_neg fun h => hp h.1
    rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij_ne_zero (fun p _ _ => p.1) ?_ ?_ ?_ ?_
    · rintro ⟨κ, ρ⟩ hp -
      obtain ⟨h2, rfl⟩ := Finset.mem_filter.1 hp
      exact YoungDiagram.mem_lowerCovers_iff_covBy.2 (hv _ (Finsupp.mem_support_iff.1 h2))
    · rintro ⟨κ, ρ⟩ hp - ⟨κ', ρ'⟩ hp' - h2
      exact Prod.ext h2 ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp').2.symm)
    · intro κ hκ hne
      have h2 : v (κ, lam) ≠ 0 := fun h => hne (by rw [h, zero_div, mul_zero])
      refine ⟨(κ, lam), Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 h2, rfl⟩, ?_, rfl⟩
      intro h3
      exact hne (by rw [← h3]; ring)
    · rintro ⟨κ, ρ⟩ hp -
      obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hp
      ring
  · refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun κ hκ => if_neg fun e => h ?_
    rw [← e.1, ← e.2]
    exact YoungDiagram.covBy_iff.2 (YoungDiagram.mem_upperCovers.1 hκ)

/-- The marked box of a diagram in a chain can be removed. -/
theorem covBy_of_chainVector_ne_zero (ν : YoungDiagram) (S : List ℤ) :
    ∀ p, chainVector q t ν S p ≠ 0 → p.1 ⋖ p.2 := by
  induction S using List.twoStepInduction with
  | nil => exact fun p hp => absurd rfl hp
  | singleton s =>
    rintro ⟨lam, μ⟩ hp
    rw [chainVector_singleton_apply] at hp
    by_contra hc
    exact hp (if_neg fun h => hc (by rw [h.1]; exact h.2))
  | cons_cons s s' S _ ih =>
    rintro ⟨lam, μ⟩ hp
    rw [chainVector, markWeight_apply, moveMark_apply q t (ih s')] at hp
    by_contra hc
    exact hp (by rw [if_neg hc, mul_zero])

open Classical in
/-- **The coefficients by the last box**: a chain to `μ` through `lam` ends with the box of `μ`
outside `lam`. -/
theorem chainVector_cons_apply (ν : YoungDiagram) (s s' : ℤ) (S : List ℤ) (lam μ : YoungDiagram) :
    chainVector q t ν (s :: s' :: S) (lam, μ) = if lam ⋖ μ then
      addedWeight q t lam μ ^ s * coverFactor q t lam μ * ∑ κ ∈ lam.lowerCovers,
        chainVector q t ν (s' :: S) (κ, lam) /
          (1 - q * t * (addedWeight q t κ lam / addedWeight q t lam μ)) else 0 := by
  rw [chainVector, markWeight_apply,
    moveMark_apply q t (covBy_of_chainVector_ne_zero q t ν (s' :: S)), mul_ite, mul_zero, mul_assoc]

/-- The coefficients of the operator: a sum over the last box. -/
theorem chainOperator_single_apply (S : List ℤ) (ν μ : YoungDiagram) :
    chainOperator q t S (Finsupp.single ν 1) μ =
      ∑ lam ∈ μ.lowerCovers, chainVector q t ν S (lam, μ) := by
  classical
  rw [chainOperator_single, Finsupp.mapDomain, Finsupp.sum, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [← Finset.sum_filter]
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.1) ?_ ?_ ?_ ?_
  · rintro ⟨lam, ρ⟩ hp hne
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hp
    exact YoungDiagram.mem_lowerCovers_iff_covBy.2 (covBy_of_chainVector_ne_zero q t ν S _ hne)
  · rintro ⟨κ, ρ⟩ hp - ⟨κ', ρ'⟩ hp' - h2
    exact Prod.ext h2 ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hp').2.symm)
  · intro κ _ hne
    exact ⟨(κ, μ), Finset.mem_filter.2 ⟨Finsupp.mem_support_iff.2 hne, rfl⟩, hne, rfl⟩
  · rintro ⟨κ, ρ⟩ hp -
    obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hp
    rfl

end FurtherNotions.HilbertAction

end
