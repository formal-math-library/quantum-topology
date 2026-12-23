/-
Primitive first cohomology of the covers of homology characters of the glued space.
-/
import Canon.Lemmas.Knot.PretzelCover.Betti
import Canon.Lemmas.Knot.PretzelCover.Homology

/-!
# The covers of homology characters

Let a quotient covering of the glued space by `ℤ/M` have the holonomy of a character `θ` of the
first homology, and let `g` have order `M`.  If `θ` does not vanish on the fibre the primitive
first cohomology at `g` is zero; if it vanishes there and not on the circle round some centre it
has dimension at most `η φ(M)`, where `η` is zero if `θ` vanishes round another centre and one
otherwise.

## Main results

* `Knot.PretzelCover.finrank_primitivePart_eq_zero`.
* `Knot.PretzelCover.finrank_primitivePart_le_mul`.
-/

open AlgebraicTopology FundamentalGroup CassonGordon

noncomputable section

namespace Knot.PretzelCover

variable {σ : ℝ} (hσ : 0 < σ) (hσ1 : σ < 1) {p : Fin 3 → ℤ} {E : Type} [TopologicalSpace E]
  {M : ℕ} [NeZero M] [MulAction (Multiplicative (ZMod M)) E]
  [ContinuousConstSMul (Multiplicative (ZMod M)) E] {π : C(E, space σ p)}
  (hπ : IsQuotientCoveringMap π (Multiplicative (ZMod M))) {x₀ : space σ p} (e₀ : π ⁻¹' {x₀})
  (θ : firstHomology σ p →+ ZMod M)
  (hhol : ∀ γ : FundamentalGroup (space σ p) x₀,
    hπ.fundamentalGroupToMulOpposite e₀ γ =
      MulOpposite.op (Multiplicative.ofAdd (θ (intLoopClass x₀ (Additive.ofMul γ)))))
  {g : Multiplicative (ZMod M)} (hg : orderOf g = M)

include hg in
/-- An element of full order generates. -/
private theorem mem_zpowers_of_orderOf_eq (x : Multiplicative (ZMod M)) :
    x ∈ Subgroup.zpowers g := by
  rw [Subgroup.eq_top_of_card_eq (Subgroup.zpowers g) (by
    rw [Nat.card_zpowers, hg, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])]
  exact Subgroup.mem_top x

include hσ hσ1 hhol hg in
/-- **A fibre seen by the character.** -/
theorem finrank_primitivePart_eq_zero
    (hf : ∀ γ, RepresentsLoop γ (fibreLoop hσ hσ1 p) →
      θ (intLoopClass x₀ (Additive.ofMul γ)) ≠ 0) :
    Module.finrank ℚ
      (primitivePart M (cohomologyRep (Multiplicative (ZMod M)) E 1 g)) = 0 := by
  obtain ⟨e, he⟩ := e₀
  obtain rfl : π e = x₀ := he
  have h := primitivePart_one_eq_bot hσ hσ1 hπ (mem_zpowers_of_orderOf_eq hg)
    (isOfFinOrder_of_finite g)
    (AddMonoidHom.toMultiplicativeRight (θ.comp (intLoopClass (π e)))) hhol
    fun γ hγ h1 => hf γ hγ (congrArg Multiplicative.toAdd h1)
  rw [hg] at h
  rw [h, finrank_bot]

include hσ hσ1 hhol hg in
/-- **A fibre which lifts.** -/
theorem finrank_primitivePart_le_mul (hp : ∀ i, p i ≠ 0) {α : Fin 3 → ZMod M}
    (hc : ∀ i γ, RepresentsLoop γ (centreLoop hσ hσ1 p i) →
      θ (intLoopClass x₀ (Additive.ofMul γ)) = α i)
    (hf : ∀ γ, RepresentsLoop γ (fibreLoop hσ hσ1 p) →
      θ (intLoopClass x₀ (Additive.ofMul γ)) = 0)
    {i : Fin 3} (hi : α i ≠ 0) {η : ℕ} (hη : (∀ j, α j ≠ 0) → 1 ≤ η) :
    Module.finrank ℚ (primitivePart M (cohomologyRep (Multiplicative (ZMod M)) E 1 g)) ≤
      η * M.totient := by
  obtain ⟨e, he⟩ := e₀
  obtain rfl : π e = x₀ := he
  obtain ⟨-, hle, hbot⟩ := finrank_primitivePart_one_le hσ hσ1 hπ (mem_zpowers_of_orderOf_eq hg)
    (isOfFinOrder_of_finite g)
    (AddMonoidHom.toMultiplicativeRight (θ.comp (intLoopClass (π e)))) hhol hp
    (α := fun j => Multiplicative.ofAdd (α j))
    (fun j γ hγ => congrArg Multiplicative.ofAdd (hc j γ hγ))
    (fun γ hγ => congrArg Multiplicative.ofAdd (hf γ hγ))
    (fun h => hi (congrArg Multiplicative.toAdd h))
  rw [hg] at hle hbot
  by_cases hall : ∀ j, α j ≠ 0
  · exact hle.trans (Nat.le_mul_of_pos_left _ (hη hall))
  · push Not at hall
    obtain ⟨j, hj⟩ := hall
    rw [hbot ⟨j, congrArg Multiplicative.ofAdd hj⟩, finrank_bot]
    exact Nat.zero_le _

end Knot.PretzelCover

end
