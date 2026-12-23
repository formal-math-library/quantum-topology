import Canon.Aarhus.Proofs.TruncatedValue
import Canon.Lemmas.Links2.Proofs.Jacobi.ColourPairing
import Canon.Published2.NegativeIntegral

/-!
# The integral in negative dimension

The proofs keep the graphs with exactly `2 n` legs of each colour, join their legs in pairs in all
ways that keep the colours, and apply a linear map `φ` to the sum; a circle without vertices counts
as a scalar `δ`. The legs are balanced in the official sense, the sum over the pairings is `φ` of
the official sum, and for `δ = -2 n` the value of the proofs is `φ` of the official value of the
formal integral in dimension `-2 n`.

## Main statements

* `Published2.Links.NegativeIntegral.isBalanced_iff`: finitely many coloured legs are balanced in
  both senses or in none.
* `Published2.Links.NegativeIntegral.colourSum_legged`: the sums over the pairings.
* `Published2.Links.NegativeIntegral.balancedSum_legged`: the values of the integral.
-/

noncomputable section

open Jacobi FiniteTypeFoundations Canon.FiniteType Canon.FiniteType.LeggedGraph
open Published2.NegativeIntegral (gluePairs value)

namespace Published2.Links.NegativeIntegral

variable {L ι : Type}

/-- Finitely many coloured legs are balanced in the sense of the proofs exactly when they are
balanced in the official sense. -/
theorem isBalanced_iff [Finite L] (n : ℕ) (c : L → ι) :
    IsBalanced n c ↔ Published2.NegativeIntegral.IsBalanced n c := by
  refine forall_congr' fun b => ?_
  rw [← (Set.toFinite (c ⁻¹' {b})).cast_ncard_eq]
  exact_mod_cast Iff.rfl

variable {R : Type} [CommRing R] [Fintype L] [DecidableEq L] {M : Type*} [AddCommGroup M]
  [Module R M] (φ : LeggedSpace R Empty →ₗ[R] M)

/-- The pairings of the legs of each colour in the two senses. -/
def pairingEquiv (c : L → ι) : ColourPairing c ≃ Published2.NegativeIntegral.LegPairing c where
  toFun σ := ⟨σ.1.1, fun l => ⟨σ.1.2.1 l, σ.1.2.2 l, σ.2 l⟩⟩
  invFun σ := ⟨⟨σ.1, fun l => (σ.2 l).1, fun l => (σ.2 l).2.1⟩, fun l => (σ.2 l).2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

attribute [local instance] LeggedGraph.ColourPairing.fintype in
/-- **The sum over the pairings of the legs of each colour** of the proofs is `φ` of the official
one, for every graph with coloured legs and every value `δ` of a circle. -/
theorem colourSum_legged (δ : R) (c : L → ι) (u : Space R L) :
    colourSum φ δ c (Space.legged R L u) = φ (Space.legged R Empty (gluePairs δ c u)) := by
  rw [colourSum_apply, gluePairs, LinearMap.sum_apply, map_sum, map_sum]
  refine @Fintype.sum_equiv _ _ _ _ (_) _ (pairingEquiv c) _ _ fun σ => congrArg φ ?_
  have : IsEmpty {l // σ.1.1 l = l} := ⟨fun l => σ.1.2.2 l.1 l.2⟩
  exact ColourPairing.joinLegsCls_legged δ σ.1 u

/-- **The integral in dimension `-2 n`** of the proofs, in which a circle counts `-2 n`, is `φ` of
the official one, for every graph with coloured legs. -/
theorem balancedSum_legged (n : ℕ) (c : L → ι) (u : Space R L) :
    balancedSum φ (-(2 * n : R)) n c (Space.legged R L u) =
      φ (Space.legged R Empty (value R ι n (DiagramSpace.ofSpace R c u))) := by
  refine LinearMap.congr_fun
    (f := balancedSum φ (-(2 * n : R)) n c ∘ₗ (Space.legged R L).toLinearMap)
    (g := φ ∘ₗ (Space.legged R Empty).toLinearMap ∘ₗ value R ι n ∘ₗ DiagramSpace.ofSpace R c)
    (Space.hom_ext fun m G => ?_) u
  simp only [LinearMap.comp_apply, DiagramSpace.ofSpace_of, LinearEquiv.coe_coe]
  rw [value, DiagramSpace.lift_of, Diagram.cls_fin]
  by_cases h : IsBalanced n c
  · rw [balancedSum_of_isBalanced _ _ h, if_pos ((isBalanced_iff n c).1 h), colourSum_legged,
      neg_mul]
  · rw [balancedSum_of_not_isBalanced _ _ h, if_neg (mt (isBalanced_iff n c).2 h),
      LinearMap.zero_apply, map_zero, map_zero]

end Published2.Links.NegativeIntegral

end
