import Canon.Lemmas.FieldTheory.BVBFV.Interacting.MasterEquation
import Canon.Lemmas.FurtherNotions.BVBFVTests.CotangentAlgebra

/-!
# Split Chern–Simons theory of a Lie algebra and its dual

Split Chern–Simons theory for the sum of a Lie algebra `𝔤` and its dual is BF theory for `𝔤`.
-/

noncomputable section

namespace FurtherNotions.BVBFVTests

namespace Cotangent

open BVBFV Interaction

variable {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]
  {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ 𝔤)
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M]

/-- **Split Chern–Simons theory of a Lie algebra and its dual satisfies the master equation.** -/
theorem satisfiesCME_basis :
    (splitChernSimons M (pairing 𝔤) (basis b)).SatisfiesCME :=
  satisfiesCME_splitChernSimons (pairing 𝔤) (basis b) pairing_comm pairing_lie (pairing_inl_inl b)
    (pairing_inr_inr b) (pairing_inl_inr b)

/-- The value of an interaction with constant coefficients at anticommuting fields. -/
def polynomial (V : Interaction 2 M ι) (h : ∀ t, V.coeffDegree t = 0) {A : Type*} [Ring A]
    [Algebra ℝ A] (θ : ι ⊕ ι → A) (x : M) : A :=
  ∑ t, V.coeff t x (fun p => (Fin.cast (h t) p).elim0) •
    (List.ofFn fun p => θ (V.field t p)).prod

/-- **Split Chern–Simons theory of a Lie algebra and its dual is BF theory of the Lie algebra.** -/
theorem polynomial_splitChernSimons {A : Type*} [Ring A] [Algebra ℝ A] (θ : ι ⊕ ι → A)
    (hθ : ∀ p q, θ p * θ q = -(θ q * θ p)) (x : M) :
    polynomial (splitChernSimons M (pairing 𝔤) (basis b)) (fun _ => rfl) θ x =
      polynomial (bf 2 M b) (fun _ => rfl) θ x := by
  have hl : polynomial (splitChernSimons M (pairing 𝔤) (basis b)) (fun _ => rfl) θ x =
      ∑ p, ∑ q, ∑ r, (6⁻¹ * pairing 𝔤 (basis b p) ⁅basis b q, basis b r⁆) •
        (θ p * (θ q * θ r)) := by
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun p _ =>
      (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => congrArg (_ • ·) ?_))
    simp [splitChernSimons, List.ofFn_succ]
  have hr : polynomial (bf 2 M b) (fun _ => rfl) θ x =
      ∑ a, ∑ j, ∑ k, (2⁻¹ * b.repr ⁅b j, b k⁆ a) • (θ (.inr a) * (θ (.inl j) * θ (.inl k))) := by
    refine (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun p _ =>
      (Fintype.sum_prod_type _).trans (Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun r _ => congrArg (_ • ·) ?_))
    simp [bf, List.ofFn_succ]
  exact hl.trans ((sum_pairing_lie_basis b θ hθ).trans hr.symm)

end Cotangent

end FurtherNotions.BVBFVTests

end
