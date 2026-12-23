/-
Invariant polynomials as functions on the Lie algebra.
-/
import Canon.AlgebraicTopology.CharacteristicClass.ChernWeil.Universal.Widening.CheckInvariantFormsPolarisation
import Canon.Lemmas.FurtherTheory.ChernSimons.CharacteristicCocycle

/-!
# Invariant polynomials as functions on the Lie algebra

The elements of `W(𝔤)` are given by symmetric multilinear forms.  They are the polynomial functions
on the Lie algebra that the adjoint action leaves unchanged, with the linear functions in degree
two.

## Main results

* `FurtherTheory.WeylPolynomial.exists_equiv`: the invariant polynomial functions.
-/

namespace FurtherTheory.WeylPolynomial

open MvPolynomial
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- **The elements of `W(𝔤)` are the invariant polynomial functions**: those of degree `n + 1` are
the functions on the Lie algebra that are invariant under the adjoint action and are, in the
coordinates of a basis, a polynomial of degree `n + 1` in variables of degree two. -/
theorem exists_equiv {ι : Type} [Fintype ι] (b : Module.Basis ι ℝ (GroupLieAlgebra I G)) (n : ℕ) :
    ∃ e : WeylPolynomial I G n ≃ {φ : GroupLieAlgebra I G → ℝ //
        (∃ p : MvPolynomial ι ℝ, p.IsWeightedHomogeneous (fun _ => 2) (n + 1) ∧
          ∀ x, φ x = p.eval (b.equivFun x)) ∧
        ∀ g x, φ (LieGroup.adjoint I G g x) = φ x},
      ∀ (k : ℕ) (h : 2 * k + 1 = n) (w : LieGroup.invariantForms I G (k + 1)) (x),
        (e (h ▸ .even w)).1 x = w.1 fun _ => x := by
  have hw (d : ι →₀ ℕ) : Finsupp.weight (fun _ : ι => 2) d = 2 * Finsupp.weight 1 d := by
    simp [Finsupp.weight_eq_sum, Finset.mul_sum, mul_comm]
  obtain ⟨k, rfl | rfl⟩ := n.even_or_odd'
  · have h0 (p : MvPolynomial ι ℝ) (hp : p.IsWeightedHomogeneous (fun _ => 2) (2 * k + 1)) :
        p = 0 := MvPolynomial.ext _ _ fun d => by
      by_contra hd
      have := hp hd
      have := hw d
      omega
    have h : ∀ n (p : WeylPolynomial I G n) (h : n = 2 * k), h ▸ p = WeylPolynomial.odd k := by
      rintro _ (_ | k') h
      · omega
      · obtain rfl : k' = k := by omega
        rfl
    refine ⟨⟨fun _ => ⟨fun _ => 0, ⟨0, isWeightedHomogeneous_zero _ _ _, by simp⟩, by simp⟩,
      fun _ => .odd k, fun p => (h _ p rfl).symm, fun ⟨φ, ⟨p, hp, hφ⟩, _⟩ =>
        Subtype.ext (funext fun x => by simp [hφ, h0 p hp])⟩, fun k' h' => by omega⟩
  · have h1 (p : MvPolynomial ι ℝ) : p.IsWeightedHomogeneous (fun _ => 2) (2 * k + 1 + 1) ↔
        p.IsHomogeneous (k + 1) :=
      forall_congr' fun d => imp_congr_right fun _ => by rw [hw]; omega
    let e := Equiv.ofBijective _ (bijective_even (I := I) (G := G) k)
    refine ⟨(e.symm.trans (Equiv.ofInjective _ (LieGroup.invariantForms.diag_injective _))).trans
      (Equiv.setCongr ((LieGroup.invariantForms.range_diag b _).trans ?_)), fun k' h w x => ?_⟩
    · simp only [h1]
      rfl
    · obtain rfl : k' = k := by omega
      show LieGroup.invariantForms.diag I G (k' + 1) (e.symm (e w)) x = _
      rw [e.symm_apply_apply]
      rfl

end FurtherTheory.WeylPolynomial
