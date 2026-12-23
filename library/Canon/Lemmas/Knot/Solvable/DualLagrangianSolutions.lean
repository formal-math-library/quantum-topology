/-
Solutions of the solvable filtration by dual Lagrangians.
-/
import Canon.Lemmas.Knot.Solvable.H1Bordism

/-!
# Solutions by dual Lagrangians

A Lagrangian with duals is the same as two dual Lagrangians whose images freely generate the second
homology: the duals can be changed into isotropic ones.  So an `(n)`-solution is a bordism with two
dual `(n)`-Lagrangians, and for an `(n.5)`-solution the first of them lives one covering higher.

## Main results

* `TopManifold.hasLagrangianWithDuals_iff_dualLagrangians`
* `TopManifold.isSolution_iff_dualLagrangians`
-/

open AlgebraicTopology Supplements SingularHomology MixedLemmas

noncomputable section

namespace TopManifold

variable {M W : Type} [TopologicalSpace M] [TopologicalSpace W] {i : C(M, W)}

/-- **Dual Lagrangians.**  For `b ≤ a`, an `H₁`-bordism `W` contains an `(a)`-Lagrangian with
`(b)`-duals exactly when its coverings `W⁽ᵃ⁾ → W⁽ᵇ⁾ → W` carry classes `ℓ₁, …, ℓ_k` and
`d₁, …, d_k` such that the form `λ_a` vanishes on the first, the form `λ_b` vanishes on the second
and pairs the two families to `δ_ij`, and the images of all these classes are a basis of
`H₂(W; ℤ)`. -/
theorem hasLagrangianWithDuals_iff_dualLagrangians {a b : ℕ} (hab : b ≤ a) (h : IsH1Bordism i) :
    HasLagrangianWithDuals a b h ↔
      ∃ (E' E : Type) (_ : TopologicalSpace E') (_ : TopologicalSpace E) (r : C(E', E))
        (q : C(E, W)) (e : E') (o' : Orientation (2 + 2) E') (o : Orientation (2 + 2) E)
        (oW : Orientation (2 + 2) W),
        IsDerivedCovering a (q.comp r) e o' oW ∧ IsDerivedCovering b q (r e) o oW ∧
        ∃ (k : ℕ) (l : Fin k → integralH2 E') (d : Fin k → integralH2 E)
          (B : Module.Basis (Fin k ⊕ Fin k) ℤ (integralH2 W)),
          (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r)
            (derivedSeries (FundamentalGroup.Concat W (q.comp r e)) a) (l i) (l j) 0) ∧
          (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q
            (derivedSeries (FundamentalGroup.Concat W (q (r e))) b) (d i) (d j) 0) ∧
          (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q
            (derivedSeries (FundamentalGroup.Concat W (q (r e))) b)
            (integralH2Map r (l i)) (d j) (if i = j then 1 else 0)) ∧
          (∀ i, B (.inl i) = integralH2Map (q.comp r) (l i)) ∧
          ∀ i, B (.inr i) = integralH2Map q (d i) := by
  constructor
  · intro hL
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨k, B, -⟩, -⟩ := id hL
    have := Module.Free.of_basis B
    have : Module.IsTorsionFree ℤ (integralH2 W) := inferInstance
    obtain ⟨E', E, _, _, r, q, e, o', o, oW, ha, hb, k, l, d, B, hll, hdd, hld, hl, hd, -⟩ :=
      (hasDualClasses_of_hasLagrangianWithDuals hL).exists_dualLagrangians hab h
    exact ⟨E', E, _, _, r, q, e, o', o, oW, ha, hb, k, l, d, B, hll, hdd, hld, hl, hd⟩
  · rintro ⟨E', E, _, _, r, q, e, o', o, oW, ha, hb, k, l, d, B, hll, -, hld, -⟩
    have := Module.Free.of_basis B
    refine HasDualClasses.hasLagrangianWithDuals
      ⟨E', E, _, _, r, q, e, o', o, k, l, d, hll, hld, ?_⟩ hab h
    rw [rank_eq_card_basis B]
    simp [two_mul]

/-- **Solutions by dual Lagrangians.**  The space `W` is an `(m/2)`-solution for `M` exactly when it
is an `H₁`-bordism with boundary `M` and its coverings `W⁽ᵃ⁾ → W⁽ᵇ⁾ → W`, for `a` and `b` the halves
of `m` rounded up and down, carry classes `ℓ₁, …, ℓ_k` and `d₁, …, d_k` such that the form `λ_a`
vanishes on the first, the form `λ_b` vanishes on the second and pairs the two families to `δ_ij`,
and the images of all these classes are a basis of `H₂(W; ℤ)`. -/
theorem isSolution_iff_dualLagrangians (m : ℕ) (i : C(M, W)) :
    IsSolution m i ↔ IsH1Bordism i ∧
      ∃ (E' E : Type) (_ : TopologicalSpace E') (_ : TopologicalSpace E) (r : C(E', E))
        (q : C(E, W)) (e : E') (o' : Orientation (2 + 2) E') (o : Orientation (2 + 2) E)
        (oW : Orientation (2 + 2) W),
        IsDerivedCovering ((m + 1) / 2) (q.comp r) e o' oW ∧
        IsDerivedCovering (m / 2) q (r e) o oW ∧
        ∃ (k : ℕ) (l : Fin k → integralH2 E') (d : Fin k → integralH2 E)
          (B : Module.Basis (Fin k ⊕ Fin k) ℤ (integralH2 W)),
          (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o' (q.comp r)
            (derivedSeries (FundamentalGroup.Concat W (q.comp r e)) ((m + 1) / 2))
            (l i) (l j) 0) ∧
          (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q
            (derivedSeries (FundamentalGroup.Concat W (q (r e))) (m / 2)) (d i) (d j) 0) ∧
          (∀ i j, FurtherNotions.Wall.IsIntersectionNumber o q
            (derivedSeries (FundamentalGroup.Concat W (q (r e))) (m / 2))
            (integralH2Map r (l i)) (d j) (if i = j then 1 else 0)) ∧
          (∀ i, B (.inl i) = integralH2Map (q.comp r) (l i)) ∧
          ∀ i, B (.inr i) = integralH2Map q (d i) := by
  have hab : m / 2 ≤ (m + 1) / 2 := by omega
  exact ⟨fun ⟨h, hL⟩ => ⟨h, (hasLagrangianWithDuals_iff_dualLagrangians hab h).1 hL⟩,
    fun ⟨h, hL⟩ => ⟨h, (hasLagrangianWithDuals_iff_dualLagrangians hab h).2 hL⟩⟩

end TopManifold
