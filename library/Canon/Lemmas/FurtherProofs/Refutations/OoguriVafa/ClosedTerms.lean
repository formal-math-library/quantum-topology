/-
What closed curves contribute to a skein-valued count.
-/
import Canon.Lemmas.FurtherProofs.OoguriVafa.ClosedSign
import Canon.Lemmas.FurtherProofs.SkeinCount.EmptyOrder
import Canon.Lemmas.FurtherProofs.SkeinCount.SmallPerturbations
import Canon.Lemmas.FurtherProofs.SkeinCount.UniqueTerm

/-!
# Contributions of closed curves

A closed curve bounds the empty link.  So it contributes its weight, times powers of `z` and of the
framing variable `a`, and the weight is left at `a = 1`.

## Main definition

* `FurtherProofs.OoguriVafa.planeNumber n`: the coefficient of `z ^ n` in the value in the plane,
  at `a = 1`.

## Main results

* `FurtherProofs.OoguriVafa.planeNumber_eq_zero`: it vanishes for elements of higher order.
* `FurtherProofs.OoguriVafa.planeNumber_eq_weight`: for a closed curve it is the weight.

This file contains a definition for lemmas only.
-/

open AlgebraicTopology LaurentPolynomial Set SkeinCount
open Homfly (ClosedLink planeValue)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- A framed link that bounds a closed curve is empty. -/
theorem eq_empty_of_isBoundaryLink {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S]
    (hS : (𝓡∂ 2).boundary S = ∅) {Y : Type} {u : S → Y}
    {F : Set ℂ} {i : thickening F → Y} {v : ∀ m : thickening F, TangentSpace (𝓡 3) m}
    {D : ClosedLink F} (hD : IsBoundaryLink i v u D) : D = ClosedLink.empty F := by
  obtain ⟨γ, -, hγ, -⟩ := hD
  obtain ⟨⟨m, n, f, g⟩, h⟩ := D
  obtain rfl : n = 0 := by
    by_contra hn
    exact notMem_empty _ (hS ▸ (hγ ⟨0, Nat.pos_of_ne_zero hn⟩ 0).1)
  obtain rfl : m = 0 := by
    have h0 := h.2.2.2.2.2.2.2.1
    rw [image_empty, range_eq_empty_iff] at h0
    by_contra hm
    exact h0.elim ⟨0, Nat.pos_of_ne_zero hm⟩
  exact Subtype.ext (Sigma.ext rfl (heq_of_eq (Sigma.ext rfl (heq_of_eq (Prod.ext
    (funext fun j => j.elim0) (funext fun j => j.elim0))))))

/-- The coefficient of `z ^ n` in the value in the plane, at `a = 1`. -/
def planeNumber {F : Set ℂ} (n : ℤ) : CountSkein F →+ ℚ :=
  ((eval₂ (RingHom.id ℚ) (1 : ℚˣ)).toAddMonoidHom.comp (HahnSeries.coeff.addMonoidHom n)).comp
    (planeValue 1 framingVar⁻¹ isUnit_rootVar_sub_inv).toAddMonoidHom

theorem planeNumber_smul_empty {F : Set ℂ} (n : ℤ) (r : Scalars) :
    planeNumber n (r • linkClass (ClosedLink.empty F)) =
      eval₂ (RingHom.id ℚ) (1 : ℚˣ) (r.coeff n) := by
  have h : planeValue 1 framingVar⁻¹ isUnit_rootVar_sub_inv (r • linkClass (ClosedLink.empty F)) =
      r := by
    rw [map_smul, Homfly.planeValue_empty, smul_eq_mul, mul_one]
  exact congrArg (fun x : Scalars => eval₂ (RingHom.id ℚ) (1 : ℚˣ) (x.coeff n)) h

/-- The number vanishes for elements of higher order. -/
theorem planeNumber_eq_zero {F : Set ℂ} {n : ℤ} {y : CountSkein F}
    (hy : y ∈ orderSubgroup F (n + 1)) : planeNumber n y = 0 := by
  have h := planeValue_mem_weightGroup hy 1
  rw [Nat.cast_one, add_sub_cancel_right, pow_one] at h
  obtain ⟨p, hp⟩ := h
  refine (congrArg (eval₂ (RingHom.id ℚ) (1 : ℚˣ)) hp).trans ?_
  simp [circleNumerator]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {F : Set ℂ} [ConnectedSpace (thickening F)] {i : thickening F → X}
  {p₀ : Manifold.OrientedFrameBundle (thickeningOrientation F)} {𝔰 : Manifold.SpinStructureB _ p₀}
  {B : Brane J i 𝔰} {σ : SymplecticForm 𝓘(ℝ, E) X} {hJ : IsAlmostComplexStructure J}

/-- **The contribution of a closed curve** at `a = 1` is its weight. -/
theorem planeNumber_eq_weight {Λ : Perturbation σ J (range i)} {u : BareMap (range i)}
    (hu : (𝓡∂ 2).boundary u.carrier = ∅) {y : CountSkein F} (h : HasTerm B Λ u hJ y) {w : ℚ}
    (hw : HasWeight 𝔰 Λ u w) : planeNumber (-eulerCharacteristic u.carrier) y = w := by
  obtain ⟨-, -, -, w', D, hw', hD, rfl⟩ := h
  obtain rfl := hw.unique hw'
  simp [eq_empty_of_isBoundaryLink hu hD, planeNumber_smul_empty]

/-- **The count of closed curves** of the Euler characteristic `n` is not zero if the sum of their
weights is not zero, with the complex orientation as well as with the signs of `IsTotalCount`. -/
theorem ne_zero_of_isCount_or_isTotalCount
    {A : relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2} {n : ℤ} {x : ℚ} (hx : x ≠ 0)
    (h : ∀ᶠ Λ in smallPerturbations σ J (range i), ∀ (m : ℕ) (u : Fin m → BareMap (range i))
      (t : Fin m → CountSkein F), IsListOf (solutions Λ (ofClass A) n) u →
        (∀ k, HasTerm B Λ (u k) hJ (t k)) → (∀ k, (𝓡∂ 2).boundary (u k).carrier = ∅ ∧
          eulerCharacteristic (u k).carrier = n) ∧ planeNumber (-n) (∑ k, t k) = x)
    {y : CountSkein F} (hy : IsCount B σ hJ (ofClass A) (CompletedSkein.of y) ∨
      IsTotalCount B σ hJ A y) : y ≠ 0 := by
  rintro rfl
  have key {z : CountSkein F} (hz : z ∈ orderSubgroup F (1 - n)) : planeNumber (-n) z = 0 :=
    planeNumber_eq_zero (by rwa [neg_add_eq_sub])
  rcases hy with h1 | h1
  · obtain ⟨-, A', -, h1⟩ := isCount_coe_iff.1 h1
    obtain ⟨Λ, hΛ, h2, h3⟩ := ((h1 n).1.and_eventually ((h1 n).2.and h)).exists
    obtain ⟨m, u, t, hu, ht, h4⟩ := h2 hΛ
    have h5 := key (QuotientAddGroup.eq_iff_sub_mem.1 h4)
    rw [zero_sub, map_neg, (h3 m u t hu ht).2] at h5
    exact hx (neg_eq_zero.1 h5)
  · obtain ⟨Λ, hΛ, h2, h3⟩ := ((h1.2 n).1.and_eventually ((h1.2 n).2.and h)).exists
    obtain ⟨m, u, t, hu, ht, h4⟩ := h2 hΛ
    obtain ⟨h5, h6⟩ := h3 m u t hu ht
    have h7 := key h4
    rw [Finset.sum_congr rfl fun k _ => by
      rw [closedSign_of_boundary_eq_empty (h5 k).1, (h5 k).2], ← Finset.smul_sum, zero_sub, map_neg,
      neg_eq_zero] at h7
    rcases Int.units_eq_one_or ((-1) ^ (n / 2)) with h8 | h8
    · rw [h8, one_smul, h6] at h7
      exact hx h7
    · rw [h8, Units.neg_smul, one_smul, map_neg, h6] at h7
      exact hx (neg_eq_zero.1 h7)

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
