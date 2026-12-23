/-
A surgery on the trefoil with a negative definite plumbing tree but without a Laplace transform.
-/
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.LensSurgery
import Canon.Lemmas.FurtherTheorems.PlumbedSurgery.TorusSeries
import Canon.Lemmas.Plumbing.OneVertex
import Canon.Lemmas.Disproofs.GukovManolescu.LaplaceSurgery.LargeSlope

/-!
# A surgery on the trefoil without a Laplace transform

The surgery with coefficient `5` on the positive trefoil is a lens space.  It is the plumbing of the
point of weight `-5`, a negative definite tree, but the Laplace transform of the series of the
trefoil is not defined.  So the surgery formula of plumbed knots needs the tree of the surgery that
comes from the tree of the knot.

## Main results

* `FurtherTheorems.PlumbedSurgery.not_isLaplaceDefined_five`: the transform is not defined.
* `FurtherTheorems.PlumbedSurgery.exists_surgery_not_isLaplaceDefined`: the surgery.
-/

open GukovManolescu Plumbing Metric Knot Manifold3
open scoped Manifold ContDiff

namespace FurtherTheorems.PlumbedSurgery

/-- The Laplace transform of the series of the positive trefoil is not defined for the slope `5`. -/
theorem not_isLaplaceDefined_five (h : IsTorusKnotLegs 2 3 ![-2] ![-3]) (b : ℤ) :
    ¬ IsLaplaceDefined 5 1 b (surgerySeries 1 (knotSeries (twoLegGraph h) (Fin.last 3))) := by
  have hdet : IsUnit (twoLegStar (l₁ := 0) (l₂ := 0) ![-2] ![-3]).linkingMatrix.det := by
    rw [linkingMatrix_trefoil]
    decide
  obtain ⟨τ, d, hτ, hm⟩ := exists_knotSeries_eq le_rfl (by norm_num) h hdet
  set F := knotSeries (twoLegGraph h) (Fin.last 3)
  have hF {n e : ℤ} (hn : 0 < n) (he : e = 1 ∨ e = -1) : F (12 * n - e) =
      HahnSeries.single (d + ((12 * n - e : ℚ) ^ 2 + 23) / 24) (-τ / 2) := by
    have he2 : (e : ℚ) * e = 1 := by rcases he with rfl | rfl <;> norm_num
    rw [(hm (12 * n - e) (by rcases he with rfl | rfl <;> [exact ⟨6 * n - 1, by ring⟩;
      exact ⟨6 * n, by ring⟩]) (by omega)).1 e e he he (by push_cast; omega), he2]
    exact congrArg₂ (fun x y => HahnSeries.single x y) (by push_cast; ring) (by ring)
  -- a monomial of the product with the binomial at `x ^ {6 n}`
  have hS {n : ℤ} (hn : 0 < n) : (surgerySeries 1 F (6 * n : ℤ)).coeff
      (d + ((12 * n - 1 : ℚ) ^ 2 + 23) / 24) ≠ 0 := by
    have hn' : (0 : ℚ) < n := by exact_mod_cast hn
    have h₁ := hF hn (.inl rfl)
    have h₂ := hF hn (.inr rfl)
    push_cast at h₁ h₂
    rw [surgerySeries,
      show ((6 * n : ℤ) : ℚ) - 1 / (2 * (1 : ℕ)) = ((12 * n - 1 : ℤ) : ℚ) / 2 by push_cast; ring,
      show ((6 * n : ℤ) : ℚ) + 1 / (2 * (1 : ℕ)) = ((12 * n - -1 : ℤ) : ℚ) / 2 by push_cast; ring,
      Disproofs.GukovManolescu.coeffAtExponent_half,
      Disproofs.GukovManolescu.coeffAtExponent_half, h₁, h₂, HahnSeries.coeff_sub,
      HahnSeries.coeff_single_same, HahnSeries.coeff_single_of_ne (by intro h; nlinarith), sub_zero]
    rcases hτ with rfl | rfl <;> norm_num
  intro hL
  -- the slope lowers the exponents of infinitely many of them
  have hpos (j : ℕ) : 0 < 5 * (j + |b| + 1) + b := by
    have := neg_abs_le b
    have := abs_nonneg b
    omega
  refine absurd (hL (d + 1)) (Set.infinite_of_injective_forall_mem (f := fun j : ℕ =>
    (((6 * (5 * (j + |b| + 1) + b) : ℤ) : ℚ),
      d + ((12 * ((5 * (j + |b| + 1) + b : ℤ) : ℚ) - 1) ^ 2 + 23) / 24)) (fun i j hij => ?_)
    fun j => ⟨⟨6 * (j + |b| + 1) + b, ?_⟩, hS (hpos j), ?_⟩)
  · have := Int.cast_inj.1 (Prod.ext_iff.1 hij).1
    omega
  · push_cast
    ring
  · have hp : (0 : ℚ) < ((5 * (j + |b| + 1) + b : ℤ) : ℚ) := by exact_mod_cast hpos j
    rw [Int.cast_mul 6]
    push_cast only [Int.cast_ofNat, Nat.cast_one]
    nlinarith

/-- **A surgery without a transform.**  In the plumbing tree of the trefoil, whose legs are a vertex
of weight `-2` and one of weight `-3`, the distinguished vertex gives a knot of the 3-sphere with
its Seifert framing.  The surgery on it with coefficient `5` has a negative definite plumbing tree,
the point of weight `-5`, but the Laplace transform of the series of the knot is not defined. -/
theorem exists_surgery_not_isLaplaceDefined :
    ∃ (h : IsTorusKnotLegs 2 3 ![-2] ![-3])
      (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (U : Tube K) (N : Type)
      (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N),
      FurtherTheory.IsPlumbedKnotComplement (twoLegGraph h) (Fin.last 3)
        (Manifold.sphereOrientation 3) U ∧ U.IsZeroFramed ∧
      IsOrientedDehnSurgery (Manifold.sphereOrientation 3) U (fun _ => 5) (fun _ => 1) oN ∧
      (∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (V : Tube L)
        (φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N),
        (singleVertex (-5)).IsPlumbingPresentation V oN φ) ∧
      (singleVertex (-5)).IsNegativeDefinite ∧ ∀ b : ℤ,
        ¬ IsLaplaceDefined 5 1 b (surgerySeries 1 (knotSeries (twoLegGraph h) (Fin.last 3))) := by
  have h : IsTorusKnotLegs 2 3 ![-2] ![-3] := ⟨by simp, by simp, 1, 1, by norm_num,
    by norm_num [chainFraction, chainPair], by norm_num [chainFraction, chainPair]⟩
  obtain ⟨K, U, N, _, _, _, oN, hK, hU, hN, hV⟩ := exists_isPlumbedKnotComplement_five h
  exact ⟨h, K, U, N, _, _, _, oN, hK, hU, hN, hV, isNegativeDefinite_oneVertex (by norm_num),
    not_isLaplaceDefined_five h⟩

end FurtherTheorems.PlumbedSurgery
