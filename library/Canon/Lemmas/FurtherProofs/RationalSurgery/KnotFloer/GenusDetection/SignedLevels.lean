/-
The signed sum of the levels of a hat complex of a knot over the generators of a diagram vanishes.
-/
import Canon.Lemmas.FloerAnalysis.BP.Copies
import Canon.Lemmas.FloerAnalysis.Grid.MinusEntries
import Canon.Lemmas.HeegaardFloer.MaslovParity
import Canon.Lemmas.KnotFloer.PlusCone.AlexanderMoments
import Canon.Lemmas.FurtherProofs.RationalSurgery.GridConcordance.EulerCharacteristic.Model

/-!
# Signed levels on a diagram of a knot

The Euler characteristic of a hat complex of a knot is symmetric with value one at one, so the
signed count of its generators is one and the signed sum of their levels is zero.  The sign of a
Maslov grading is, up to one sign, the sign of the common point of the two tori.  So the level of
a generator is the signed mean of its differences with the levels of all generators.

## Main results

* `FloerAnalysis.Grid.sum_negOnePow_mul_level`: the two moments of a hat complex of a knot.
* `FloerAnalysis.Grid.exists_negOnePow_maslov_eq_cornerSign`: the signs of the gradings.
* `FloerAnalysis.Grid.sum_cornerSign_mul_level_eq`: the level as a mean.
-/

open Set HeegaardFloer GridConcordance
open HeegaardFloer.ClassMaslov (cornerSign)
open scoped Manifold

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Grid

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {C : GridConcordance.FilteredComplex} [Fintype C.Generator]

/-- The signed count of the generators of a hat complex of a knot is one and the signed sum of
their levels is zero. -/
theorem sum_negOnePow_mul_level (h : IsHatKnotComplex K C) :
    (∑ g, ((C.maslov g).negOnePow : ℤ)) = 1 ∧
      (∑ g, ((C.maslov g).negOnePow : ℤ) * C.level g) = 0 := by
  obtain ⟨-, hinv, hone⟩ := h.isNormalizedAlexanderPolynomial
  obtain ⟨h0, h1, -⟩ := KnotFloer.PlusCone.moments_eulerSum (M := C.maslov) (A := C.level) hinv hone
  exact ⟨h0, h1⟩

variable {D : PointedDiagram}

omit [Fintype C.Generator] in
/-- Every generator is a tuple on the lower circles that is a permuted tuple on the upper ones. -/
theorem exists_parameters (x : D.Generator) :
    ∃ (σ τ : Fin D.d → Circle) (ρ : Equiv.Perm (Fin D.d)),
      SymmetricProductSpace.mk (fun j => D.lower j (σ j)) =
          (x : SymmetricProductSpace D.Surface D.d) ∧
        (fun j => D.upper j (τ j)) = (fun j => D.lower j (σ j)) ∘ ρ := by
  obtain ⟨⟨p, hp, hpx⟩, q, hq, hqx⟩ := x.2
  choose σ hσ using hp
  choose τ hτ using hq
  obtain rfl : (fun j => D.lower j (σ j)) = p := funext hσ
  obtain rfl : (fun j => D.upper j (τ j)) = q := funext hτ
  obtain ⟨ρ, hρ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 (hpx.trans hqx.symm)
  exact ⟨σ, τ, ρ, hpx, hρ⟩

omit [Fintype C.Generator] in
/-- **The sign of the Maslov grading** is the sign of the common point of the tori, up to one
sign. -/
theorem exists_negOnePow_maslov_eq_cornerSign {z : Finset D.Surface} (hj : BP.ClassesJoin D z)
    (e : C.Generator ≃ D.Generator)
    (hM : ∀ x y m, D.HasDegreeDifference (e x) (e y) m → C.maslov x - C.maslov y = m) :
    ∃ ε : ℤˣ, ∀ (x : D.Generator) (σ τ : Fin D.d → Circle) (ρ : Equiv.Perm (Fin D.d)),
      SymmetricProductSpace.mk (fun j => D.lower j (σ j)) =
          (x : SymmetricProductSpace D.Surface D.d) →
      (fun j => D.upper j (τ j)) = (fun j => D.lower j (σ j)) ∘ ρ →
        (C.maslov (e.symm x)).negOnePow = ε * cornerSign D.lower D.upper σ τ ρ := by
  rcases isEmpty_or_nonempty D.Generator with h | ⟨⟨x₁⟩⟩
  · exact ⟨1, fun x => isEmptyElim x⟩
  obtain ⟨σ₁, τ₁, ρ₁, hx₁, hρ₁⟩ := exists_parameters x₁
  refine ⟨(C.maslov (e.symm x₁)).negOnePow * cornerSign D.lower D.upper σ₁ τ₁ ρ₁,
    fun x σ τ ρ hx hρ => ?_⟩
  obtain ⟨φ, c, n, μ, hc, -, hμ⟩ := hj x x₁
  have hM' : ∀ x y m, D.HasDegreeDifference x y m →
      C.maslov (e.symm x) - C.maslov (e.symm y) = m := fun x y m h => hM _ _ m (by simpa using h)
  have hdeg := hM' x x₁ (maslovDifference μ fun _ : Fin D.k => c) ⟨φ, μ, fun _ => c, hμ, hc, rfl⟩
  have hμp := MaslovParity.negOnePow_eq_of_isMaslovIndex D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses hμ hx hρ hx₁ hρ₁
  have heven : (C.maslov (e.symm x) - C.maslov (e.symm x₁)).negOnePow = μ.negOnePow := by
    rw [hdeg, maslovDifference, Int.negOnePow_sub, Int.negOnePow_two_mul, mul_one]
  rw [Int.negOnePow_sub, hμp] at heven
  have h2 := congrArg (· * (C.maslov (e.symm x₁)).negOnePow) heven
  simp only [mul_assoc, Int.units_mul_self, mul_one] at h2
  rw [h2]
  ac_rfl

/-- **The level as a mean**: for a choice of parameters of all generators the signed count is a
unit, and if `L x₀ - L x = n x` for the levels `L` then `L x₀` times the signed count is the
signed sum of `n`. -/
theorem sum_cornerSign_mul_level_eq (h : IsHatKnotComplex K C) {z : Finset D.Surface}
    (hj : BP.ClassesJoin D z) (e : C.Generator ≃ D.Generator)
    (hM : ∀ x y m, D.HasDegreeDifference (e x) (e y) m → C.maslov x - C.maslov y = m)
    [Fintype D.Generator] {σ τ : D.Generator → Fin D.d → Circle}
    {ρ : D.Generator → Equiv.Perm (Fin D.d)}
    (hσ : ∀ x, SymmetricProductSpace.mk (fun j => D.lower j (σ x j)) =
      (x : SymmetricProductSpace D.Surface D.d))
    (hρ : ∀ x, (fun j => D.upper j (τ x j)) = (fun j => D.lower j (σ x j)) ∘ ρ x)
    (x₀ : D.Generator) (n : D.Generator → ℤ)
    (hn : ∀ x, C.level (e.symm x₀) - C.level (e.symm x) = n x) :
    IsUnit (∑ x, (cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ)) ∧
      (∑ x, (cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ)) * C.level (e.symm x₀) =
        ∑ x, (cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) * n x := by
  obtain ⟨ε, hε⟩ := exists_negOnePow_maslov_eq_cornerSign hj e hM
  obtain ⟨h0, h1⟩ := sum_negOnePow_mul_level h
  have hs : ∀ x, (cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ) =
      ε * ((C.maslov (e.symm x)).negOnePow : ℤ) := fun x => by
    rw [hε x _ _ _ (hσ x) (hρ x), Units.val_mul, ← mul_assoc, ← Units.val_mul,
      Int.units_mul_self, Units.val_one, one_mul]
  have hsum : ∀ F : C.Generator → ℤ, ∑ x, F (e.symm x) = ∑ g, F g := fun F => e.symm.sum_comp F
  have hcount : (∑ x, (cornerSign D.lower D.upper (σ x) (τ x) (ρ x) : ℤ)) = ε := by
    simp only [hs, ← Finset.mul_sum]
    rw [hsum fun g => ((C.maslov g).negOnePow : ℤ), h0, mul_one]
  refine ⟨hcount ▸ ε.isUnit, ?_⟩
  simp only [hs, ← hn, mul_sub, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [hsum fun g => ((C.maslov g).negOnePow : ℤ) * C.level g, h1, ← Finset.sum_mul,
    hsum fun g => ((C.maslov g).negOnePow : ℤ), h0]
  ring

end FurtherProofs.RationalSurgery.FloerAnalysis.Grid

end
