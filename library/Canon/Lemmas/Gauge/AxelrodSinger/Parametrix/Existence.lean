/-
Parametrices of first order systems with Clifford symbol in dimension three.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.Borel
import Canon.Lemmas.Gauge.AxelrodSinger.Parametrix.SecondTerm

/-!
# Parametrices with Clifford symbol

Let `∑ aᵢ ∂ᵢ + b` be a smooth first order system in a finite dimensional normed algebra, acting
from the left, on an open subset of `ℝ³`, with Clifford symbol for a metric `g`.  A symbol `E₀` of
degree `-2` killed by the frozen system is the first term of a kernel `K y z`, smooth for `z ≠ 0`
and in polar coordinates up to depth zero, which the system kills up to a smooth remainder.  Its
next term is the closed form in a connection of the symbol.

## Main results

* `Gauge.AxelrodSinger.Parametrix.exists_parametrix`.
-/

open Set Gauge.Symbol
open scoped ContDiff Nat

noncomputable section

namespace Gauge.AxelrodSinger.Parametrix

variable {W : Type*} [NormedRing W] [NormedAlgebra ℝ W] [CompleteSpace W]
  {U : Set (EuclideanSpace ℝ (Fin 3))} {g G : EuclideanSpace ℝ (Fin 3) → Fin 3 → Fin 3 → ℝ}
  {a : Fin 3 → EuclideanSpace ℝ (Fin 3) → W} {b : EuclideanSpace ℝ (Fin 3) → W}
  {E₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → W}

/-- **A parametrix with its two leading terms.** -/
theorem exists_parametrix (hg : IsFrozenMetric U g G) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hb : ContDiffOn ℝ ∞ b U)
    (hcl : ∀ y ∈ U, ∀ i j, a i y * a j y + a j y * a i y = (-2 * G y i j) • 1)
    (hE₀ : IsSymbol U g (-2) E₀)
    (h0 : ∀ y ∈ U, ∀ z, z ≠ 0 →
      dirac (fun i y => ContinuousLinearMap.mul ℝ W (a i y)) E₀ y z = 0) :
    ∃ (K R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → W)
      (P : EuclideanSpace ℝ (Fin 3) × ℝ × EuclideanSpace ℝ (Fin 3) → W),
      ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => K p.1 p.2)
        (U ×ˢ {0}ᶜ) ∧
      ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) => R p.1 p.2)
        {p | p.1 ∈ U ∧ p.1 + p.2 ∈ U} ∧
      ContDiffOn ℝ ∞ P {q | q.1 ∈ U ∧ q.2.2 ≠ 0} ∧
      (∀ y ∈ U, ∀ z, z ≠ 0 → y + z ∈ U →
        (∑ i, a i (y + z) * fderiv ℝ (K y) z (EuclideanSpace.single i 1)) + b (y + z) * K y z =
          R y z) ∧
      (∀ y ∈ U, ∀ t : ℝ, 0 < t → ∀ u, u ≠ 0 → t ^ 2 • K y (t • u) = P (y, t, u)) ∧
      (∀ y ∈ U, ∀ u, u ≠ 0 → P (y, 0, u) = E₀ y u) ∧
      ∀ y ∈ U, ∀ (Ω : EuclideanSpace ℝ (Fin 3) →L[ℝ] W)
        (Γ : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
          EuclideanSpace ℝ (Fin 3)),
        (∀ i u, fderiv ℝ (a i) y u = Ω u * a i y - a i y * Ω u -
          ∑ m, Γ u (EuclideanSpace.single m 1) i • a m y) →
        b y = -∑ i, a i y * Ω (EuclideanSpace.single i 1) →
        (∀ v w, Γ v w = Γ w v) → ∀ u, u ≠ 0 →
          deriv (fun t => P (y, t, u)) 0 =
            Ω u * E₀ y u + (1 / 2 : ℝ) • fderiv ℝ (E₀ y) u (Γ u u) := by
  have hA : ∀ i, ContDiffOn ℝ ∞ (fun y => ContinuousLinearMap.mul ℝ W (a i y)) U := fun i =>
    (ContinuousLinearMap.mul ℝ W).contDiff.comp_contDiffOn (ha i)
  have hB : ContDiffOn ℝ ∞ (fun y => ContinuousLinearMap.mul ℝ W (b y)) U :=
    (ContinuousLinearMap.mul ℝ W).contDiff.comp_contDiffOn hb
  obtain ⟨E, hE0, hE, hrec⟩ := exists_expansion hg hA hB
    (fun y hy i j w => by
      simp only [ContinuousLinearMap.mul_apply', ← mul_assoc, ← add_mul, hcl y hy i j,
        smul_mul_assoc, one_mul])
    (E₀ := E₀) (by norm_num; exact hE₀)
  subst hE0
  obtain ⟨Φ, hΦ, hT⟩ := exists_smooth_iteratedDeriv_eq (hg.isOpen.prod isOpen_compl_singleton)
    (fun k (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) => E k p.1 p.2)
    fun k => (hE k).contDiffOn hg
  obtain ⟨K, R, P, hK, hR, hP, hPK, hPT, heq⟩ := exists_kernel_of_taylor hg.isOpen ha hb h0 hrec
    (fun k y hy t ht z hz => by
      rw [(hE k).map_smul hg hy ht hz]
      congr 2
      push_cast
      ring)
    hΦ hT
  refine ⟨K, R, P, hK, hR, hP, heq, hPK, fun y hy u hu => by simpa using hPT y hy u hu 0,
    fun y hy Ω Γ hΩa hΩb hΓ u hu => ?_⟩
  have h1 := hPT y hy u hu 1
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, one_smul] at h1
  rw [h1]
  refine secondTerm_eq hg ha hb hcl (by simpa using hE 0) (by simpa using hE 1) h0 hy
    (fun z hz => ?_) hΩa hΩb hΓ hu
  simpa using hrec 0 y hy z hz

end Gauge.AxelrodSinger.Parametrix

end
