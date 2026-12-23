/-
The constant coefficient Dirac operator on homogeneous symbols and the recursion of a parametrix.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Symbol.Laplace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The Dirac operator on symbols

For operators `A i y` with `A i A j + A j A i = -2 G i j` the operator `D = ∑ A i y ∂ᵢ` squares to
minus the Laplacian of the inverse metric `G y`.  Hence it lowers the degree of symbols by one and
maps the symbols of degree `m + 1` onto those of degree `m` for `m > -n`.  In dimension three
`D (c r⁻¹)` solves `D E = 0` off the origin, and every further order of a parametrix exists.

## Main definitions

* `Gauge.Symbol.dirac A F`: the operator `∑ A i y ∂ᵢ` in the vector variable.

## Main results

* `Gauge.Symbol.IsSymbol.dirac`: it lowers the degree by one.
* `Gauge.Symbol.dirac_dirac`: its square is minus the Laplacian.
* `Gauge.Symbol.IsSymbol.exists_dirac_eq`: the right inverse.
* `Gauge.Symbol.dirac_dirac_inv_radius`: the leading term in dimension three.
* `Gauge.Symbol.exists_parametrix_seq`: the recursion.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Gauge.Symbol

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {W' : Type*} [NormedAddCommGroup W'] [NormedSpace ℝ W']
  {U : Set Y} {g G : Y → Fin n → Fin n → ℝ}

/-- The first order operator `∑ A i y ∂ᵢ` in the vector variable. -/
def dirac (A : Fin n → Y → W →L[ℝ] W') (F : Y → EuclideanSpace ℝ (Fin n) → W) (y : Y)
    (z : EuclideanSpace ℝ (Fin n)) : W' :=
  ∑ i, A i y (fderiv ℝ (F y) z (EuclideanSpace.single i 1))

/-- A first order operator with smooth coefficients lowers the degree by one. -/
theorem IsSymbol.dirac (hg : IsFrozenMetric U g G) {A : Fin n → Y → W →L[ℝ] W'}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U) {m : ℤ} {F : Y → EuclideanSpace ℝ (Fin n) → W}
    (hF : IsSymbol U g m F) : IsSymbol U g (m - 1) (Gauge.Symbol.dirac A F) :=
  IsSymbol.sum _ fun i _ => (hF.deriv_snd hg (EuclideanSpace.single i 1)).mapL (hA i)

/-- **The square of the Dirac operator is minus the Laplacian.** -/
theorem dirac_dirac (hg : IsFrozenMetric U g G) {A : Fin n → Y → W →L[ℝ] W}
    (hcl : ∀ y ∈ U, ∀ i j w, A i y (A j y w) + A j y (A i y w) = (-2 * G y i j) • w) {m : ℤ}
    {F : Y → EuclideanSpace ℝ (Fin n) → W} (hF : IsSymbol U g m F) {y : Y} (hy : y ∈ U)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ≠ 0) :
    dirac A (dirac A F) y z = -Gauge.Symbol.laplace G F y z := by
  set e : Fin n → EuclideanSpace ℝ (Fin n) := fun i => EuclideanSpace.single i 1
  set s : Fin n → Fin n → W := fun i j => fderiv ℝ (fun w => fderiv ℝ (F y) w (e j)) z (e i)
  have hsymm : ∀ i j, s i j = s j i := fun i j => by
    have hd : DifferentiableAt ℝ (fderiv ℝ (F y)) z :=
      ((hF.contDiffAt_snd hg hy hz).fderiv_right (m := 1) (by norm_cast)).differentiableAt
        (by simp)
    have hs : ∀ i j, s i j = fderiv ℝ (fderiv ℝ (F y)) z (e i) (e j) := fun i j => by
      simp only [s]
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simp
    rw [hs, hs]
    exact (hF.contDiffAt_snd hg hy hz).isSymmSndFDerivAt (by simpa using WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤)) (e i) (e j)
  have h1 : dirac A (dirac A F) y z = ∑ i, ∑ j, A i y (A j y (s i j)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hd : HasFDerivAt (fun w => ∑ j, A j y (fderiv ℝ (F y) w (e j)))
        (∑ j, (A j y).comp (fderiv ℝ (fun w => fderiv ℝ (F y) w (e j)) z)) z :=
      HasFDerivAt.fun_sum fun j _ => (A j y).hasFDerivAt.comp z
        ((hF.deriv_snd hg (e j)).differentiableAt_snd hg hy hz).hasFDerivAt
    rw [show fderiv ℝ (dirac A F y) z = _ from hd.fderiv, sum_apply, map_sum]
    rfl
  have h2 : (2 : ℝ) • ∑ i, ∑ j, A i y (A j y (s i j)) =
      (2 : ℝ) • -Gauge.Symbol.laplace G F y z := by
    calc (2 : ℝ) • ∑ i, ∑ j, A i y (A j y (s i j))
        = ∑ i, ∑ j, A i y (A j y (s i j)) + ∑ i, ∑ j, A i y (A j y (s i j)) := two_smul ℝ _
      _ = ∑ i, ∑ j, (A i y (A j y (s i j)) + A j y (A i y (s i j))) := by
        conv_lhs => arg 2; rw [Finset.sum_comm]
        simp only [Finset.sum_add_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          rw [hsymm j i])
      _ = (2 : ℝ) • -Gauge.Symbol.laplace G F y z := by
        simp only [hcl y hy, Gauge.Symbol.laplace, s, e, Finset.smul_sum,
          ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by module
  rw [h1]
  exact smul_right_injective W (two_ne_zero : (2 : ℝ) ≠ 0) h2

/-- **The Dirac operator maps the symbols of degree `m + 1` onto those of degree `m > -n`.** -/
theorem IsSymbol.exists_dirac_eq (hg : IsFrozenMetric U g G) {A : Fin n → Y → W →L[ℝ] W}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    (hcl : ∀ y ∈ U, ∀ i j w, A i y (A j y w) + A j y (A i y w) = (-2 * G y i j) • w) {m : ℤ}
    (hm : -(n : ℤ) < m) {F : Y → EuclideanSpace ℝ (Fin n) → W} (hF : IsSymbol U g m F) :
    ∃ E : Y → EuclideanSpace ℝ (Fin n) → W, IsSymbol U g (m + 1) E ∧
      ∀ y ∈ U, ∀ z, z ≠ 0 → Gauge.Symbol.dirac A E y z = F y z := by
  obtain ⟨P, hP, hP'⟩ := hF.neg.exists_laplace_eq hg hm
  refine ⟨Gauge.Symbol.dirac A P, ?_, fun y hy z hz => ?_⟩
  · have := hP.dirac hg hA
    rwa [show m + 2 - 1 = m + 1 by ring] at this
  · rw [dirac_dirac hg hcl hP hy hz, hP' y hy z hz, neg_neg]

/-- **The leading term in dimension three**: `D (c r⁻¹)` is killed by `D` off the origin. -/
theorem dirac_dirac_inv_radius {g G : Y → Fin 3 → Fin 3 → ℝ} (hg : IsFrozenMetric U g G)
    {A : Fin 3 → Y → W →L[ℝ] W}
    (hcl : ∀ y ∈ U, ∀ i j w, A i y (A j y w) + A j y (A i y w) = (-2 * G y i j) • w)
    {c : Y → W} (hc : ContDiffOn ℝ ∞ c U) {y : Y} (hy : y ∈ U)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ≠ 0) :
    dirac A (dirac A fun y z => radius g y z ^ (-1 : ℤ) • c y) y z = 0 := by
  have h : IsPolySymbol (n := 3) U 0 fun y _ => c y := .const hc
  rw [dirac_dirac hg hcl (IsSymbol.term (m := -1) h (by decide) (by simp)) hy hz,
    laplace_radius_zpow_smul hg h (-1) hy hz, h.laplace_eq_zero zero_le_one hy]
  norm_num

/-- **Every order of a parametrix exists.**  If `T j` maps symbols of degree `m` to symbols of
degree `m - 1 + j`, there are symbols `E k` of degree `k + 1 - n`, starting with a given one, with
`D E (k + 1) = -∑ T (j + 1) E (k - j)`, the sum over `j ≤ k`. -/
theorem exists_parametrix_seq (hg : IsFrozenMetric U g G) {A : Fin n → Y → W →L[ℝ] W}
    (hA : ∀ i, ContDiffOn ℝ ∞ (A i) U)
    (hcl : ∀ y ∈ U, ∀ i j w, A i y (A j y w) + A j y (A i y w) = (-2 * G y i j) • w)
    (T : ℕ → (Y → EuclideanSpace ℝ (Fin n) → W) → Y → EuclideanSpace ℝ (Fin n) → W)
    (hT : ∀ (j : ℕ) (m : ℤ) (F : Y → EuclideanSpace ℝ (Fin n) → W), 1 ≤ j → IsSymbol U g m F →
      IsSymbol U g (m - 1 + j) (T j F))
    {E₀ : Y → EuclideanSpace ℝ (Fin n) → W} (hE₀ : IsSymbol U g (1 - n) E₀) :
    ∃ E : ℕ → Y → EuclideanSpace ℝ (Fin n) → W, E 0 = E₀ ∧
      (∀ k : ℕ, IsSymbol U g (k + 1 - n) (E k)) ∧
      ∀ k : ℕ, ∀ y ∈ U, ∀ z, z ≠ 0 →
        dirac A (E (k + 1)) y z = -∑ j ∈ Finset.range (k + 1), T (j + 1) (E (k - j)) y z := by
  choose sol hsol using fun (m : ℤ) (hm : -(n : ℤ) < m)
    (F : Y → EuclideanSpace ℝ (Fin n) → W) (hF : IsSymbol U g m F) =>
      hF.exists_dirac_eq hg hA hcl hm
  have step : ∀ (k : ℕ) (P : ℕ → Y → EuclideanSpace ℝ (Fin n) → W),
      ∃ E : Y → EuclideanSpace ℝ (Fin n) → W, (∀ i ≤ k, IsSymbol U g (i + 1 - n) (P i)) →
        IsSymbol U g ((k + 1 : ℕ) + 1 - n) E ∧ ∀ y ∈ U, ∀ z, z ≠ 0 →
          dirac A E y z = -∑ j ∈ Finset.range (k + 1), T (j + 1) (P (k - j)) y z := by
    intro k P
    by_cases hP : ∀ i ≤ k, IsSymbol U g (i + 1 - n) (P i)
    · have hR : IsSymbol U g ((k + 1 : ℕ) - n)
          fun y z => -∑ j ∈ Finset.range (k + 1), T (j + 1) (P (k - j)) y z := by
        refine (IsSymbol.sum _ fun j hj => ?_).neg
        have hj' : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have := hT (j + 1) _ _ (by omega) (hP (k - j) (Nat.sub_le k j))
        rwa [show ((k - j : ℕ) : ℤ) + 1 - n - 1 + (j + 1 : ℕ) = (k + 1 : ℕ) - n by omega] at this
      have hm : -(n : ℤ) < (k + 1 : ℕ) - n := by omega
      refine ⟨sol _ hm _ hR, fun _ => ⟨?_, (hsol _ hm _ hR).2⟩⟩
      have := (hsol _ hm _ hR).1
      rwa [show ((k + 1 : ℕ) : ℤ) + 1 - n = (k + 1 : ℕ) - n + 1 by ring]
    · exact ⟨0, fun h => absurd h hP⟩
  choose next hnext using step
  let B : ℕ → ℕ → Y → EuclideanSpace ℝ (Fin n) → W := fun k =>
    Nat.rec (fun _ => E₀) (fun k P => Function.update P (k + 1) (next k P)) k
  have hB : ∀ k i, i ≤ k → B k i = B i i := fun k => by
    induction k with
    | zero => intro i hi; rw [Nat.le_zero.1 hi]
    | succ k ih =>
      intro i hi
      rcases hi.eq_or_lt with rfl | hi'
      · rfl
      · exact (Function.update_of_ne (by omega) _ _).trans (ih i (by omega))
  have hS : ∀ k : ℕ, IsSymbol U g (k + 1 - n) (B k k) := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases k with _ | k
      · simpa [B] using hE₀
      · show IsSymbol U g _ (Function.update (B k) (k + 1) (next k (B k)) (k + 1))
        rw [Function.update_self]
        exact (hnext k (B k) fun i hi => hB k i hi ▸ ih i (by omega)).1
  refine ⟨fun k => B k k, rfl, hS, fun k y hy z hz => ?_⟩
  show dirac A (Function.update (B k) (k + 1) (next k (B k)) (k + 1)) y z = _
  rw [Function.update_self, (hnext k (B k) fun i hi => hB k i hi ▸ hS i).2 y hy z hz]
  refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ => ?_)
  rw [hB k (k - j) (Nat.sub_le k j)]

end Gauge.Symbol
