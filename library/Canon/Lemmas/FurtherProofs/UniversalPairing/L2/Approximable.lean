/-
Operators on the finite quotients of a group that come from finitely supported functions.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Approximable families of operators

A group `Y` has homomorphisms to finite groups `G j`.  A family of operators on functions on the
`G j` is approximable if, up to any given error, finitely supported functions on `Y` give the
images of the basis vectors in all `G j` at once.  Sums, products and limits of approximable
families are approximable.

## Main definitions

* `Canon.ProfiniteBoundary.spread`: the vector of a finitely supported function;
* `Canon.ProfiniteBoundary.IsApprox`: approximable families.
-/

open Finset Module
open scoped RealInnerProductSpace

namespace Canon.ProfiniteBoundary

variable {J : Type*} {G : J → Type*} [∀ j, Group (G j)] [∀ j, DecidableEq (G j)]
  {Y : Type*} [Group Y] (φ : ∀ j, Y →* G j)
  {ι κ ρ : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq ρ]

/-- The vector that a finitely supported function on `κ × Y` gives at an element of a quotient. -/
noncomputable def spread (j : J) (g : G j) : (κ × Y →₀ ℝ) →ₗ[ℝ] EuclideanSpace ℝ (κ × G j) :=
  Finsupp.linearCombination ℝ fun a => EuclideanSpace.single (a.1, g * φ j a.2) 1

variable {φ} in
/-- The vector of one point. -/
theorem spread_single (j : J) (g : G j) (a : κ × Y) (c : ℝ) :
    spread φ j g (Finsupp.single a c) = c • EuclideanSpace.single (a.1, g * φ j a.2) 1 := by
  simp [spread]

variable {φ} in
/-- Moving a function by an element of `Y`. -/
theorem spread_mapDomain (j : J) (g : G j) (y : Y) (w : κ × Y →₀ ℝ) :
    spread φ j g (w.mapDomain fun a => (a.1, y * a.2)) = spread φ j (g * φ j y) w := by
  simp only [spread, Finsupp.linearCombination_mapDomain]
  exact congrArg (fun f => Finsupp.linearCombination ℝ f w) (funext fun a => by simp [mul_assoc])

variable [∀ j, Fintype (G j)] [Fintype κ]

/-- A family of operators is approximable if the image of each basis vector is, up to any given
error, the same finitely supported function of `Y` in all quotients. -/
def IsApprox (A : ∀ j, EuclideanSpace ℝ (ι × G j) →ₗ[ℝ] EuclideanSpace ℝ (κ × G j)) : Prop :=
  ∀ i, ∀ ε > 0, ∃ w : κ × Y →₀ ℝ, ∀ j g,
    ‖A j (EuclideanSpace.single (i, g) 1) - spread φ j g w‖ ≤ ε

variable {φ}

/-- The norm is at most the sum of the absolute values. -/
theorem norm_spread_le (j : J) (g : G j) (w : κ × Y →₀ ℝ) :
    ‖spread φ j g w‖ ≤ w.sum fun _ c => |c| := by
  rw [spread, Finsupp.linearCombination_apply]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  simp [norm_smul]

namespace IsApprox

variable {A A' : ∀ j, EuclideanSpace ℝ (ι × G j) →ₗ[ℝ] EuclideanSpace ℝ (κ × G j)}

/-- Sums are approximable. -/
theorem add (hA : IsApprox φ A) (hA' : IsApprox φ A') : IsApprox φ fun j => A j + A' j := by
  intro i ε hε
  obtain ⟨w, hw⟩ := hA i (ε / 2) (half_pos hε)
  obtain ⟨w', hw'⟩ := hA' i (ε / 2) (half_pos hε)
  refine ⟨w + w', fun j g => ?_⟩
  rw [LinearMap.add_apply, map_add, add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add (hw j g) (hw' j g)).trans (add_halves ε).le)

/-- Multiples are approximable. -/
theorem smul (hA : IsApprox φ A) (c : ℝ) : IsApprox φ fun j => c • A j := by
  intro i ε hε
  obtain ⟨w, hw⟩ := hA i (ε / (|c| + 1)) (by positivity)
  refine ⟨c • w, fun j g => ?_⟩
  rw [LinearMap.smul_apply, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs]
  calc |c| * _ ≤ (|c| + 1) * (ε / (|c| + 1)) := by
        gcongr
        · linarith
        · exact hw j g
    _ = ε := by field_simp

/-- Negatives are approximable. -/
theorem neg (hA : IsApprox φ A) : IsApprox φ fun j => - A j := by
  simpa using hA.smul (-1)

/-- Differences are approximable. -/
theorem sub (hA : IsApprox φ A) (hA' : IsApprox φ A') : IsApprox φ fun j => A j - A' j := by
  simpa [sub_eq_add_neg] using hA.add hA'.neg

/-- A limit of approximable families. -/
theorem of_forall_exists (h : ∀ i, ∀ ε > 0, ∃ A', IsApprox φ A' ∧
      ∀ j g, ‖A j (EuclideanSpace.single (i, g) 1) - A' j (EuclideanSpace.single (i, g) 1)‖ ≤ ε) :
    IsApprox φ A := by
  intro i ε hε
  obtain ⟨A', hA', hd⟩ := h i (ε / 2) (half_pos hε)
  obtain ⟨w, hw⟩ := hA' i (ε / 2) (half_pos hε)
  refine ⟨w, fun j g => ?_⟩
  rw [← sub_add_sub_cancel]
  exact (norm_add_le _ _).trans ((add_le_add (hd j g) (hw j g)).trans (add_halves ε).le)

/-- The identity is approximable. -/
theorem id : IsApprox φ fun j => (1 : End ℝ (EuclideanSpace ℝ (κ × G j))) := by
  intro i ε hε
  refine ⟨Finsupp.single (i, 1) 1, fun j g => ?_⟩
  simp [spread_single, hε.le]

/-- Products with a bounded family are approximable. -/
theorem comp [Fintype ρ] {B : ∀ j, EuclideanSpace ℝ (κ × G j) →ₗ[ℝ] EuclideanSpace ℝ (ρ × G j)}
    (hB : IsApprox φ B) (hA : IsApprox φ A) {C : ℝ} (hC : ∀ j v, ‖B j v‖ ≤ C * ‖v‖) :
    IsApprox φ fun j => B j ∘ₗ A j := by
  intro i ε hε
  obtain ⟨w, hw⟩ := hA i (ε / 2 / (|C| + 1)) (by positivity)
  set M : ℝ := w.sum fun _ c => |c|
  have hM : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  choose v hv using fun k => hB k (ε / 2 / (M + 1)) (by positivity)
  refine ⟨w.sum fun a c => c • (v a.1).mapDomain fun b => (b.1, a.2 * b.2), fun j g => ?_⟩
  have h1 : ‖B j (A j (EuclideanSpace.single (i, g) 1)) - B j (spread φ j g w)‖ ≤ ε / 2 := by
    rw [← map_sub]
    calc _ ≤ C * _ := hC j _
      _ ≤ (|C| + 1) * (ε / 2 / (|C| + 1)) := by
        refine mul_le_mul ?_ (hw j g) (norm_nonneg _) (by positivity)
        linarith [le_abs_self C]
      _ = ε / 2 := by field_simp
  have h2 : ‖B j (spread φ j g w) - spread φ j g
      (w.sum fun a c => c • (v a.1).mapDomain fun b => (b.1, a.2 * b.2))‖ ≤ ε / 2 := by
    conv_lhs => rw [spread, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum]
    rw [map_sum, map_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ a ∈ w.support, |w a| * (ε / 2 / (M + 1)) := by
          refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
          rw [map_smul, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, spread_mapDomain]
          exact mul_le_mul_of_nonneg_left (hv _ j _) (abs_nonneg _)
      _ = M * (ε / 2 / (M + 1)) := by rw [← sum_mul]; rfl
      _ ≤ (M + 1) * (ε / 2 / (M + 1)) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  calc _ = ‖(B j (A j (EuclideanSpace.single (i, g) 1)) - B j (spread φ j g w)) +
        (B j (spread φ j g w) - spread φ j g
          (w.sum fun a c => c • (v a.1).mapDomain fun b => (b.1, a.2 * b.2)))‖ := by
        rw [sub_add_sub_cancel]
        rfl
    _ ≤ ε := (norm_add_le _ _).trans ((add_le_add h1 h2).trans (add_halves ε).le)

/-- Powers of a bounded family are approximable. -/
theorem pow {A : ∀ j, End ℝ (EuclideanSpace ℝ (κ × G j))} (hA : IsApprox φ A) {C : ℝ}
    (hC : ∀ j v, ‖A j v‖ ≤ C * ‖v‖) (q : ℕ) : IsApprox φ fun j => A j ^ q := by
  induction q with
  | zero => exact id
  | succ q ih =>
    simp_rw [pow_succ']
    exact hA.comp ih hC

end IsApprox

end Canon.ProfiniteBoundary
