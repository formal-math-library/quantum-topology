/-
Equivariant Euler classes for weights that are not zero are invertible.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundle

/-!
# Invertible Euler classes

A torus acts on the fibres of a curve bundle with a weight `a`.  Then the equivariant Euler class is
a power of `a` up to classes of positive degree.  These are nilpotent, so it is invertible unless
`a = 0`.  The Euler class of a torus bundle is the product of those of its fixed and moving part.

## Main definitions

* `GromovWitten.FixedMaps.TorusBundle.fixed`: the part that the torus does not move.

## Main results

* `GromovWitten.CurveBundle.isUnit_eulerAt`
* `GromovWitten.FixedMaps.TorusBundle.isUnit_eulerClass_moving`
* `GromovWitten.FixedMaps.TorusBundle.eulerClass_fixed_mul_moving`
-/

open Finset FurtherTheory FurtherNotions StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten

open StableNodalCurve (Moduli)

/-- The equivariant Euler class is a power of the weight, up to nilpotent classes. -/
theorem CurveBundle.isNilpotent_eulerAt_sub {g n : ℕ} {ι : Type} [Fintype ι]
    (V : CurveBundle g n fun _ : ι => 1) (hg : 2 < 2 * g + n) (a : ℂ) :
    IsNilpotent (V.eulerAt hg a - algebraMap ℂ _ (a ^ Fintype.card ι)) := by
  have h1 : V.eulerAt hg a = (∑ j ∈ range (Fintype.card ι), a ^ j •
      (⟨(V.eulerPolynomial (fun _ => one_pos) hg).coeff j, isEvenClass_of_isPureDegree
        (even_two_mul _) (V.isPureDegree_coeff_eulerPolynomial (fun _ => one_pos) hg j)⟩ :
          evenRing (Moduli g n))) + algebraMap ℂ _ (a ^ Fintype.card ι) := by
    rw [eulerAt, sum_range_succ, Algebra.algebraMap_eq_smul_one]
    congr 2
    refine Subtype.ext ?_
    simpa using V.coeff_eulerPolynomial_card (fun _ => one_pos) hg
  rw [h1, add_sub_cancel_right]
  refine isNilpotent_sum fun j hj => IsNilpotent.smul ⟨3 * g + n, Subtype.ext ?_⟩ _
  obtain ⟨c, hc⟩ := (V.isPureDegree_coeff_eulerPolynomial (fun _ => one_pos) hg j).pow (3 * g + n)
  have hj : 1 ≤ Fintype.card ι - j := Nat.sub_pos_of_lt (mem_range.1 hj)
  refine hc.trans ?_
  rw [DeligneMumford.eq_zero_of_degree_lt ?_ c, map_zero]
  · rfl
  · calc 2 * (3 * g + n - 3) < (3 * g + n) * (2 * 1) := by omega
      _ ≤ _ := by gcongr

/-- The Euler class for a weight that is not `0` is invertible. -/
theorem CurveBundle.isUnit_eulerAt {g n : ℕ} {ι : Type} [Fintype ι]
    (V : CurveBundle g n fun _ : ι => 1) (hg : 2 < 2 * g + n) {a : ℂ} (ha : a ≠ 0) :
    IsUnit (V.eulerAt hg a) := by
  rw [← sub_add_cancel (V.eulerAt hg a) (algebraMap ℂ _ (a ^ Fintype.card ι))]
  exact (V.isNilpotent_eulerAt_sub hg a).isUnit_add_right_of_commute
    ((IsUnit.mk0 _ (pow_ne_zero _ ha)).map _) (Commute.all _ _)

namespace FixedMaps.TorusBundle

variable {V : Type} {g n : V → ℕ} (B : TorusBundle g n) (hg : ∀ v, 2 < 2 * g v + n v)

/-- The part that the torus does not move: the summands with the weight `0`. -/
abbrev fixed : TorusBundle g n :=
  B.restrict fun i => B.weight i = 0

/-- The Euler class of the part that the torus moves is invertible. -/
theorem isUnit_eulerClass_moving : IsUnit (B.moving.eulerClass hg) := by
  classical
  rw [eulerClass_restrict]
  refine IsUnit.prod_univ_iff.2 fun i => ?_
  split_ifs with hi
  exacts [((B.bundle i).isUnit_eulerAt _ hi).map _, isUnit_one]

/-- The fixed and the moving part. -/
theorem eulerClass_fixed_mul_moving :
    B.fixed.eulerClass hg * B.moving.eulerClass hg = B.eulerClass hg := by
  classical
  rw [eulerClass_restrict, eulerClass_restrict, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : B.weight i = 0
  · rw [if_pos hi, if_neg (not_not.2 hi), mul_one]
  · rw [if_neg hi, if_pos hi, one_mul]

/-- If the torus fixes no vector but `0`, the moving part is the whole bundle. -/
theorem eulerClass_moving_of_ne_zero (hB : ∀ i, B.weight i ≠ 0) :
    B.moving.eulerClass hg = B.eulerClass hg := by
  classical
  rw [eulerClass_restrict]
  exact prod_congr rfl fun i _ => if_pos (hB i)

theorem eulerClass_fixed_pi {κ : Type} [Fintype κ] (B : κ → TorusBundle g n) :
    (pi B).fixed.eulerClass hg = ∏ k, (B k).fixed.eulerClass hg := by
  simp only [eulerClass_restrict]
  exact Fintype.prod_sigma _

theorem eulerClass_fixed_sum (B B' : TorusBundle g n) :
    (B.sum B').fixed.eulerClass hg = B.fixed.eulerClass hg * B'.fixed.eulerClass hg := by
  rw [sum, eulerClass_fixed_pi, Fintype.prod_bool, mul_comm]
  rfl

/-- A trivial line that the torus fixes has no Euler class. -/
theorem eulerClass_fixed_line_zero (v : V) :
    (line v 0 : TorusBundle g n).fixed.eulerClass hg = 0 := by
  classical
  rw [eulerClass_restrict]
  have h := eulerClass_line hg v 0
  rw [eulerClass_single, map_zero] at h
  exact (Fintype.prod_unique (ι := Unit) _).trans ((if_pos rfl).trans h)

end FixedMaps.TorusBundle

end GromovWitten
