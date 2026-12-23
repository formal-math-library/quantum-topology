/-
Integrals over the loci of the covers of a line and of the constant maps.
-/
import Canon.Lemmas.FurtherNotions.FixedLocus.Cover
import Canon.Lemmas.FurtherNotions.FixedLocus.Vertex

/-!
# Covers of a line, and constant maps

Two kinds of fixed loci of maps to a threefold have few vertices: the covers of one line without
contracted curves have the two ends of the line, and the constant maps have one vertex.

## Main results

* `FurtherNotions.coverClass_one`, `FurtherNotions.coverClass_two`: covers of degree one and two of a line
  with the normal bundle `O(-1) ⊕ O(-1)`.
* `FurtherNotions.FixedLocus.integral_line`: covers of a line, with marked points at its ends.
* `FurtherNotions.FixedLocus.integral_constant`, `FurtherNotions.FixedLocus.integral_constant_three`:
  constant maps.
-/

open Finset FurtherTheory GromovWitten StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace FurtherNotions

section Cover

variable {K : Type*} [Field K] [Algebra ℚ K] {t : K} (ht : t ≠ 0) {u : Fin 3 → K} (hu : u 0 = t)
include ht hu

/-- An isomorphism to a line with the normal bundle `O(-1) ⊕ O(-1)`. -/
theorem coverClass_one : coverClass t u ![2, -1, -1] 1 = -(t ^ 2)⁻¹ := by
  subst hu
  rw [coverClass_eq_edgeContribution ht rfl one_ne_zero fun i hi k hk => ?_]
  · simp [edgeContribution, lineBundleFactor, neg_div]
  · rw [mem_Icc] at hk
    fin_cases i
    exacts [(hi rfl).elim, absurd (hk.1.trans hk.2) (by decide), absurd (hk.1.trans hk.2) (by decide)]

/-- A double cover of a line with the normal bundle `O(-1) ⊕ O(-1)`. -/
theorem coverClass_two :
    coverClass t u ![2, -1, -1] 2 = (2 * u 1 + t) * (2 * u 2 + t) / t ^ 4 := by
  subst hu
  have := algebraRat.charZero K
  rw [coverClass_eq_edgeContribution ht rfl two_ne_zero fun i hi k hk => ?_]
  · simp [edgeContribution, lineBundleFactor, show Nat.factorial 2 = 2 from rfl]
    field_simp
  · rw [mem_Icc] at hk
    fin_cases i
    exacts [(hi rfl).elim, absurd (hk.1.trans hk.2) (by decide), absurd (hk.1.trans hk.2) (by decide)]

end Cover

namespace FixedLocus

/-- **Covers of a line**: at its two ends the covering lines have the weights `x`. -/
theorem integral_line {E : ℕ} (w : Fin 2 → Fin 3 → ℂ) {ends : Fin E → Bool → Fin 2 × Fin 3}
    {l : Fin E → Fin 3 → ℤ} {d : Fin E → ℕ} {x : Fin 2 → ℂ} (hx : ∀ i, x i ≠ 0)
    (hz : ∀ i, branches w ends d (fun _ => []) i = [x i]) (a : Fin 2 → List ℕ) :
    integral (fun _ => 0) w ends l d a =
      (∏ e, coverClass (w (ends e false).1 (ends e false).2) (w (ends e false).1) (l e) (d e)) *
        (markedVertexContribution 0 (w 0) ![x 0] (a 0) *
          markedVertexContribution 0 (w 1) ![x 1] (a 1)) / ∏ e, (d e : ℂ) := by
  have h (i : Fin 2) : (fun j : Fin 1 => [x i][j]) = ![x i] := funext fun j => by fin_cases j; rfl
  rw [integral_eq_prod _ _ _ hz (by simpa using hx), Fin.prod_univ_two, ← h, ← h]
  rfl

/-- Covers of a line without marked points. -/
theorem integral_line_unmarked {E : ℕ} (w : Fin 2 → Fin 3 → ℂ) {ends : Fin E → Bool → Fin 2 × Fin 3}
    {l : Fin E → Fin 3 → ℤ} {d : Fin E → ℕ} {x : Fin 2 → ℂ} (hx : ∀ i, x i ≠ 0)
    (hz : ∀ i, branches w ends d (fun _ => []) i = [x i]) :
    integral (fun _ => 0) w ends l d (fun _ => []) =
      (∏ e, coverClass (w (ends e false).1 (ends e false).2) (w (ends e false).1) (l e) (d e)) *
        (x 0 * x 1) / ∏ e, (d e : ℂ) := by
  rw [integral_line w hx hz, Multiset.coe_nil, vertex_zero_one, vertex_zero_one]
  rfl

/-- **Constant maps** to a fixed point. -/
theorem integral_constant (g : ℕ) (w : Fin 3 → ℂ) (a : List ℕ) :
    integral (V := 1) (fun _ => g) (fun _ => w) ![] ![] ![] (fun _ => a) =
      markedVertexContribution g w ![] a := by
  rw [integral_eq_prod _ _ _ (z := fun _ => []) (fun _ => rfl) (by simp), Fin.prod_univ_one,
    univ_eq_empty, prod_empty, prod_empty, one_mul, div_one]
  exact congrArg (fun z : Fin 0 → ℂ => markedVertexContribution g w z a) (Subsingleton.elim _ _)

/-- Constant maps of rational curves with three marked points, where cotangent line classes
vanish. -/
theorem integral_constant_three (w : Fin 3 → ℂ) (a : Fin 3 → ℕ) :
    integral (V := 1) (fun _ => 0) (fun _ => w) ![] ![] ![] (fun _ => .ofFn a) =
      if a = 0 then (∏ i, w i)⁻¹ else 0 := by
  rw [integral_constant, ← Fin.univ_val_map,
    markedVertexContribution_eq_integral (m := 0) (l := 3) (by simp) w (fun j => j.elim0) a, map_prod]
  simp only [← dualHodgeClass_eq, dualHodgeClass_zero (n := 0 + 3) (by simp), prod_const_one,
    univ_eq_empty, prod_empty, one_mul]
  split_ifs with h
  · subst h
    simp only [Pi.zero_apply, pow_zero, prod_const_one]
    rw [Nat.cast_zero, zero_sub, zpow_neg_one]
    exact (congrArg _ (integralFacts_of_isDeligneMumford
      DeligneMumford.isDeligneMumford_data).integral_one).trans (mul_one _)
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    rw [prod_eq_zero (mem_univ i) (Subtype.ext (DeligneMumford.psi_pow_eq_zero _
      (Nat.pos_of_ne_zero hi))), Subalgebra.coe_zero, map_zero, mul_zero]

end FixedLocus

end FurtherNotions
