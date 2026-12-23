/-
Torus covers of the tori of a column.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.TorusCover
import Canon.Lemmas.FurtherProofs.PropertyP.Strip.Column

/-!
# Torus covers of columns

A column of tori is covered by a vector space, with two translations which lead to anticommuting
quaternions.

## Main definition

* `FurtherProofs.PropertyP.TorusColumn.torus C`: the torus in the middle of a column.

## Main result

* `FurtherProofs.PropertyP.TorusColumn.hasTorusCover_range`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The quaternions of two elements which generate the group anticommute. -/
theorem pairTwist_mul_of_exists_eq_pow {a b : Fin 2 → ℤˣ} (h : ∀ g, ∃ m n : ℕ, g = a ^ m * b ^ n) :
    pairTwist a * pairTwist b = -(pairTwist b * pairTwist a) := by
  have hsq (g : Fin 2 → ℤˣ) (hg : g ≠ 1) : pairTwist g * pairTwist g = -1 := by
    have h1 := pairTwist_mul g g
    rw [show g * g = 1 from funext fun i => Int.units_mul_self _,
      show pairTwist 1 = 1 by simp [pairTwist]] at h1
    rcases h1 with h1 | h1
    · exact (hg (eq_one_of_pairTwist (mul_self_eq_one_iff.1 h1.symm))).elim
    · rw [h1, neg_neg]
  have hp (a : Fin 2 → ℤˣ) (n : ℕ) : ∃ m : Fin 2, a ^ n = a ^ (m : ℕ) :=
    ⟨⟨n % 2, n.mod_lt two_pos⟩, pow_eq_pow_mod n (funext fun i => Int.units_sq (a i))⟩
  have key : ∀ a b : Fin 2 → ℤˣ, (∀ g, ∃ m n : Fin 2, g = a ^ (m : ℕ) * b ^ (n : ℕ)) →
      a ≠ 1 ∧ b ≠ 1 ∧ a * b ≠ 1 := by decide
  obtain ⟨ha, hb, hab⟩ := key a b fun g => by
    obtain ⟨m, n, h⟩ := h g
    obtain ⟨m', hm⟩ := hp a m
    obtain ⟨n', hn⟩ := hp b n
    exact ⟨m', n', by rw [h, hm, hn]⟩
  have key : ∀ p q : ℍ[ℝ], p * p = -1 → q * q = -1 → p * q * (p * q) = -1 → p * q = -(q * p) :=
    fun p q hp hq h => by
      calc p * q = -(p * (p * q * (p * q)) * q) := by rw [h]; simp
        _ = -(p * p * (q * p) * (q * q)) := by simp only [mul_assoc]
        _ = -(q * p) := by rw [hp, hq]; simp
  refine key _ _ (hsq a ha) (hsq b hb) ?_
  rw [← hsq _ hab]
  rcases pairTwist_mul a b with h | h <;> simp [h]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [MulAction (Fin 2 → ℤˣ) N]

namespace TorusColumn

variable (C : TorusColumn J N (Fin 2 → ℤˣ))

/-- The torus in the middle of a column. -/
def torus : Set N := C.coord '' {x | x 0 = 0}

theorem coord_mem_torus_iff {x : Fin 3 → ℝ} : C.coord x ∈ C.torus ↔ x 0 = 0 := by
  refine ⟨fun ⟨y, hy, hyx⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  obtain ⟨m, n, rfl⟩ := C.exists_eq_add hyx.symm
  simpa using hy

/-- The elements of the group act as translations along the tori. -/
theorem exists_smul_eq (g : Fin 2 → ℤˣ) :
    ∃ v : Fin 3 → ℝ, v 0 = 0 ∧ ∀ x, g • C.coord x = C.coord (x + v) := by
  have h {a : Fin 2 → ℤˣ} {v : Fin 3 → ℝ} (h : ∀ x, C.coord (x + v) = a • C.coord x) (n : ℕ) (x) :
      a ^ n • C.coord x = C.coord (x + n • v) := by
    induction n with
    | zero => simp
    | succ n hn => rw [pow_succ', mul_smul, hn, ← h, succ_nsmul, add_assoc]
  obtain ⟨m, n, rfl⟩ := C.exists_eq_pow g
  exact ⟨n • Pi.single 2 1 + m • Pi.single 1 1, by simp, fun x => by
    rw [mul_smul, h C.coord_add_second, h C.coord_add_first, add_assoc]⟩

/-- **Torus covers of columns.** -/
theorem hasTorusCover_range : HasTorusCover pairTwist (range C.coord) := by
  let v : Fin 2 → Fin 3 → ℝ := ![Pi.single 1 1, Pi.single 2 1]
  have hg := pairTwist_mul_of_exists_eq_pow C.exists_eq_pow
  refine ⟨Fin 3 → ℝ, _, inferInstance, C.coord, fun k => Homeomorph.addRight (v k),
    ![C.first, C.second], ⟨C.isLocalDiffeomorph.isLocalHomeomorph, rfl, ?_, fun k x => ?_,
      fun x y hxy => ?_⟩, closure_range_eq_top hg, hg⟩
  · exact Homeomorph.ext fun x => add_right_comm _ _ _
  · fin_cases k
    exacts [C.coord_add_first x, C.coord_add_second x]
  · obtain ⟨m, n, h⟩ := C.exists_eq_add hxy.symm
    have hz (k) (n : ℤ) (x : Fin 3 → ℝ) : (Homeomorph.addRight (v k) ^ n) x = x + n • v k := by
      induction n generalizing x with
      | zero => simp
      | succ n hn =>
        rw [zpow_add_one, Homeomorph.mul_apply, hn, add_comm (n : ℤ), add_smul, one_smul,
          ← add_assoc]
        rfl
      | pred n hn =>
        rw [zpow_sub_one, Homeomorph.mul_apply, hn, sub_eq_neg_add, add_smul, neg_one_smul,
          ← add_assoc]
        rfl
    refine ⟨Homeomorph.addRight (v 1) ^ n * Homeomorph.addRight (v 0) ^ m, mul_mem
      (zpow_mem (Subgroup.subset_closure (mem_range_self 1)) _)
      (zpow_mem (Subgroup.subset_closure (mem_range_self 0)) _), ?_⟩
    rw [Homeomorph.mul_apply, hz, hz, h]
    ext i
    fin_cases i <;> simp [v]

end TorusColumn

end FurtherProofs.PropertyP
