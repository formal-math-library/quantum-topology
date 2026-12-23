/-
Elementary sl2 foams on pairs of heights of which the second one is shifted by an odd number.
-/
import Canon.Lemmas.FoamCategories.Sl2.Webs.MoveValues
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickOddShifts

/-!
# Odd shifts of the second height

Elementary foams do not see a constant that is added to the heights near their bricks if it is even
for the second pigment. If it is odd, they see it only by the signs of the pairs of heights below
and above them.

* `FoamCat.Sl2.moveOp_membrane_add_of_odd`: one membrane.
* `FoamCat.Sl2.moveHom_add_of_odd`: combinations of composites.
-/

open GlFoam GlFoam.Brick
open Finsupp (single)
open MvPolynomial (X)
open scoped Polynomial

noncomputable section

namespace FoamCat.Sl2

variable {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {H₀ H : ℤ × ℤ →₀ ℤ}
  {p : ℤ × ℤ} {c d : ℤ} {N : ℕ} {τ : Fin 2 → ℤ × ℤ →₀ ℤ} {e : Fin 2 → ℤ}

/-- **A membrane on heights that are shifted by an odd number** for the second pigment. -/
theorem moveOp_membrane_add_of_odd (hφ : φ (X 0) ≠ φ (X 1)) (he : Odd (e 1))
    (hτ : ∀ x, ∀ q ∈ box (N + 1), τ x q = e x) (hp : p ∈ box N) (hc : c ≠ 0)
    (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) (b : HeightFamily H 2) :
    moveOp φ (.membrane p c) v (b.1 + τ) = (-1) ^ oddExponent b.1 *
      moveOp φ (.membrane p c) (fun a => (-1) ^ oddExponent a * v (a + τ)) b.1 := by
  classical
  have hraise : ∀ S, raisePair p c.sign S (b.1 + τ) = raisePair p c.sign S b.1 + τ := fun S =>
    funext fun x => by
      rw [raisePair, Pi.add_apply, Pi.add_apply, raisePair]
      abel
  have hzero : ∀ x {s : Segment}, leftBrick s = p ∨ rightBrick s = p → jump (τ x) s = 0 :=
    fun x s hs => by
      obtain ⟨hl, hr⟩ := bricks_mem_box hp hs
      rw [jump, hτ x _ hl, hτ x _ hr, sub_self]
  have htame : ∀ a, IsTame p (a + τ) ↔ IsTame p a := fun a => by
    refine forall_congr' fun s => imp_congr_right fun hs => forall_congr' fun x => ?_
    rw [Pi.add_apply, jump_add, hzero x hs, add_zero, jump_sum, jump_sum]
    simp only [Pi.add_apply, jump_add, hzero _ hs, add_zero]
  simp only [moveOp, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, hraise, htame, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have ha := (isHeightFamily_raisePair_iff hc b S).2 (Finset.mem_filter.1 hS).2
  have hat : ∀ x, raisePair p c.sign S b.1 x p - b.1 x p = if x ∈ S then c.sign else 0 := by
    simp [raisePair]
  have hj : IsJump (if (0 : Fin 2) ∈ S then c.sign else 0)
      (if (1 : Fin 2) ∈ S then c.sign else 0) := by
    rcases lt_trichotomy c 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]
      split_ifs <;> decide
    · exact absurd h hc
    · rw [Int.sign_eq_one_of_pos h]
      split_ifs <;> decide
  rw [specialValue_stepWeight_add hφ b.2 ha
    (fun x r hr => by rw [raisePair, Finsupp.add_apply, Finsupp.single_eq_of_ne hr, add_zero])
    (by rwa [hat, hat]) (by simpa using hc) he (fun x k => hτ x _ (hexNeighbour_mem_box hp k))
    fun x => hτ x _ (box_subset_box_succ N hp)]
  have hs : (-1 : K) ^ (oddExponent (raisePair p c.sign S b.1) - oddExponent b.1) =
      (-1) ^ oddExponent b.1 * (-1) ^ oddExponent (raisePair p c.sign S b.1) := by
    rw [zpow_sub₀ (neg_ne_zero.2 one_ne_zero), div_eq_mul_inv, ← inv_zpow, inv_neg_one, mul_comm]
  rw [hs]
  ring

/-- A dot on shifted heights. -/
theorem moveOp_dot_add (hτ : ∀ x, ∀ q ∈ box (N + 1), τ x q = e x) {s : Segment}
    (hl : leftBrick s ∈ box N) (hr : rightBrick s ∈ box N) (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K)
    (b : Fin 2 → ℤ × ℤ →₀ ℤ) :
    moveOp φ (.dot s) v (b + τ) = (-1) ^ oddExponent b *
      moveOp φ (.dot s) (fun a => (-1) ^ oddExponent a * v (a + τ)) b := by
  have hzero : ∀ x, jump (τ x) s = 0 := fun x => by
    rw [jump, hτ x _ (box_subset_box_succ N hl), hτ x _ (box_subset_box_succ N hr), sub_self]
  simp only [moveOp_dot_apply, Pi.add_apply, jump_add, hzero, add_zero]
  rw [mul_left_comm, ← mul_assoc ((-1) ^ _), ← mul_zpow]
  simp

/-- Composites on shifted heights. -/
theorem IsComposite.moveHom_add_of_odd (hφ : φ (X 0) ≠ φ (X 1)) (he : Odd (e 1))
    (hτ : ∀ x, ∀ q ∈ box (N + 1), τ x q = e x) {l : List Move} {T : Continuation H₀ H}
    (h : IsComposite (box N) l T d) (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K) (b : HeightFamily H₀ 2) :
    moveHom φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod v (b.1 + τ) = (-1) ^ oddExponent b.1 *
      moveHom φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod
        (fun a => (-1) ^ oddExponent a * v (a + τ)) b.1 := by
  have hsq : ∀ (n : ℤ) (x : K), (-1) ^ n * ((-1) ^ n * x) = x := fun n x => by
    rw [← mul_assoc, ← mul_zpow]
    simp
  have congr : ∀ {l : List Move} {H : ℤ × ℤ →₀ ℤ} {T : Continuation H₀ H} {d : ℤ},
      IsComposite (box N) l T d → ∀ u w : (Fin 2 → ℤ × ℤ →₀ ℤ) → K,
        (∀ a : HeightFamily H 2, u a.1 = (-1) ^ oddExponent a.1 * w a.1) →
        moveHom φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod
            (fun a => (-1) ^ oddExponent a * u a) b.1 =
          moveHom φ (l.map (FreeAlgebra.ι (SymPoly 2 ℤ))).prod w b.1 := fun h u w hu => by
    rw [← sub_eq_zero, ← Pi.sub_apply, ← map_sub]
    exact h.moveHom_apply_eq_zero b fun a _ => by rw [Pi.sub_apply, hu, hsq, sub_self]
  induction h generalizing v with
  | nil => simp [hsq]
  | @membrane _ _ _ _ _ _ p c h hp hc _ _ ih =>
    have hc₀ : c ≠ 0 := by
      rintro rfl
      simp at hc
    have := congr h (fun a => moveOp φ (.membrane p c) v (a + τ)) _ fun a =>
      moveOp_membrane_add_of_odd hφ he hτ hp hc₀ v a
    simp [moveHom_ι, ih, this]
  | @dot _ H _ _ h e hl hr ih =>
    have := congr h (fun a => moveOp φ (.dot (segmentOf H e)) v (a + τ)) _ fun a =>
      moveOp_dot_add hτ hl hr v a.1
    simp [moveHom_ι, ih, this]

/-- **Combinations of composites on heights that are shifted by an odd number** for the second
pigment: they are the same up to the signs of the pairs of heights. -/
theorem moveHom_add_of_odd (hφ : φ (X 0) ≠ φ (X 1)) (he : Odd (e 1))
    (hτ : ∀ x, ∀ q ∈ box (N + 1), τ x q = e x) {F : FreeAlgebra (SymPoly 2 ℤ) Move}
    {f : FoamBetween PlaneWeb.empty (web H₀) → FoamBetween (web H) PlaneWeb.empty → ℤ[X]}
    (h : (F, f) ∈ compositeValues (box N) H₀ H d) (v : (Fin 2 → ℤ × ℤ →₀ ℤ) → K)
    (b : HeightFamily H₀ 2) : moveHom φ F v (b.1 + τ) = (-1) ^ oddExponent b.1 *
      moveHom φ F (fun a => (-1) ^ oddExponent a * v (a + τ)) b.1 := by
  refine compositeValues_induction (P := fun F _ => moveHom φ F v (b.1 + τ) =
      (-1) ^ oddExponent b.1 * moveHom φ F (fun a => (-1) ^ oddExponent a * v (a + τ)) b.1)
    (fun l T e s k hT _ _ => ?_) (by simp) (fun F f F' f' h h' => ?_) (fun a F f h => ?_) h
  · rw [moveHom_smul, LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply,
      hT.moveHom_add_of_odd hφ he hτ, mul_smul_comm]
  · rw [map_add, LinearMap.add_apply, LinearMap.add_apply, Pi.add_apply, Pi.add_apply, h, h',
      mul_add]
  · rw [map_zsmul, LinearMap.smul_apply, LinearMap.smul_apply, Pi.smul_apply, Pi.smul_apply, h,
      mul_smul_comm]

end FoamCat.Sl2
