/-
Parallel straight lines on the torus as loops of configurations.
-/
import Canon.Lemmas.Homfly.FramedSkein.SlopePowerSums
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Element
import Canon.Lemmas.Homfly.FramedSkein.TorusLoops.Shear

/-!
# Lines of a rational slope

For `p > 0` the curve of direction `(p, q)` of the torus at a constant height is the loop of `p`
strands at the angles `(q θ + 2π j) / p`; for coprime `p` and `q` it is the image of the first
axis under a matrix with first column `(p, q)`.

## Main results

* `Homfly.TorusLoop.isLoop_line`, `Homfly.TorusLoop.mappingClassMap_element_axis`.
-/

noncomputable section

namespace Homfly.TorusLoop

open Braid Braid.ClosedBraid Skein Set
open scoped Manifold ContDiff

variable (p : ℕ) [NeZero p] (q : ℤ)

/-- The slot of an integer among `p` slots. -/
def slot (i : ℤ) : Fin p :=
  ⟨(i % p).toNat, by
    have h1 := Int.emod_nonneg i (b := (p : ℤ)) (by simp [NeZero.ne p])
    have h2 := Int.emod_lt_of_pos i (b := (p : ℤ)) (by have := NeZero.pos p; omega)
    omega⟩

/-- The number of the slot of an integer. -/
theorem coe_slot (i : ℤ) : ((slot p i : ℕ) : ℤ) = i % p :=
  Int.toNat_of_nonneg (Int.emod_nonneg i (by simp [NeZero.ne p]))

/-- Every slot is the slot of its number. -/
theorem slot_coe (j : Fin p) : slot p (j : ℕ) = j := by
  apply Fin.ext
  have h := coe_slot p (j : ℕ)
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

/-- Slots are equal when the integers are congruent. -/
theorem slot_eq_slot_iff (i i' : ℤ) : slot p i = slot p i' ↔ i % p = i' % p := by
  rw [Fin.ext_iff, ← coe_slot, ← coe_slot]
  omega

/-- The slot of a sum sees only the slot of a summand. -/
theorem slot_add (i i' : ℤ) : slot p ((slot p i : ℕ) + i') = slot p (i + i') := by
  rw [slot_eq_slot_iff, coe_slot, Int.emod_add_emod]

/-- After a turn the line `j` goes on as the line `j + q`. -/
def linePerm : Equiv.Perm (Fin p) where
  toFun j := slot p ((j : ℕ) + q)
  invFun j := slot p ((j : ℕ) + -q)
  left_inv j := by simp [slot_add, slot_coe]
  right_inv j := by simp [slot_add, slot_coe]

/-- The angle of the line `j`. -/
def lineY (j : Fin p) (θ : ℝ) : ℝ := ((q : ℝ) * θ + 2 * Real.pi * (j : ℕ)) / p

/-- The turns of a slot. -/
theorem linePerm_zpow (t : ℤ) (i : ℤ) : (linePerm p q ^ t) (slot p i) = slot p (i + t * q) := by
  induction t using Int.induction_on generalizing i with
  | zero => simp
  | succ t ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, show linePerm p q (slot p i) = slot p (i + q) from
      slot_add p i q, ih]
    ring_nf
  | pred t ih =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, show (linePerm p q)⁻¹ (slot p i) = slot p (i + -q) by
      show slot p ((slot p i : ℕ) + -q) = _
      rw [slot_add], ih]
    ring_nf

/-- The angle of the line of an integer, as a point of the circle. -/
theorem exp_lineY_slot (i : ℤ) (θ : ℝ) :
    Circle.exp (lineY p q (slot p i) θ) =
      Circle.exp (((q : ℝ) * θ + 2 * Real.pi * i) / p) := by
  refine Circle.exp_eq_exp.2 ⟨-(i / p), ?_⟩
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have h : (((slot p i : ℕ) : ℤ) : ℝ) = ((i - p * (i / p) : ℤ) : ℝ) := by
    rw [coe_slot, Int.emod_def]
  push_cast at h ⊢
  rw [lineY, h]
  field_simp
  ring

/-- The windings of the lines. -/
theorem lineY_add_two_pi (j : Fin p) (θ : ℝ) :
    lineY p q j (θ + 2 * Real.pi) =
      lineY p q (linePerm p q j) θ + 2 * Real.pi * (((j : ℕ) + q) / (p : ℤ) : ℤ) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have h : (((linePerm p q j : ℕ) : ℤ) : ℝ) =
      (((j : ℕ) + q - p * (((j : ℕ) + q) / (p : ℤ)) : ℤ) : ℝ) := by
    rw [linePerm, Equiv.coe_fn_mk, coe_slot, Int.emod_def]
  push_cast at h ⊢
  rw [lineY, lineY, h]
  field_simp
  ring

/-- Lines at distance less than their gap are one line. -/
theorem eq_of_exp_lineY {j j' : Fin p} {θ τ : ℝ} (hτ : |τ| * p ≤ 1)
    (he : Circle.exp (lineY p q j θ + τ) = Circle.exp (lineY p q j' θ)) : j = j' := by
  obtain ⟨l, hl⟩ := Circle.exp_eq_exp.1 he
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have h : 2 * Real.pi * (((j : ℕ) - (j' : ℕ) - l * p : ℤ) : ℝ) = -(τ * p) := by
    simp only [lineY] at hl
    field_simp at hl
    push_cast
    linarith
  have hlt : |(((j : ℕ) - (j' : ℕ) - l * p : ℤ) : ℝ)| < 1 := by
    have h' := congrArg abs h
    rw [abs_neg, abs_mul τ, abs_of_pos hp, abs_mul, abs_of_pos Real.two_pi_pos] at h'
    nlinarith [Real.two_le_pi, abs_nonneg (((j : ℕ) - (j' : ℕ) - l * p : ℤ) : ℝ)]
  rw [← Int.cast_abs] at hlt
  have h0 := Int.abs_lt_one_iff.1 (show |((j : ℕ) : ℤ) - (j' : ℕ) - l * p| <
      1 by exact_mod_cast hlt)
  have hmod : ((j : ℕ) : ℤ) % p = ((j' : ℕ) : ℤ) % p := by
    rw [show ((j : ℕ) : ℤ) = (j' : ℕ) + l * p by linarith, Int.add_mul_emod_self_right]
  rw [← slot_coe p j, ← slot_coe p j', slot_eq_slot_iff]
  exact hmod

/-- **The lines** form a loop at any constant height. -/
theorem isLoop_line (c : ℝ) : IsLoop (linePerm p q) (lineY p q) fun _ _ => c where
  contDiff_y j := ((contDiff_const.mul contDiff_id).add contDiff_const).div_const _
  contDiff_h _ := contDiff_const
  inj θ j j' he _ := eq_of_exp_lineY p q (τ := 0) (θ := θ) (by simp) (by simpa using he)
  shift_y j θ := by
    rw [lineY_add_two_pi, Circle.exp_add, mul_comm (2 * Real.pi), Circle.exp_int_mul_two_pi,
      mul_one]
  shift_h _ _ := rfl

variable {p q} {R : Type*} [CommRing R] {a z δ : R}

/-- **A matrix takes the first axis to a line**: the one whose direction is its first column. -/
theorem mappingClassMap_element_axis (γ : Matrix.SpecialLinearGroup (Fin 2) ℤ)
    (hp : γ 0 0 = p) (hq : γ 1 0 = q) (c : ℝ) :
    TorusAlgebra.mappingClassMap a z δ γ (element a z δ (isLoop_line 1 0 c)) =
      element a z δ (isLoop_line p q c) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hdetZ : (p : ℤ) * γ 1 1 - q * γ 0 1 = 1 := by
    have h : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = (1 : ℤ) := by
      rw [← Matrix.det_fin_two]; exact γ.det_coe
    rw [← hp, ← hq]; linarith
  have hdet : (p : ℝ) * (γ 1 1 : ℤ) - (q : ℝ) * (γ 0 1 : ℤ) = 1 := by exact_mod_cast hdetZ
  have hf₁ : IsBase (linePerm 1 0) fun _ : Fin 1 => (0 : Fin 1) := fun k =>
    ⟨0, ⟨0, Subsingleton.elim _ _⟩, fun c _ => Subsingleton.elim _ _⟩
  have hcyc : ∀ i : ℤ, (linePerm p q ^ (-(i * γ 0 1))) (slot p 0) = slot p i := by
    intro i
    rw [linePerm_zpow, slot_eq_slot_iff]
    rw [show 0 + -(i * γ 0 1) * q = i + (-(i * γ 1 1)) * p by
      linear_combination i * hdetZ, Int.add_mul_emod_self_right]
  have hf : IsBase (linePerm p q) fun _ : Fin 1 => slot p 0 := fun k =>
    ⟨0, ⟨_, (hcyc (k : ℕ)).trans (slot_coe p k)⟩, fun c _ => Subsingleton.elim _ _⟩
  have hper : Function.minimalPeriod (linePerm p q) (slot p 0) = p := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine Function.IsPeriodicPt.minimalPeriod_dvd ?_
      show (⇑(linePerm p q))^[p] _ = _
      rw [← Equiv.Perm.coe_pow, ← zpow_natCast, linePerm_zpow, slot_eq_slot_iff, zero_add,
        Int.mul_emod_right, Int.zero_emod]
    · have e := pow_period (linePerm p q) (slot p 0)
      rw [linePerm_zpow, slot_eq_slot_iff, zero_add, Int.zero_emod] at e
      have hco : IsCoprime (p : ℤ) q := ⟨γ 1 1, -γ 0 1, by linarith⟩
      exact_mod_cast hco.dvd_of_dvd_mul_right (Int.dvd_of_emod_eq_zero e)
  have hε₁ : IsWidth (lineY 1 0) (fun _ _ => c) (1 / 2) :=
    ⟨by norm_num, by norm_num, fun _ _ _ _ _ _ _ => Subsingleton.elim _ _⟩
  have hsep : ∀ j j' θ τ, |τ| ≤ 2 * (1 / (2 * p) : ℝ) →
      Circle.exp (lineY p q j θ + τ) = Circle.exp (lineY p q j' θ) → j = j' := fun j j' θ τ hτ => by
    refine eq_of_exp_lineY p q ?_
    refine (mul_le_mul_of_nonneg_right hτ hp0.le).trans_eq ?_
    field_simp
  have hε : IsWidth (lineY p q) (fun _ _ => c) (1 / (2 * p)) := by
    refine ⟨by positivity, ?_, fun θ j j' τ _ => hsep j j' θ τ⟩
    rw [div_lt_one (by positivity)]
    have : (1 : ℝ) ≤ p := by exact_mod_cast NeZero.pos p
    linarith
  have hT : ∀ u ∈ Icc (0 : ℝ) 1, IsTilt (linePerm p q) (lineY p q) (fun _ _ => c)
      (fun _ _ => u * ((γ 0 1 : ℤ) * (1 / 2))) (1 / (2 * p)) := fun u _ =>
    { pos := hε.1
      lt_one := hε.2.1
      loop := isLoop_line p q c
      contDiff_s := fun _ => contDiff_const
      deriv_lt := fun _ _ => by simp
      shift_s := fun _ _ => rfl
      sep := fun j j' θ θ' t t' ht ht' _ he _ => by
        refine hsep j j' (θ + u * ((γ 0 1 : ℤ) * (1 / 2)) * t)
          (1 / (2 * p) * t - 1 / (2 * p) * t') ?_ ?_
        · rw [← mul_sub, abs_mul, abs_of_pos hε.1]
          refine (mul_le_mul_of_nonneg_left ?_ hε.1.le).trans_eq (mul_comm _ _)
          rw [abs_le] at ht ht' ⊢
          constructor <;> linarith
        · rw [← add_sub_assoc, Circle.exp_sub, he, ← Circle.exp_sub, add_sub_cancel_right] }
  rw [← mk_eq_element (isLoop_line 1 0 c) (mk_eq_loopClass _ hε₁ hf₁),
    TorusAlgebra.map_thickMatrix_mk]
  refine mk_eq_element _ (Eq.trans ?_ (mk_tilted_eq hT (fun _ => contDiff_const) (isLoop_line p q c)
    hε hf))
  refine OrientedLinkClass.mk_eq_of_reindex _ _ (Equiv.refl _) fun i => ?_
  funext x
  simp only [tilted, tiltPoint, band, angle, TorusPlacement.thickMatrix, hper, hp, hq,
    Function.minimalPeriod_id, show linePerm 1 0 = 1 from Subsingleton.elim _ _,
    Equiv.Perm.coe_one, ← Circle.exp_intCast_mul, ← Circle.exp_add, lineY]
  refine Prod.ext (Prod.ext (congrArg Circle.exp ?_) (congrArg Circle.exp ?_)) rfl
  · simp; ring
  · simp [show ((slot p 0 : ℕ) : ℝ) = 0 by exact_mod_cast (coe_slot p 0).trans (Int.zero_emod _)]
    field_simp
    linear_combination x.2 * hdet

end Homfly.TorusLoop
