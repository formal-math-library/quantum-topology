/-
Extension of functions from the cross to the sheet.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Sheet

/-!
# Extension from the cross to the sheet

A function on the cross on which the translations by the units of the plane act by two commuting
linear maps has exactly one extension to the sheet with this property.

## Main definitions

* `FurtherProofs.PropertyP.sheetExtension a b f`: the extension.

## Main results

* `FurtherProofs.PropertyP.sheetExtension_eq`: it extends the function.
* `FurtherProofs.PropertyP.eventually_sheetExtension_eq`: it is a translate near every point.
* `FurtherProofs.PropertyP.contDiffOn_sheetExtension`: it is smooth.
-/

open scoped ContDiff Topology
open Set Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-- A map for which the translation by `τ` is a permutation `σ` of the values. -/
theorem apply_add_zsmul {X : Type*} {f : ℝ × ℂ → X} {σ : Equiv.Perm X} {W : Set (ℝ × ℂ)}
    {τ : ℝ × ℂ} (hW : ∀ x, x + τ ∈ W ↔ x ∈ W) (h : ∀ x ∈ W, f (x + τ) = σ (f x)) (k : ℤ)
    {x : ℝ × ℂ} (hx : x ∈ W) : f (x + k • τ) = (σ ^ k) (f x) := by
  induction k generalizing x with
  | zero => rw [zero_zsmul, add_zero, zpow_zero, Equiv.Perm.one_apply]
  | succ k ih =>
    rw [add_zsmul, one_zsmul, add_comm _ τ, ← add_assoc, ih ((hW x).2 hx), h x hx, zpow_add_one,
      Equiv.Perm.mul_apply]
  | pred k ih =>
    have hx' : x - τ ∈ W := (hW _).1 (by rwa [sub_add_cancel])
    have h1 := h _ hx'
    rw [sub_add_cancel] at h1
    rw [sub_zsmul, one_zsmul, add_comm _ (-τ), ← add_assoc, ← sub_eq_add_neg, ih hx', zpow_sub_one,
      h1, Equiv.Perm.mul_apply]
    exact congrArg (σ ^ (-(k : ℤ))) (σ.symm_apply_apply _).symm

/-- A map on the sheet for which the translations by the units are permutations of the values. -/
theorem apply_add_latticeVector {X : Type*} {f : ℝ × ℂ → X} {σ : Fin 3 → Equiv.Perm X}
    (h0 : ∀ x ∈ sheet, f (x + (1, 0)) = σ 0 (f x)) (h1 : ∀ x ∈ sheet, f (x + (0, 1)) = σ 1 (f x))
    (h2 : ∀ x ∈ sheet, f (x + (0, I)) = σ 2 (f x)) {x : ℝ × ℂ} (hx : x ∈ sheet) (m n k : ℤ) :
    f (x + latticeVector m n k) = (σ 0 ^ m * (σ 1 ^ n * σ 2 ^ k)) (f x) := by
  have h3 : x + k • ((0 : ℝ), I) ∈ sheet := by
    simpa [latticeVector_eq] using (add_latticeVector_mem_sheet_iff 0 0 k).2 hx
  have h4 : x + k • ((0 : ℝ), I) + n • ((0 : ℝ), (1 : ℂ)) ∈ sheet := by
    simpa [latticeVector_eq] using (add_latticeVector_mem_sheet_iff 0 n 0).2 h3
  have h5 : x + latticeVector m n k = x + k • ((0 : ℝ), I) + n • ((0 : ℝ), (1 : ℂ)) +
      m • ((1 : ℝ), (0 : ℂ)) := by
    rw [latticeVector_eq]
    abel
  rw [h5, apply_add_zsmul (fun _ => add_time_mem_sheet) h0 m h4,
    apply_add_zsmul (fun _ => add_one_mem_sheet) h1 n h3,
    apply_add_zsmul (fun _ => add_I_mem_sheet) h2 k hx]
  rfl

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Linear equivalences as permutations. -/
def equivPerm : (V ≃L[ℝ] V) →* Equiv.Perm V where
  toFun a := a.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

theorem linear_add_zsmul {f : ℝ × ℂ → V} {a : V ≃L[ℝ] V} {W : Set (ℝ × ℂ)} {τ : ℝ × ℂ}
    (hW : ∀ x, x + τ ∈ W ↔ x ∈ W) (h : ∀ x ∈ W, f (x + τ) = a (f x)) (k : ℤ) {x : ℝ × ℂ}
    (hx : x ∈ W) : f (x + k • τ) = (a ^ k) (f x) :=
  (apply_add_zsmul (σ := equivPerm a) hW h k hx).trans (by rw [← map_zpow]; rfl)

variable (a b : V ≃L[ℝ] V) (f : ℝ × ℂ → V)

/-- The extension of the function `f` on the cross to the sheet, on which the translations by `1`
and `I` act by `a` and `b`. -/
def sheetExtension (x : ℝ × ℂ) : V :=
  (a ^ ⌊x.2.re⌋ * b ^ ⌊x.2.im⌋) (f (x - latticeVector 0 ⌊x.2.re⌋ ⌊x.2.im⌋))

variable {a b f}

/-- The translations of the extension. -/
theorem sheetExtension_add (hab : Commute a b) (x : ℝ × ℂ) (n k : ℤ) :
    sheetExtension a b f (x + latticeVector 0 n k) = (a ^ n * b ^ k) (sheetExtension a b f x) := by
  have h1 : x + latticeVector 0 n k - latticeVector 0 (⌊x.2.re⌋ + n) (⌊x.2.im⌋ + k) =
      x - latticeVector 0 ⌊x.2.re⌋ ⌊x.2.im⌋ := by
    have h := latticeVector_add 0 ⌊x.2.re⌋ ⌊x.2.im⌋ 0 n k
    rw [add_zero] at h
    rw [h]
    abel
  have h2 : a ^ (⌊x.2.re⌋ + n) * b ^ (⌊x.2.im⌋ + k) =
      a ^ n * b ^ k * (a ^ ⌊x.2.re⌋ * b ^ ⌊x.2.im⌋) := by
    rw [add_comm, add_comm ⌊x.2.im⌋, zpow_add, zpow_add, (hab.zpow_zpow _ _).mul_mul_mul_comm]
  have h3 : (x + latticeVector 0 n k).2.re = x.2.re + n := by simp [latticeVector]
  have h4 : (x + latticeVector 0 n k).2.im = x.2.im + k := by simp [latticeVector]
  rw [sheetExtension, h3, h4, Int.floor_add_intCast, Int.floor_add_intCast, h1, h2]
  rfl

/-- **The extension extends the function.** -/
theorem sheetExtension_eq (h1 : ∀ x ∈ horizontal, f (x + (0, 1)) = a (f x))
    (h2 : ∀ x ∈ vertical, f (x + (0, I)) = b (f x)) {x : ℝ × ℂ} (hx : x ∈ cross) :
    sheetExtension a b f x = f x := by
  rcases hx with hx | hx
  · have h3 : ⌊x.2.im⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h4 : x = x - latticeVector 0 ⌊x.2.re⌋ 0 + ⌊x.2.re⌋ • ((0 : ℝ), (1 : ℂ)) := by
      rw [latticeVector_eq, zero_zsmul, zero_zsmul, zero_add, add_zero, sub_add_cancel]
    conv_rhs => rw [h4]
    rw [linear_add_zsmul (W := horizontal) (a := a) (fun x => by simp [horizontal]) h1
      ⌊x.2.re⌋ (by simpa [horizontal, latticeVector] using hx), sheetExtension, h3, zpow_zero,
      mul_one]
  · have h3 : ⌊x.2.re⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h4 : x = x - latticeVector 0 0 ⌊x.2.im⌋ + ⌊x.2.im⌋ • ((0 : ℝ), I) := by
      rw [latticeVector_eq, zero_zsmul, zero_zsmul, zero_add, zero_add, sub_add_cancel]
    conv_rhs => rw [h4]
    rw [linear_add_zsmul (W := vertical) (a := b) (fun x => by simp [vertical]) h2
      ⌊x.2.im⌋ (by simpa [vertical, latticeVector] using hx), sheetExtension, h3, zpow_zero,
      one_mul]

/-- Near every point the extension is a translate of the function. -/
theorem eventually_sheetExtension_eq (hab : Commute a b)
    (h1 : ∀ x ∈ horizontal, f (x + (0, 1)) = a (f x))
    (h2 : ∀ x ∈ vertical, f (x + (0, I)) = b (f x)) {x : ℝ × ℂ} {n k : ℤ}
    (hx : x - latticeVector 0 n k ∈ cross) : ∀ᶠ y in 𝓝 x,
      sheetExtension a b f y = (a ^ n * b ^ k) (f (y - latticeVector 0 n k)) := by
  have h : Continuous fun y : ℝ × ℂ => y - latticeVector 0 n k := continuous_id.sub continuous_const
  filter_upwards [(isOpen_cross.preimage h).mem_nhds hx] with y hy
  rw [← sheetExtension_eq h1 h2 hy, ← sheetExtension_add hab, sub_add_cancel]

/-- **The extension of a smooth function is smooth.** -/
theorem contDiffOn_sheetExtension (hab : Commute a b)
    (h1 : ∀ x ∈ horizontal, f (x + (0, 1)) = a (f x))
    (h2 : ∀ x ∈ vertical, f (x + (0, I)) = b (f x)) (hf : ContDiffOn ℝ ∞ f cross) :
    ContDiffOn ℝ ∞ (sheetExtension a b f) sheet := fun x hx => by
  have hx' := sub_latticeVector_mem_cross hx
  refine ContDiffAt.contDiffWithinAt (ContDiffAt.congr_of_eventuallyEq ?_
    (eventually_sheetExtension_eq hab h1 h2 hx'))
  exact (ContinuousLinearEquiv.contDiff _).contDiffAt.comp x
    ((hf.contDiffAt (isOpen_cross.mem_nhds hx')).comp x (contDiff_id.sub contDiff_const).contDiffAt)

end FurtherProofs.PropertyP
