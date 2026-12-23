/-
Maps of the plane that change only the angle, and the quarters of the plane in polar coordinates.
-/
import Canon.Lemmas.FloerAnalysis.NICE.CellsDarts
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Angle maps

A function of the angle that commutes with a full turn gives a map of the plane that keeps the
norm.  Four directions in counterclockwise order are the images of the axes under such a map.

## Main definitions

* `FloerTheory.BorderedUniqueness.NiceCode.coneMap`: the map of the plane.
* `FloerTheory.BorderedUniqueness.NiceCode.coneHomeomorph`: it for an invertible function.

## Main results

* `FloerTheory.BorderedUniqueness.NiceCode.exists_angleMap`: prescribed values at the quarter turns.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis.Cells
open scoped Real ComplexConjugate

noncomputable section

namespace FloerTheory.BorderedUniqueness.NiceCode

/-- The point at the radius `r` and the angle `φ`. -/
def polar (r φ : ℝ) : ℂ := (r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)

theorem norm_polar {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) : ‖polar r φ‖ = r := by
  simp [polar, Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hr]

/-- Whole turns do not change the point. -/
theorem polar_add_int (r φ : ℝ) (k : ℤ) : polar r (φ + k * (2 * π)) = polar r φ := by
  rw [polar, polar]
  congr 1
  push_cast
  rw [add_mul, Complex.exp_add,
    show (k : ℂ) * (2 * π) * Complex.I = k * (2 * π * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem polar_norm_arg (z : ℂ) : polar ‖z‖ z.arg = z := Complex.norm_mul_exp_arg_mul_I z

/-- Polar coordinates with positive radius are determined up to whole turns. -/
theorem polar_eq_iff {r r' φ φ' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    polar r φ = polar r' φ' ↔ r = r' ∧ ∃ k : ℤ, φ = φ' + k * (2 * π) := by
  refine ⟨fun h => ?_, fun ⟨h1, k, h2⟩ => by rw [h1, h2, polar_add_int]⟩
  have hrr : r = r' := by rw [← norm_polar hr.le φ, h, norm_polar hr'.le]
  subst hrr
  have h1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr.ne') h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨rfl, k, ?_⟩
  have h2 := congrArg Complex.im hk
  simpa using h2

/-! ### Functions of the angle -/

/-- The function commutes with a full turn. -/
def IsTurnEquivariant (F : ℝ → ℝ) : Prop := ∀ x, F (x + 2 * π) = F x + 2 * π

theorem IsTurnEquivariant.add_int {F : ℝ → ℝ} (hF : IsTurnEquivariant F) (x : ℝ) (k : ℤ) :
    F (x + k * (2 * π)) = F x + k * (2 * π) := by
  have h : Function.Periodic (fun y => F y - y) (2 * π) := fun y => by
    simp only [hF y]; ring
  have h' : F (x + k * (2 * π)) - (x + k * (2 * π)) = F x - x := h.int_mul k x
  linarith

/-- The map of the plane that keeps the norm and changes the angle by `F`. -/
def coneMap (F : ℝ → ℝ) (z : ℂ) : ℂ := polar ‖z‖ (F z.arg)

theorem norm_coneMap (F : ℝ → ℝ) (z : ℂ) : ‖coneMap F z‖ = ‖z‖ := norm_polar (norm_nonneg z) _

/-- The map in polar coordinates. -/
theorem coneMap_polar {F : ℝ → ℝ} (hF : IsTurnEquivariant F) {r : ℝ} (hr : 0 ≤ r) (φ : ℝ) :
    coneMap F (polar r φ) = polar r (F φ) := by
  rw [coneMap, norm_polar hr]
  rcases hr.eq_or_lt with rfl | hr'
  · simp [polar]
  have h := polar_norm_arg (polar r φ)
  rw [norm_polar hr] at h
  obtain ⟨k, hk⟩ := ((polar_eq_iff hr' hr').1 h).2
  rw [hk, hF.add_int, polar_add_int]

/-- A family of functions of the angle gives a continuous family of maps. -/
theorem continuous_coneMap {F : ℝ → ℝ → ℝ} (hc : Continuous (Function.uncurry F))
    (hF : ∀ t, IsTurnEquivariant (F t)) :
    Continuous fun p : ℝ × ℂ => coneMap (F p.1) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, z₀⟩
  rcases eq_or_ne z₀ 0 with rfl | hz
  · rw [ContinuousAt, show coneMap (F t₀) 0 = 0 by simp [coneMap, polar],
      tendsto_zero_iff_norm_tendsto_zero]
    simp only [norm_coneMap]
    exact (continuous_snd.norm : Continuous fun p : ℝ × ℂ => ‖p.2‖).tendsto' (t₀, 0) 0 norm_zero
  set φ : ℝ × ℂ → ℝ := fun p => z₀.arg + (p.2 / z₀).arg with hφdef
  have hdiv : ContinuousAt (fun p : ℝ × ℂ => p.2 / z₀) (t₀, z₀) := by fun_prop
  have hφ : ContinuousAt φ (t₀, z₀) :=
    continuousAt_const.add (ContinuousAt.comp (g := Complex.arg) (f := fun p : ℝ × ℂ => p.2 / z₀)
      (Complex.continuousAt_arg (by simp [div_self hz])) hdiv)
  have heq : ∀ p : ℝ × ℂ, coneMap (F p.1) p.2 = polar ‖p.2‖ (F p.1 (φ p)) := by
    intro p
    have h1 : polar ‖p.2‖ (φ p) = p.2 := by
      have h2 := polar_norm_arg (p.2 / z₀)
      have h3 := polar_norm_arg z₀
      simp only [polar, hφdef, Complex.ofReal_add, add_mul, Complex.exp_add] at h2 h3 ⊢
      calc (‖p.2‖ : ℂ) * (Complex.exp (↑z₀.arg * Complex.I) *
            Complex.exp (↑(p.2 / z₀).arg * Complex.I))
          = ((‖z₀‖ : ℂ) * Complex.exp (↑z₀.arg * Complex.I)) *
              ((‖p.2 / z₀‖ : ℂ) * Complex.exp (↑(p.2 / z₀).arg * Complex.I)) := by
            have hn : (‖p.2‖ : ℂ) = (‖z₀‖ : ℂ) * (‖p.2 / z₀‖ : ℂ) := by
              rw [← Complex.ofReal_mul, ← norm_mul, mul_div_cancel₀ _ hz]
            rw [hn]; ring
        _ = p.2 := by rw [h2, h3, mul_div_cancel₀ _ hz]
    conv_lhs => rw [← h1]
    exact coneMap_polar (hF _) (norm_nonneg _) _
  refine (funext heq).symm ▸ ?_
  have h4 : ContinuousAt (fun p : ℝ × ℂ => F p.1 (φ p)) (t₀, z₀) :=
    hc.continuousAt.comp (f := fun p : ℝ × ℂ => (p.1, φ p)) (continuousAt_fst.prodMk hφ)
  unfold polar
  fun_prop

/-- An increasing function of the angle gives an injective map. -/
theorem coneMap_injective {F : ℝ → ℝ} (hm : StrictMono F) (hF : IsTurnEquivariant F) :
    Function.Injective (coneMap F) := by
  intro z w h
  have hn : ‖z‖ = ‖w‖ := by rw [← norm_coneMap F z, h, norm_coneMap]
  rcases eq_or_ne z 0 with rfl | hz
  · exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
  have hzn := norm_pos_iff.2 hz
  obtain ⟨k, hk⟩ := ((polar_eq_iff hzn (hn ▸ hzn)).1 h).2
  rw [← hF.add_int] at hk
  rw [← polar_norm_arg z, hm.injective hk, hn, polar_add_int, polar_norm_arg]

/-- The inverse of an equivariant bijection is equivariant. -/
theorem IsTurnEquivariant.symm {Ψ : ℝ ≃ₜ ℝ} (hΨ : IsTurnEquivariant Ψ) :
    IsTurnEquivariant Ψ.symm := fun x => Ψ.injective <| by
  rw [hΨ, Ψ.apply_symm_apply, Ψ.apply_symm_apply]

/-- The homeomorphism of the plane of an invertible function of the angle. -/
def coneHomeomorph (Ψ : ℝ ≃ₜ ℝ) (hΨ : IsTurnEquivariant Ψ) : ℂ ≃ₜ ℂ where
  toFun := coneMap Ψ
  invFun := coneMap Ψ.symm
  left_inv z := by
    conv_lhs => rw [← polar_norm_arg z, coneMap_polar hΨ (norm_nonneg z),
      coneMap_polar hΨ.symm (norm_nonneg z), Ψ.symm_apply_apply, polar_norm_arg]
  right_inv z := by
    conv_lhs => rw [← polar_norm_arg z, coneMap_polar hΨ.symm (norm_nonneg z),
      coneMap_polar hΨ (norm_nonneg z), Ψ.apply_symm_apply, polar_norm_arg]
  continuous_toFun :=
    (continuous_coneMap (F := fun _ => (Ψ : ℝ → ℝ)) (Ψ.continuous.comp continuous_snd)
      fun _ => hΨ).comp
      (f := fun z : ℂ => ((0 : ℝ), z)) (by fun_prop)
  continuous_invFun :=
    (continuous_coneMap (F := fun _ => (Ψ.symm : ℝ → ℝ)) (Ψ.symm.continuous.comp continuous_snd)
      fun _ => hΨ.symm).comp
      (f := fun z : ℂ => ((0 : ℝ), z)) (by fun_prop)

/-- Four increasing values within a turn are taken at the quarter turns by an increasing
equivariant homeomorphism. -/
theorem exists_angleMap {β : ℕ → ℝ} (hβ : ∀ i < 4, β i < β (i + 1))
    (h4 : β 4 = β 0 + 2 * π) :
    ∃ Ψ : ℝ ≃ₜ ℝ, StrictMono Ψ ∧ IsTurnEquivariant Ψ ∧
      ∀ i : ℕ, i ≤ 4 → Ψ ((i : ℝ) * (π / 2)) = β i := by
  set c : ℝ → ℝ := fun x => max 0 (min 1 x) with hc
  set f : ℝ → ℝ := fun y => β 0 + ∑ i ∈ Finset.range 4, (β (i + 1) - β i) * c (4 * y - i)
  have hfc : Continuous f := by simp only [f, hc]; fun_prop
  have hmono : Monotone c := fun x y h => max_le_max le_rfl (min_le_min le_rfl h)
  have hval : ∀ i : ℕ, i ≤ 4 → f ((i : ℝ) / 4) = β i := by
    intro i hi
    simp only [f, Finset.sum_range_succ, Finset.sum_range_zero, hc]
    interval_cases i <;> norm_num
  have hlt : ∀ x y, 0 ≤ x → x < y → y ≤ 1 → f x < f y := by
    intro x y hx hxy hy
    refine add_lt_add_right (Finset.sum_lt_sum (fun i hi => mul_le_mul_of_nonneg_left
      (hmono (by linarith)) (sub_nonneg.2 (hβ i (Finset.mem_range.1 hi)).le)) ?_) _
    set i := ⌊4 * x⌋₊
    have hi1 : (i : ℝ) ≤ 4 * x := Nat.floor_le (by linarith)
    have hi2 : 4 * x < i + 1 := Nat.lt_floor_add_one _
    have hi : i < 4 := by
      by_contra h
      have : (4 : ℝ) ≤ i := by exact_mod_cast not_lt.1 h
      linarith
    refine ⟨i, Finset.mem_range.2 hi,
      mul_lt_mul_of_pos_left ?_ (sub_pos.2 (hβ i hi))⟩
    simp only [hc]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]
    exact lt_max_of_lt_right (lt_min (by linarith) (by linarith))
  have h0 : f 0 = β 0 := by simpa using hval 0 (Nat.zero_le 4)
  have h1 : f 1 = β 0 + 2 * π := by rw [← h4]; simpa using hval 4 le_rfl
  set F : ℝ → ℝ := fun x => ⌊x / (2 * π)⌋ * (2 * π) + f (Int.fract (x / (2 * π))) with hF
  have hFc : Continuous F := by
    have h : Continuous fun y : ℝ => f (Int.fract y) - Int.fract y * (2 * π) :=
      ContinuousOn.comp_fract'' (f := fun u => f u - u * (2 * π)) (by fun_prop) (by linarith)
    have heq : F = fun x => x + (f (Int.fract (x / (2 * π))) -
        Int.fract (x / (2 * π)) * (2 * π)) := by
      funext x
      have e : (⌊x / (2 * π)⌋ : ℝ) * (2 * π) + Int.fract (x / (2 * π)) * (2 * π) = x := by
        rw [← add_mul, Int.floor_add_fract, div_mul_cancel₀ _ Real.two_pi_pos.ne']
      simp only [hF]
      linarith
    rw [heq]
    exact continuous_id.add (h.comp (by fun_prop))
  have hFe : IsTurnEquivariant F := fun x => by
    simp only [hF, show (x + 2 * π) / (2 * π) = x / (2 * π) + 1 by field_simp,
      Int.floor_add_one, Int.fract_add_one, Int.cast_add, Int.cast_one]
    ring
  have hFm : StrictMono F := by
    intro x y hxy
    have hd : x / (2 * π) < y / (2 * π) := div_lt_div_of_pos_right hxy Real.two_pi_pos
    simp only [hF]
    rcases (Int.floor_mono hd.le).eq_or_lt with he | he
    · rw [he]
      have hx := Int.floor_add_fract (x / (2 * π))
      have hy := Int.floor_add_fract (y / (2 * π))
      rw [he] at hx
      linarith [hlt _ _ (Int.fract_nonneg (x / (2 * π))) (show Int.fract (x / (2 * π)) <
        Int.fract (y / (2 * π)) by linarith) (Int.fract_lt_one _).le]
    · have he' : (⌊x / (2 * π)⌋ : ℝ) + 1 ≤ ⌊y / (2 * π)⌋ := by exact_mod_cast he
      have hfy : f 0 ≤ f (Int.fract (y / (2 * π))) := by
        rcases (Int.fract_nonneg (y / (2 * π))).eq_or_lt with h | h
        · rw [← h]
        · exact (hlt _ _ le_rfl h (Int.fract_lt_one _).le).le
      have hfx := hlt _ 1 (Int.fract_nonneg (x / (2 * π))) (Int.fract_lt_one _) le_rfl
      nlinarith [Real.pi_pos]
  have hFs : Function.Surjective F := by
    intro y
    set n : ℤ := ⌊(y - F 0) / (2 * π)⌋
    have hn1 := Int.floor_le ((y - F 0) / (2 * π))
    have hn2 := Int.lt_floor_add_one ((y - F 0) / (2 * π))
    rw [le_div_iff₀ Real.two_pi_pos] at hn1
    rw [div_lt_iff₀ Real.two_pi_pos] at hn2
    have hg0 := hFe.add_int 0 n
    have hg1 := hFe.add_int 0 (n + 1)
    push_cast at hg1
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (show (0 : ℝ) + n * (2 * π) ≤
      0 + ((n : ℝ) + 1) * (2 * π) by nlinarith [Real.pi_pos]) hFc.continuousOn
      (show y ∈ Icc (F (0 + n * (2 * π))) (F (0 + ((n : ℝ) + 1) * (2 * π))) by
        rw [hg0, hg1]; constructor <;> linarith)
    exact ⟨x, hx⟩
  refine ⟨(hFm.orderIsoOfSurjective F hFs).toHomeomorph, hFm, hFe, fun i hi => ?_⟩
  show F _ = _
  rcases hi.eq_or_lt with rfl | hi'
  · have := hFe 0
    rw [zero_add] at this
    rw [show ((4 : ℕ) : ℝ) * (π / 2) = 2 * π by push_cast; ring, this, h4]
    simp [hF, h0]
  · have e : (i : ℝ) * (π / 2) / (2 * π) = i / 4 := by field_simp; ring
    have hi4 : (i : ℝ) < 4 := by exact_mod_cast hi'
    have hI : (i : ℝ) / 4 ∈ Ico (0 : ℝ) 1 := ⟨by positivity, by linarith⟩
    simp only [hF, e, Int.fract_eq_self.2 ⟨hI.1, hI.2⟩, Int.floor_eq_zero_iff.2 hI]
    simp [hval i hi]

/-! ### Quarters in polar coordinates -/

/-- The axis directions are the quarter turns. -/
theorem dir_eq_polar (i : ℤ) : dir (i : ZMod 4) = polar 1 (i * (π / 2)) := by
  obtain ⟨k, hk⟩ : ∃ k : ℤ, i = ((i : ZMod 4).val : ℤ) + 4 * k :=
    ⟨i / 4, by rw [ZMod.val_intCast]; omega⟩
  have e : ((i : ℝ) * (π / 2)) =
      (((i : ZMod 4).val : ℕ) : ℝ) * (π / 2) + k * (2 * π) := by
    conv_lhs => rw [hk]
    push_cast
    ring
  rw [e, polar_add_int, dir, polar, Complex.ofReal_one, one_mul]
  push_cast
  rw [mul_assoc, Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]

/-- A point between two quarter turns is in their quarter. -/
theorem polar_mem_sector {i : ℤ} {r φ : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hφ : φ ∈ Ioo (i * (π / 2)) ((i + 1) * (π / 2))) : polar r φ ∈ sector (i : ZMod 4) := by
  have h : conj (dir (i : ZMod 4)) * polar r φ = polar r (φ - i * (π / 2)) := by
    rw [dir_eq_polar, polar, polar, polar, Complex.ofReal_one, one_mul, ← Complex.exp_conj,
      mul_left_comm, ← Complex.exp_add]
    simp [map_ofNat]
    left
    congr 1
    ring
  have hc : ∀ a : ℝ, (polar r a).re = r * Real.cos a ∧ (polar r a).im = r * Real.sin a :=
    fun a => by simp [polar, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  refine mem_sector_iff_dir.2
    ⟨mem_ball_zero_iff.2 (by rw [norm_polar hr.1.le]; exact hr.2), ?_, ?_⟩
  all_goals
    rw [h]
    first | rw [(hc _).1] | rw [(hc _).2]
    refine mul_pos hr.1 ?_
  · exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], by linarith [hφ.2]⟩
  · exact Real.sin_pos_of_mem_Ioo ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩

/-- A point of a quarter in polar coordinates. -/
theorem exists_polar_of_mem_sector {i : ℤ} {z : ℂ} (hz : z ∈ sector (i : ZMod 4)) :
    ∃ r ∈ Ioo (0 : ℝ) 1, ∃ φ ∈ Ioo (i * (π / 2)) ((i + 1) * (π / 2)), z = polar r φ := by
  obtain ⟨hb, hre, him⟩ := mem_sector_iff_dir.1 hz
  rw [mem_ball_zero_iff] at hb
  set w := conj (dir (i : ZMod 4)) * z with hw
  have hz0 : z ≠ 0 := fun h => by simp [hw, h] at hre
  have hn : ‖w‖ = ‖z‖ := by rw [hw, norm_mul, Complex.norm_conj]; simp [dir]
  have ha : w.arg ∈ Ioo 0 (π / 2) := by
    refine ⟨?_, ?_⟩
    · rcases (Complex.arg_nonneg_iff.2 him.le).eq_or_lt with h | h
      · exact absurd (Complex.arg_eq_zero_iff.1 h.symm).2 him.ne'
      · exact h
    · have := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre)
      exact (abs_lt.1 this).2
  refine ⟨‖z‖, ⟨norm_pos_iff.2 hz0, hb⟩, i * (π / 2) + w.arg,
    ⟨by linarith [ha.1], by linarith [ha.2]⟩, ?_⟩
  have h1 := polar_norm_arg w
  have h2 : dir (i : ZMod 4) * w = z := by
    rw [hw, ← mul_assoc, mul_comm (dir _), conj_dir_mul_dir, one_mul]
  calc z = polar 1 (i * (π / 2)) * polar ‖w‖ w.arg := by rw [h1, ← dir_eq_polar, h2]
    _ = polar ‖z‖ (i * (π / 2) + w.arg) := by
      simp only [polar, hn, Complex.ofReal_one, one_mul, Complex.ofReal_add, add_mul,
        Complex.exp_add]
      ring

end FloerTheory.BorderedUniqueness.NiceCode
