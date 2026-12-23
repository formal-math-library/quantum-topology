/-
The closing arc of a tangle, turned once around the tangle.
-/
import Canon.FoamCategories.SweepAround
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The closing arc of a tangle

A tangle with two ends lies in a round ball and ends at the two poles; an arc outside the ball, in a
half-plane bounded by the axis through the poles, closes it to a link.  Turning this arc once about
the axis, in front of the tangle and back behind it, is a sweep-around loop.

## Main results

* `FoamCat.isSweepAround_of_turn`: the full turn of a closing arc is a sweep-around loop.
-/

open Set Metric Real
open scoped Manifold RealInnerProductSpace

namespace FoamCat

/-- A point of the plane off the origin has polar coordinates with an angle in `[0, 2π)`. -/
theorem exists_mem_Ico_polar {x y : ℝ} (h : x ^ 2 + y ^ 2 ≠ 0) :
    ∃ β ∈ Ico 0 (2 * π), ∃ ρ > 0, x = ρ * cos β ∧ y = ρ * sin β := by
  have hz : (⟨x, y⟩ : ℂ) ≠ 0 := fun hz => h (by
    rw [show x = 0 from congrArg Complex.re hz, show y = 0 from congrArg Complex.im hz]
    norm_num)
  refine ⟨toIcoMod two_pi_pos 0 (Complex.arg ⟨x, y⟩), by
    simpa using toIcoMod_mem_Ico two_pi_pos 0 (Complex.arg ⟨x, y⟩), ‖(⟨x, y⟩ : ℂ)‖,
    norm_pos_iff.2 hz, ?_, ?_⟩
  · rw [toIcoMod, zsmul_eq_mul, cos_sub_int_mul_two_pi, Complex.norm_mul_cos_arg]
  · rw [toIcoMod, zsmul_eq_mul, sin_sub_int_mul_two_pi, Complex.norm_mul_sin_arg]

/-- A point has the projection `u` if and only if it lies on the ray from the centre through `u`. -/
theorem radialPoint_eq_iff {c x u : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hR : 0 < R)
    (hx : R < dist x c) (hu : u ∈ sphere c R) :
    radialPoint c R x = u ↔ ∃ l > (0 : ℝ), x - c = l • (u - c) := by
  have hd := hR.trans hx
  rw [radialPoint, add_comm, ← eq_sub_iff_add_eq]
  constructor
  · intro h
    refine ⟨dist x c / R, div_pos hd hR, ?_⟩
    rw [← h, smul_smul, div_mul_div_cancel₀ hR.ne', div_self hd.ne', one_smul]
  · rintro ⟨l, hl, h⟩
    rw [dist_eq_norm, h, norm_smul, ← dist_eq_norm, mem_sphere.1 hu, norm_of_nonneg hl.le,
      smul_smul, div_mul_cancel_right₀ hR.ne', inv_mul_cancel₀ hl.ne', one_smul]

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {f : Knot.Link.Isotopy L L}

/-- **The closing arc of a tangle, turned once around it, is a sweep-around loop.**  Let the points
of a link outside a closed ball about `c` form an arc in a half-plane bounded by an axis through
`c`, which runs from pole to pole and meets every ray of the half-plane once.  A loop that turns
this arc once about the axis and fixes the rest of the link sweeps around the ball. -/
theorem isSweepAround_of_turn (B : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)))
    {c : EuclideanSpace ℝ (Fin 3)} {R : ℝ} (hR : 0 < R) {i : Fin n} {a b : ℝ} (hab : a < b)
    {r h α : ℝ → ℝ} (hr : ∀ θ ∈ Ioo a b, 0 < r θ) (ha : r a = 0 ∧ h a = -R)
    (hb : r b = 0 ∧ h b = R) (hout : ∀ θ ∈ Ioo a b, R ^ 2 < r θ ^ 2 + h θ ^ 2)
    (hray : InjOn (fun θ => h θ / r θ) (Ioo a b)) (hα0 : α 0 = 0)
    (hα : ∀ t ∈ Ico (0 : ℝ) 1, α t ∈ Icc 0 (2 * π))
    (hα1 : ∀ β ∈ Ioo 0 (2 * π), ∃! t, t ∈ Ico (0 : ℝ) 1 ∧ α t = β) (hf1 : f.toFun 1 = L)
    (hf : ∀ t, ∀ θ ∈ Icc a b,
      f.toFun t i θ = c + B.repr.symm !₂[r θ * cos (α t), r θ * sin (α t), h θ])
    (hrest : ∀ j θ, L j θ ∉ L i '' Ioo a b →
      dist (L j θ) c ≤ R ∧ ∀ t, f.toFun t j θ = L j θ) : IsSweepAround c R f := by
  have hL0 : f.toFun 0 = L := by
    obtain ⟨ε, hε, h0⟩ := f.start'
    exact h0 0 hε
  have hrep : ∀ t, ∀ θ ∈ Icc a b,
      B.repr (f.toFun t i θ - c) = !₂[r θ * cos (α t), r θ * sin (α t), h θ] := fun t θ hθ => by
    rw [hf t θ hθ, add_sub_cancel_left, LinearIsometryEquiv.apply_symm_apply]
  have hLrep : ∀ θ ∈ Icc a b, B.repr (L i θ - c) = !₂[r θ, 0, h θ] := fun θ hθ => by
    simpa [hL0, hα0] using hrep 0 θ hθ
  have hfar : ∀ t, ∀ θ ∈ Ioo a b, R < dist (f.toFun t i θ) c := fun t θ hθ => by
    refine lt_of_pow_lt_pow_left₀ 2 dist_nonneg ((hout θ hθ).trans_eq ?_)
    rw [dist_eq_norm, ← B.repr.norm_map, hrep t θ (Ioo_subset_Icc_self hθ),
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val]
    linear_combination -r θ ^ 2 * cos_sq_add_sin_sq (α t)
  -- every direction off the axis is met
  have hmeet : ∀ y : ℝ, ∃ θ ∈ Ioo a b, h θ = y * r θ := fun y => by
    have hc : ContinuousOn
        (fun θ => B.repr (L i θ - c) 2 - y * B.repr (L i θ - c) 0) (Icc a b) := by
      have := (L.contMDiff' i).continuous
      fun_prop
    obtain ⟨θ, hθ, h0⟩ := intermediate_value_Ioo hab.le hc (show (0 : ℝ) ∈ Ioo _ _ by
      rw [hLrep a (left_mem_Icc.2 hab.le), hLrep b (right_mem_Icc.2 hab.le)]
      simpa [ha, hb] using hR)
    refine ⟨θ, hθ, ?_⟩
    simpa [hLrep θ (Ioo_subset_Icc_self hθ), sub_eq_zero] using h0
  have hmeet' : ∀ u ∈ sphere c R, u ≠ L i a → u ≠ L i b → ∃ t ∈ Ico (0 : ℝ) 1, ∃ θ ∈ Ioo a b,
      radialPoint c R (f.toFun t i θ) = u := fun u hu hua hub => by
    obtain ⟨w, hw⟩ : ∃ w, B.repr (u - c) = w := ⟨_, rfl⟩
    have hsq : R ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
      rw [← mem_sphere.1 hu, dist_eq_norm, ← B.repr.norm_map, hw, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three]
    have hpole : ∀ θ ∈ Icc a b, r θ = 0 → u ≠ L i θ → w 0 = 0 → w 1 = 0 → w 2 ≠ h θ :=
      fun θ hθ hr0 hne h0 h1 h2 => hne (sub_left_injective (B.repr.injective (by
        rw [hLrep θ hθ, hr0, hw]
        ext k
        fin_cases k
        exacts [h0, h1, h2])))
    obtain ⟨β, hβ, ρ, hρ, hx, hy⟩ := exists_mem_Ico_polar (x := w 0) (y := w 1) fun h0 => by
      have h1 : w 0 = 0 := by nlinarith [sq_nonneg (w 1)]
      have h2 : w 1 = 0 := by nlinarith [sq_nonneg (w 0)]
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show w 2 ^ 2 = R ^ 2 by linarith) with h3 | h3
      · exact hpole b (right_mem_Icc.2 hab.le) hb.1 hub h1 h2 (h3.trans hb.2.symm)
      · exact hpole a (left_mem_Icc.2 hab.le) ha.1 hua h1 h2 (h3.trans ha.2.symm)
    obtain ⟨t, ht, rfl⟩ : ∃ t ∈ Ico (0 : ℝ) 1, α t = β := by
      rcases hβ.1.eq_or_lt with rfl | h0
      · exact ⟨0, ⟨le_rfl, one_pos⟩, hα0⟩
      · exact (hα1 β ⟨h0, hβ.2⟩).exists
    obtain ⟨θ, hθ, hz⟩ := hmeet (w 2 / ρ)
    refine ⟨t, ht, θ, hθ, (radialPoint_eq_iff hR (hfar t θ hθ) hu).2
      ⟨r θ / ρ, div_pos (hr θ hθ) hρ, B.repr.injective ?_⟩⟩
    rw [map_smul, hrep t θ (Ioo_subset_Icc_self hθ), hw]
    ext k
    fin_cases k
    · show r θ * cos (α t) = r θ / ρ * w 0
      rw [hx]
      field_simp
    · show r θ * sin (α t) = r θ / ρ * w 1
      rw [hy]
      field_simp
    · show h θ = r θ / ρ * w 2
      rw [hz]
      field_simp
  refine ⟨hR, hf1, i, a, b, hab, fun θ hθ θ' hθ' heq => ?_,
    ⟨Diffeomorph.refl _ _ _, B 1, image_id _, B.toBasis.ne_zero 1,
      forall_mem_image.2 fun θ hθ => ?_⟩, hfar, hrest, hmeet',
    {x | B.repr (x - c) 1 ≠ 0}, ?_, ⟨c + R • B 1, ?_, ?_⟩, fun u hu => ?_⟩
  · have hend : ∀ θ ∈ Icc a b, r θ = 0 → θ = a ∨ θ = b := fun θ hθ h0 => by
      by_contra! h1
      exact (hr θ ⟨hθ.1.lt_of_ne' h1.1, hθ.2.lt_of_ne h1.2⟩).ne' h0
    have hpos : ∀ θ ∈ Icc a b, r θ ≠ 0 → θ ∈ Ioo a b := fun θ hθ h0 =>
      ⟨hθ.1.lt_of_ne (by rintro rfl; exact h0 ha.1), hθ.2.lt_of_ne (by rintro rfl; exact h0 hb.1)⟩
    have he : (!₂[r θ, 0, h θ] : EuclideanSpace ℝ (Fin 3)) = !₂[r θ', 0, h θ'] := by
      rw [← hLrep θ hθ, ← hLrep θ' hθ', heq]
    have h0 : r θ = r θ' := congrArg (· 0) he
    have h2 : h θ = h θ' := congrArg (· 2) he
    by_cases h1 : r θ = 0
    · rcases hend θ hθ h1 with rfl | rfl <;> rcases hend θ' hθ' (h0 ▸ h1) with rfl | rfl
      · rfl
      · linarith [ha.2, hb.2]
      · linarith [ha.2, hb.2]
      · rfl
    · exact hray (hpos θ hθ h1) (hpos θ' hθ' (h0 ▸ h1)) (by simp only [h0, h2])
  · show ⟪L i θ - c, B 1⟫ = 0
    rw [real_inner_comm, ← B.repr_apply_apply, hLrep θ hθ]
    simp
  · have : Continuous fun x => B.repr (x - c) 1 := by fun_prop
    exact isOpen_ne_fun this continuous_const
  · simp [hR.ne']
  · simp [norm_smul, hR.le]
  · obtain ⟨w, hw⟩ : ∃ w, B.repr (u - c) = w := ⟨_, rfl⟩
    have hw1 : w 1 ≠ 0 := hw ▸ hu.1
    have hne (θ) (hθ : θ ∈ Icc a b) : u ≠ L i θ := by
      rintro rfl
      exact hu.1 (by simp [hLrep θ hθ])
    obtain ⟨t, ht, θ, hθ, hp⟩ :=
      hmeet' u hu.2 (hne a (left_mem_Icc.2 hab.le)) (hne b (right_mem_Icc.2 hab.le))
    refine ⟨(t, θ), ⟨ht, hθ, hp⟩, fun ⟨t', θ'⟩ ⟨ht', hθ', hp'⟩ => ?_⟩
    -- the point in the half-plane depends on the direction alone
    have hdir : ∀ s ∈ Ico (0 : ℝ) 1, ∀ η ∈ Ioo a b, radialPoint c R (f.toFun s i η) = u →
        ∃ q > 0, q ^ 2 * (w 0 ^ 2 + w 1 ^ 2) = 1 ∧ cos (α s) = q * w 0 ∧ sin (α s) = q * w 1 ∧
          h η / r η = q * w 2 ∧ α s ∈ Ioo 0 (2 * π) := fun s hs η hη hq => by
      obtain ⟨l, hl, e⟩ := (radialPoint_eq_iff hR (hfar s η hη) hu.2).1 hq
      have e := congrArg B.repr e
      rw [map_smul, hrep s η (Ioo_subset_Icc_self hη), hw] at e
      have h0 : r η * cos (α s) = l * w 0 := congrArg (· 0) e
      have h1 : r η * sin (α s) = l * w 1 := congrArg (· 1) e
      have h2 : h η = l * w 2 := congrArg (· 2) e
      have hr := hr η hη
      have h0 : cos (α s) = l / r η * w 0 := by field_simp; linarith
      have h1 : sin (α s) = l / r η * w 1 := by field_simp; linarith
      have hsin : sin (α s) ≠ 0 := h1 ▸ mul_ne_zero (div_pos hl hr).ne' hw1
      refine ⟨l / r η, div_pos hl hr, ?_, h0, h1, by rw [h2]; ring,
        (hα s hs).1.lt_of_ne' fun h3 => hsin (by rw [h3, sin_zero]),
        (hα s hs).2.lt_of_ne fun h3 => hsin (by rw [h3, sin_two_pi])⟩
      rw [← cos_sq_add_sin_sq (α s), h0, h1]
      ring
    obtain ⟨q, hq, hq1, hcos, hsin, hh, hα₁⟩ := hdir t ht θ hθ hp
    obtain ⟨q', hq', hq1', hcos', hsin', hh', hα₂⟩ := hdir t' ht' θ' hθ' hp'
    obtain rfl : q = q' := by
      refine (pow_left_inj₀ hq.le hq'.le two_ne_zero).1
        (mul_right_cancel₀ (b := w 0 ^ 2 + w 1 ^ 2) (fun h0 => ?_) (hq1.trans hq1'.symm))
      rw [h0, mul_zero] at hq1
      exact zero_ne_one hq1
    have hαt := (cos_eq_one_iff_of_lt_of_lt (x := α t' - α t) (by linarith [hα₁.2, hα₂.1])
      (by linarith [hα₁.1, hα₂.2])).1 (by
        rw [cos_sub, hcos', hsin', ← hcos, ← hsin, ← sq, ← sq, cos_sq_add_sin_sq])
    exact Prod.ext ((hα1 (α t) hα₁).unique ⟨ht', by linarith⟩ ⟨ht, rfl⟩)
      (hray hθ' hθ (hh'.trans hh.symm))

end FoamCat
