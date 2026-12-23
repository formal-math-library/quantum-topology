/-
Potentials near a band that separates a space locally.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.CosetPotential
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Potentials across an annular band

A band lies in coordinates over the boundary of a square.  A potential given near the band, but not
on it, jumps by one factor across the whole band.  So potentials modulo the powers of this factor
extend over the band.

## Main results

* `VanKampen.IsPotentialMod.exists_across_band`: the potential near the band.
* `VanKampen.IsPotentialMod.exists_glue`: gluing of potentials that agree.
-/

open Set Metric

namespace VanKampen.IsPotentialMod

variable {X : Type*} [TopologicalSpace X] {H : Type*} [Group H] {N : Subgroup H} {U V W : Set X}
  {Φ : ∀ a b : X, Path a b → H} {φ χ : X → H}

/-- **Gluing.**  Potentials on two open sets that agree on the common points give a potential. -/
theorem exists_glue (h : IsPotentialMod Φ N W φ) (h' : IsPotentialMod Φ N V χ)
    (hΦ : IsCocycleOn (W ∪ V) Φ) (hW : IsOpen W) (hV : IsOpen V)
    (hag : ∀ x ∈ W, x ∈ V → χ x * (φ x)⁻¹ ∈ N) :
    ∃ ψ, IsPotentialMod Φ N (W ∪ V) ψ ∧ (∀ x ∈ W, ψ x = φ x) ∧ ∀ x ∈ V, χ x * (ψ x)⁻¹ ∈ N := by
  classical
  have h1 : ∀ x ∈ V, χ x * (if x ∈ W then φ x else χ x)⁻¹ ∈ N := fun x hx => by
    split_ifs with hxW
    · exact hag x hxW hx
    · rw [mul_inv_cancel]
      exact N.one_mem
  refine ⟨fun x => if x ∈ W then φ x else χ x, .of_locally hΦ fun x hx => ?_,
    fun x hx => if_pos hx, h1⟩
  by_cases hxW : x ∈ W
  · refine ⟨W, hW.mem_nhds hxW, (h.mono inter_subset_left).congr fun y hy => ?_⟩
    rw [if_pos hy.1, mul_inv_cancel]
    exact N.one_mem
  · refine ⟨V, hV.mem_nhds (hx.resolve_left hxW), (h'.mono inter_subset_left).congr fun y hy => ?_⟩
    rw [← inv_mem_iff, mul_inv_rev, inv_inv]
    exact h1 y hy.1

/-- The annulus outside the square is path connected. -/
private theorem isPathConnected_annulus :
    IsPathConnected {x : ℝ × ℝ | ‖x‖ ∈ Ioo (1 : ℝ) (9 / 8)} := by
  have h := (((convex_Ioo (1 : ℝ) (9 / 8)).isPathConnected (nonempty_Ioo.2 (by norm_num))).prod
    (isPathConnected_sphere (E := ℝ × ℝ) (by rw [rank_prod', Module.rank_self]; norm_num) 0
      zero_le_one)).image (f := fun p => p.1 • p.2) (by fun_prop)
  convert h using 1
  ext x
  constructor
  · intro hx
    have h0 : ‖x‖ ≠ 0 := (zero_lt_one.trans hx.1).ne'
    refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, by simp [smul_smul, h0]⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]
  · rintro ⟨⟨r, y⟩, ⟨hr, hy⟩, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hy
    change ‖r • y‖ ∈ Ioo (1 : ℝ) (9 / 8)
    rwa [norm_smul, hy, mul_one, Real.norm_of_nonneg (zero_le_one.trans hr.1.le)]

/-- **The potential near a band.**  In coordinates the band lies over the boundary of a square, and
a potential is given near it.  There is a potential on a neighbourhood of the band which agrees with
it inside, and which differs from it outside by one factor. -/
theorem exists_across_band (h : IsPotentialMod Φ ⊥ W φ) (hΦ : IsCocycleOn U Φ)
    (e : (ℝ × ℝ) × ℝ × ℝ ≃ₜ X) {B : Set (ℝ × ℝ)} (hB : IsPathConnected B)
    (hU : ∀ y : (ℝ × ℝ) × ℝ × ℝ, ‖y.1‖ ∈ Ioo (3 / 4 : ℝ) (9 / 8) → y.2 ∈ B → e y ∈ U)
    (hW : ∀ y : (ℝ × ℝ) × ℝ × ℝ, ‖y.1‖ ∈ Ioo (3 / 4 : ℝ) (9 / 8) → y.2 ∈ B → ‖y.1‖ ≠ 1 → e y ∈ W) :
    ∃ χ, IsPotentialMod Φ ⊥
        {x | ‖(e.symm x).1‖ ∈ Ioo (7 / 8 : ℝ) (9 / 8) ∧ (e.symm x).2 ∈ B} χ ∧
      (∀ x, ‖(e.symm x).1‖ ∈ Ioo (7 / 8 : ℝ) 1 → (e.symm x).2 ∈ B → χ x = φ x) ∧
      ∀ x y, ‖(e.symm x).1‖ ∈ Ioo (1 : ℝ) (9 / 8) → (e.symm x).2 ∈ B →
        ‖(e.symm y).1‖ ∈ Ioo (1 : ℝ) (9 / 8) → (e.symm y).2 ∈ B →
          χ x * (φ x)⁻¹ = χ y * (φ y)⁻¹ := by
  have hmem : ∀ x, e (e.symm x) = x := e.apply_symm_apply
  -- the motion towards the inside
  have hnorm : ∀ x, ∀ u ∈ Icc (0 : ℝ) 1, ‖(1 - u / 8) • (e.symm x).1‖ =
      (1 - u / 8) * ‖(e.symm x).1‖ := fun x u hu => by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hu.2])]
  obtain ⟨χ, hχ, hag⟩ := h.exists_push hΦ
    (W := {x | ‖(e.symm x).1‖ ∈ Ioo (7 / 8 : ℝ) (9 / 8) ∧ (e.symm x).2 ∈ B})
    (G := fun x u => e ((1 - u / 8) • (e.symm x).1, (e.symm x).2)) (by fun_prop)
    (fun x hx u hu => hU _ (by
      change ‖(1 - u / 8) • (e.symm x).1‖ ∈ _
      rw [hnorm x u hu]
      constructor <;> nlinarith [hx.1.1, hx.1.2, hu.1, hu.2]) hx.2) (fun x _ => by simp)
    fun x hx => hW _ (by
      change ‖(1 - 1 / 8 : ℝ) • (e.symm x).1‖ ∈ _
      rw [hnorm x 1 (by norm_num)]
      constructor <;> linarith [hx.1.1, hx.1.2]) hx.2 (by
      change ‖(1 - 1 / 8 : ℝ) • (e.symm x).1‖ ≠ 1
      rw [hnorm x 1 (by norm_num)]
      linarith [hx.1.2])
  refine ⟨χ, hχ, fun x hx hxB => ?_, fun x y hx hxB hy hyB => ?_⟩
  · refine mul_inv_eq_one.1 (Subgroup.mem_bot.1 (hag x ⟨⟨hx.1, by linarith [hx.2]⟩, hxB⟩
      fun u hu => hW _ ?_ hxB ?_))
    · change ‖(1 - u / 8) • (e.symm x).1‖ ∈ _
      rw [hnorm x u hu]
      constructor <;> nlinarith [hx.1, hx.2, hu.1, hu.2]
    · change ‖(1 - u / 8) • (e.symm x).1‖ ≠ 1
      rw [hnorm x u hu]
      nlinarith [hx.1, hx.2, hu.1, hu.2]
  · have hj := (((isPathConnected_annulus.prod hB).image e.continuous).joinedIn x
      ⟨e.symm x, ⟨hx, hxB⟩, hmem x⟩ y ⟨e.symm y, ⟨hy, hyB⟩, hmem y⟩)
    refine (h.mono ?_).mul_inv_eq (hχ.mono ?_) hj
    · rintro _ ⟨z, ⟨hz, hzB⟩, rfl⟩
      exact hW z ⟨by linarith [hz.1], hz.2⟩ hzB hz.1.ne'
    · rintro _ ⟨z, ⟨hz, hzB⟩, rfl⟩
      rw [mem_ofPred_eq, e.symm_apply_apply]
      exact ⟨⟨by linarith [hz.1], hz.2⟩, hzB⟩

end VanKampen.IsPotentialMod
