/-
Loops that cross a band in a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.StairsConnected
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Loops across a band

If a band does not separate a surface, some loop crosses it once.

## Main result

* `InstantonKnot.exists_loop_wind`
-/

open Function Set Topology

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S : Type*} [TopologicalSpace S] {b : Circle × ℝ → S}

/-- **A loop across a band.**  If a band does not separate a surface, some loop crosses it once. -/
theorem exists_loop_wind [T2Space S] [LocallyPathConnectedSpace S] (hb : IsOpenEmbedding b)
    (hc : IsConnected (range fun z => b (z, 0))ᶜ) :
    ∃ (p : Path (b (1, -1)) (b (1, -1))) (φ : Path (0 : ℝ) 1),
      ∀ t, wind b (p t) = Circle.exp (-(2 * Real.pi * φ t)) := by
  have hcl : IsClosed (range fun z => b (z, 0)) :=
    (isCompact_range (hb.continuous.comp (Continuous.prodMk_left (0 : ℝ)))).isClosed
  have hcore : ∀ t : ℝ, t ≠ 0 → b (1, t) ∈ (range fun z => b (z, 0))ᶜ := by
    rintro t ht ⟨w, hw⟩
    exact ht (congrArg Prod.snd (hb.injective hw)).symm
  obtain ⟨q, hq⟩ := (hcl.isOpen_compl.isConnected_iff_isPathConnected.1 hc).joinedIn _
    (hcore 1 one_ne_zero) _ (hcore (-1) (by norm_num))
  have hslit : ∀ x ∈ (range fun z => b (z, 0))ᶜ, (wind b x : ℂ) ∈ Complex.slitPlane :=
    fun x hx => by
      by_cases hxb : x ∈ range b
      · obtain ⟨⟨z, t⟩, rfl⟩ := hxb
        have ht : t ≠ 0 := fun h => hx ⟨z, by rw [h]⟩
        rw [wind_apply hb.injective, Complex.mem_slitPlane_iff_arg]
        refine ⟨fun h => ?_, Circle.coe_ne_zero _⟩
        have h1 := Circle.exp_arg (Circle.exp (-(2 * Real.pi * ramp t)))
        rw [h, Circle.exp_eq_exp] at h1
        obtain ⟨n, hn⟩ := h1
        have h2 : ramp t = n - 1 / 2 := by
          have := Real.pi_pos
          field_simp at hn
          linarith
        have h3 : 0 ≤ ramp t := le_max_left _ _
        have h4 : ramp t ≤ 1 := max_le zero_le_one (min_le_left _ _)
        have h5 : 0 < n := by exact_mod_cast (by linarith : (0 : ℝ) < n)
        have h6 : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
        obtain rfl : n = 1 := by omega
        rcases le_or_gt t (-1) with h7 | h7
        · norm_num [ramp_of_le h7] at h2
        rcases le_or_gt 1 t with h8 | h8
        · norm_num [ramp_of_ge h8] at h2
        · rw [ramp, min_eq_right (by linarith), max_eq_right (by linarith)] at h2
          refine ht ?_
          push_cast at h2
          linarith
      · rw [wind_of_notMem hxb]
        exact Complex.one_mem_slitPlane
  have hw : ∀ t : ℝ, 1 ≤ |t| → wind b (b (1, t)) = 1 := fun t => wind_apply_of_le hb.injective
  let p₁ : Path (b (1, -1)) (b (1, 1)) :=
    { toFun s := b (1, 2 * s - 1)
      continuous_toFun := hb.continuous.comp (by fun_prop)
      source' := by norm_num
      target' := by norm_num }
  let φ₁ : Path (0 : ℝ) 1 :=
    { toFun s := ramp (2 * s - 1)
      continuous_toFun := continuous_ramp.comp (by fun_prop)
      source' := ramp_of_le (by norm_num)
      target' := ramp_of_ge (by norm_num) }
  let φ₂ : Path (1 : ℝ) 1 :=
    { toFun s := 1 - (2 * Real.pi)⁻¹ * (wind b (q s) : ℂ).arg
      continuous_toFun := continuous_const.sub (continuous_const.mul
        (continuous_iff_continuousAt.2 fun s => (Complex.continuousAt_arg (hslit _ (hq s))).comp
          (f := fun s => (wind b (q s) : ℂ))
          (continuous_subtype_val.comp ((continuous_wind hb).comp q.continuous)).continuousAt))
      source' := by simp [hw]
      target' := by simp [hw] }
  refine ⟨p₁.trans q, φ₁.trans φ₂, fun t => ?_⟩
  rw [Path.trans_apply, Path.trans_apply]
  split_ifs
  · exact wind_apply hb.injective _
  · rename_i h
    show wind b (q _) = Circle.exp (-(2 * Real.pi * (1 - (2 * Real.pi)⁻¹ * (wind b (q _) : ℂ).arg)))
    rw [mul_sub, mul_one, mul_inv_cancel_left₀ (by positivity), neg_sub, Circle.exp_sub,
      Circle.exp_two_pi, div_one, Circle.exp_arg]

end FurtherProofs.InstantonKnot
