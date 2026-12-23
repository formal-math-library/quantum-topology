import Canon.Lemmas.FurtherTheory.HandleCycles.Existence

/-!
# The cycles of the handle of a torus

On `Circle × Circle` a meridian and a longitude are the cycles of the only handle.

## Main results

* `FurtherTheory.exists_isHandleCycles_torus`
-/

open Set Metric Surface Surface.StandardCut

noncomputable section

namespace FurtherTheory

/-- **The cycles of the handle of a torus.**  On the torus `Circle × Circle` without a disc the
circle `Circle × {w}` runs round the hole, and `{z} × Circle` across it. -/
theorem exists_isHandleCycles_torus (z w : Circle) :
    ∃ U : Set (Circle × Circle), IsHandleCycles (g := 1) U (fun _ => {p | p.1 = z})
      (fun _ => {p | p.2 = w}) (fun _ => {p | p.1 = z}) fun _ => {p | p.1 = z} := by
  obtain ⟨D, hD, -, hcl, -⟩ := exists_isOpenEmbedding_cap 1
  let i : Circle := ⟨Complex.I, by simp [Submonoid.unitSphere]⟩
  have h : IsHandleCycles (g := 1) (torusHomeomorphStandard ⁻¹' (D '' ball 0 1))
      (fun _ => {p | p.1 = i}) (fun _ => {p | p.2 = -1}) (fun _ => {p | p.1 = i})
      fun _ => {p | p.1 = i} := by
    refine ⟨torusHomeomorphStandard, torusHomeomorphStandard.symm ∘ D,
      torusHomeomorphStandard.symm.isOpenEmbedding.comp hD, ?_, ?_, fun k => ⟨?_, ?_, ?_, ?_⟩⟩
    · rw [image_comp, torusHomeomorphStandard.symm.image_eq_preimage_symm,
        torusHomeomorphStandard.symm_symm]
    · rintro _ ⟨v, hv, rfl⟩ k
      have h0 := (holeCentre_add_holeRadius_lt_level k).trans_le (hcl.le ⟨v, hv, rfl⟩)
      change _ < (torusHomeomorphStandard (torusHomeomorphStandard.symm (D v)) :
        EuclideanSpace ℝ (Fin 3)) 0
      rwa [torusHomeomorphStandard.apply_symm_apply]
    · ext p
      have h0 : torusParam p 0 ^ 2 + torusParam p 1 ^ 2 = _ := torusParam_sq_add_sq p
      have h1 : torusParam p 2 = _ := torusParam_apply_two p
      change p.2 = -1 ↔ torusParam p 2 = 0 ∧
        (torusParam p 0 - (-1 + (2 * (k : ℝ) + 1) / (1 : ℕ))) ^ 2 + torusParam p 1 ^ 2 =
          (1 / (3 * (1 : ℕ))) ^ 2
      rw [Fin.fin_one_eq_zero k]
      norm_num [h0, h1]
      refine ⟨fun h => by norm_num [h], fun h => Circle.ext (Complex.ext ?_ (h.1.trans ?_))⟩
      · change _ = (-1 : ℝ)
        linarith [h.2]
      · simp
    · ext p
      have h0 : torusParam p 0 = _ := torusParam_apply_zero p
      have h1 : torusParam p 1 = _ := torusParam_apply_one p
      have hp := Surface.circle_re_sq_add_im_sq p.1
      have hs : 0 < √(5 / 9 + 4 / 9 * (p.2 : ℂ).re) :=
        Real.sqrt_pos.2 (by linarith [(circle_re_mem p.2).1])
      change p.1 = i ↔ torusParam p 0 = -1 + (2 * (k : ℝ) + 1) / (1 : ℕ) ∧ 0 < torusParam p 1
      rw [Fin.fin_one_eq_zero k]
      norm_num [h0, h1, hs, hs.ne']
      refine ⟨fun h => by norm_num [h, i], fun h => Circle.ext (Complex.ext h.1 ?_)⟩
      change _ = (1 : ℝ)
      nlinarith [h.2]
    · exact fun _ => ⟨rfl, rfl⟩
    · exact fun hk => absurd (by omega) hk
  let f := (Homeomorph.mulLeft (i / z)).prodCongr (Homeomorph.mulLeft (-1 / w))
  have h1 : f ⁻¹' {p | p.1 = i} = {p | p.1 = z} := by
    ext p
    change i / z * p.1 = i ↔ p.1 = z
    rw [div_mul_eq_mul_div, div_eq_iff_eq_mul, mul_right_inj]
  have h2 : f ⁻¹' {p | p.2 = -1} = {p | p.2 = w} := by
    ext p
    change -1 / w * p.2 = -1 ↔ p.2 = w
    rw [div_mul_eq_mul_div, div_eq_iff_eq_mul, mul_right_inj]
  have h3 := h.preimage f
  rw [h1, h2] at h3
  exact ⟨_, h3⟩

end FurtherTheory

end
