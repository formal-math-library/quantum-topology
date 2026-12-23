import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.Grid.RectangleClass

/-!
# Empty rectangles are empty squares

The squares on which the chain of an empty rectangle is one have as closure the image of a closed
rectangle of the plane, which is embedded in the torus.  Its four corners are the only lattice
points with one adjacent square in it, none has three, and no point of its two states has all
four.  So the domain of the class of an empty rectangle is an empty embedded square (Manolescu,
Ozsváth and Sarkar, proof of Theorem 1.1).
-/

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.Grid

open Set Metric

/-- The map onto the square is injective. -/
theorem squareMap_injective : Function.Injective squareMap := by
  intro z w h
  have hnorm : ‖z‖ = ‖w‖ := by rw [← norm_squareMap, h, norm_squareMap]
  by_cases hz : z = 0
  · subst hz
    rw [norm_zero, eq_comm, norm_eq_zero] at hnorm
    exact hnorm.symm
  have hw : w ≠ 0 := fun h' => hz (norm_eq_zero.1 (by rw [hnorm, h', norm_zero]))
  have hpos : ∀ {v : ℂ}, v ≠ 0 → 0 < ‖v‖ / ‖((v.re, v.im) : ℝ × ℝ)‖ := fun hv =>
    div_pos (norm_pos_iff.2 hv) (norm_pos_iff.2 fun h' =>
      hv (Complex.ext (congrArg Prod.fst h') (congrArg Prod.snd h')))
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [squareMap, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
  set p := ‖z‖ / ‖((z.re, z.im) : ℝ × ℝ)‖
  set q := ‖w‖ / ‖((w.re, w.im) : ℝ × ℝ)‖
  have hp : 0 < p := hpos hz
  have hq : 0 < q := hpos hw
  have he : z = ((q / p : ℝ) : ℂ) * w := by
    refine Complex.ext ?_ ?_ <;> simp only [Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;>
      field_simp <;> linarith
  have h3 : q / p = 1 := by
    have h4 := congrArg (fun v : ℂ => ‖v‖) he
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos hq hp)] at h4
    rw [hnorm] at h4
    exact (mul_eq_right₀ (norm_ne_zero_iff.2 hw)).1 h4.symm
  rw [he, h3, Complex.ofReal_one, one_mul]

/-- The map onto the square takes the disc onto it. -/
theorem exists_squareMap_eq {v : ℝ × ℝ} (hv : ‖v‖ ≤ 1) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ squareMap z = v := by
  by_cases h0 : v = 0
  · exact ⟨0, by simp, by simp [squareMap, h0]⟩
  have hw : (⟨v.1, v.2⟩ : ℂ) ≠ 0 := fun h =>
    h0 (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))
  set c := ‖v‖ / ‖(⟨v.1, v.2⟩ : ℂ)‖ with hc
  have hcpos : 0 < c := div_pos (norm_pos_iff.2 h0) (norm_pos_iff.2 hw)
  refine ⟨(c : ℂ) * ⟨v.1, v.2⟩, ?_, ?_⟩
  · rwa [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hcpos, hc,
      div_mul_cancel₀ _ (norm_ne_zero_iff.2 hw)]
  · have hvec : (((c : ℂ) * ⟨v.1, v.2⟩).re, ((c : ℂ) * ⟨v.1, v.2⟩).im) = c • v := by
      ext <;> simp
    rw [squareMap, hvec, norm_mul, Complex.norm_real, norm_smul, Real.norm_eq_abs,
      abs_of_pos hcpos, smul_smul]
    conv_rhs => rw [← one_smul ℝ v]
    congr 1
    rw [hc]
    have := norm_ne_zero_iff.2 h0
    field_simp

end FurtherProofs.DInvariant.FloerAnalysis.Grid
