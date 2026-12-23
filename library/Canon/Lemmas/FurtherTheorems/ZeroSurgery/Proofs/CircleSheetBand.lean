/-
The product neighbourhood of a regular level of a map to the circle.
-/
import Canon.Surgery.ZeroSurgery.Proofs.GenusBound

/-!
# The band about a sheet

Over an arc about the regular value `1` a smooth map of a closed manifold to the circle is the
projection of a product with its level over `1`.

## Main results

* `FurtherTheorems.ZeroSurgery.exists_homeomorph_prod_of_isCircleSheet`
-/

noncomputable section

open Set Function Filter Topology Canon Canon.Sutured
open scoped Manifold ContDiff

namespace FurtherTheorems.ZeroSurgery

/-- **The product neighbourhood of a sheet.** -/
theorem exists_homeomorph_prod_of_isCircleSheet {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {φ : M → ℂ} (hφ : IsCircleSheet φ) :
    ∃ (U : Set Circle) (e : ↥(hφ.toCircle ⁻¹' U) ≃ₜ ↥U × ↥(hφ.toCircle ⁻¹' {1})),
      IsOpen U ∧ 1 ∈ U ∧ ∀ x, ((e x).1 : Circle) = hφ.toCircle x := by
  obtain ⟨b, r, hr, hb, hb0, hbφ⟩ := hφ.exists_box
  have hlev : {x | φ x = 1} = hφ.toCircle ⁻¹' {1} :=
    Set.ext fun x => (hφ.toCircle_eq_one_iff (x := x)).symm
  -- away from the box the map is not near one
  obtain ⟨ρ, hρ, hρb⟩ : ∃ ρ ∈ Ioc 0 r, ∀ x, 0 < (φ x).re → |(φ x).im| < ρ → x ∈ range b := by
    have hcont := hφ.contMDiff.continuous
    have hu : Continuous fun x => |(φ x).im| + max 0 (-(φ x).re) :=
      (Complex.continuous_im.comp hcont).abs.add
        (continuous_const.max (Complex.continuous_re.comp hcont).neg)
    rcases (range b)ᶜ.eq_empty_or_nonempty with h0 | hne
    · exact ⟨r, ⟨hr, le_rfl⟩, fun x _ _ => not_not.1 fun h => h0.le h⟩
    obtain ⟨z, hz, hmin⟩ := hb.isOpen_range.isClosed_compl.isCompact.exists_isMinOn hne
      hu.continuousOn
    have hpos : 0 < |(φ z).im| + max 0 (-(φ z).re) := by
      refine lt_of_le_of_ne (add_nonneg (abs_nonneg _) (le_max_left _ _)) fun h => hz ?_
      have h1 := abs_nonneg (φ z).im
      have h2 := le_max_left 0 (-(φ z).re)
      have h3 := le_max_right 0 (-(φ z).re)
      have h4 : (φ z).im = 0 := abs_eq_zero.1 (by linarith)
      have h5 := hφ.norm_eq_one z
      have h6 : φ z = 1 := by
        rw [← Complex.re_add_im (φ z), h4] at h5 ⊢
        have h7 : 0 ≤ (φ z).re := by linarith
        rw [Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg h7] at h5
        simp [h5]
      exact ⟨(⟨z, h6⟩, ⟨0, by simp⟩), hb0 ⟨z, h6⟩⟩
    refine ⟨min r _, ⟨lt_min hr hpos, min_le_left _ _⟩, fun x hx hxρ => not_not.1 fun h => ?_⟩
    have h1 : |(φ z).im| + max 0 (-(φ z).re) ≤ |(φ x).im| + max 0 (-(φ x).re) := hmin h
    rw [max_eq_left (by linarith : -(φ x).re ≤ 0), add_zero] at h1
    exact (hxρ.trans_le (min_le_right _ _)).not_ge h1
  let U : Set Circle := {z | 0 < (z : ℂ).re ∧ |(z : ℂ).im| < ρ}
  have him : Continuous fun z : Circle => (z : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  have hU : IsOpen U :=
    (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)).inter
      (isOpen_lt him.abs continuous_const)
  let B := hb.isEmbedding.toHomeomorph
  let lev : ↥{x | φ x = 1} ≃ₜ ↥(hφ.toCircle ⁻¹' {1}) := Homeomorph.setCongr hlev
  have ht : ∀ z : ↥U, ((z : Circle) : ℂ).im / r ∈ Ioo (-1 : ℝ) 1 := fun z => abs_lt.1 (by
    rw [abs_div, abs_of_pos hr, div_lt_one hr]
    exact z.2.2.trans_le hρ.2)
  have hval : ∀ (z : ↥U) (s : ↥{x | φ x = 1}),
      hφ.toCircle (b (s, ⟨((z : Circle) : ℂ).im / r, ht z⟩)) = z := fun z s => by
    obtain ⟨h1, h2⟩ := hbφ (s, ⟨((z : Circle) : ℂ).im / r, ht z⟩)
    refine Circle.ext ?_
    rw [hφ.coe_toCircle]
    have h3 : (φ (b (s, ⟨((z : Circle) : ℂ).im / r, ht z⟩))).im = ((z : Circle) : ℂ).im := by
      rw [h2]
      exact mul_div_cancel₀ _ hr.ne'
    refine Complex.ext ?_ h3
    have h4 := Complex.normSq_apply (φ (b (s, ⟨((z : Circle) : ℂ).im / r, ht z⟩)))
    have h5 := Complex.normSq_apply ((z : Circle) : ℂ)
    rw [Complex.normSq_eq_norm_sq, hφ.norm_eq_one, h3] at h4
    rw [Complex.normSq_eq_norm_sq, Circle.norm_coe] at h5
    exact (sq_eq_sq₀ h1.le z.2.1.le).1 (by linarith)
  let e : ↥(hφ.toCircle ⁻¹' U) ≃ₜ ↥U × ↥(hφ.toCircle ⁻¹' {1}) :=
    { toFun := fun x => (⟨hφ.toCircle x, x.2⟩, lev (B.symm ⟨x, hρb x x.2.1 x.2.2⟩).1)
      invFun := fun w => ⟨b (lev.symm w.2, ⟨((w.1 : Circle) : ℂ).im / r, ht w.1⟩), by
        show hφ.toCircle _ ∈ U
        rw [hval]
        exact w.1.2⟩
      left_inv := fun x => by
        obtain ⟨⟨s, t⟩, hst⟩ := hρb x x.2.1 x.2.2
        have h1 : B.symm ⟨x, hρb x x.2.1 x.2.2⟩ = (s, t) :=
          B.symm_apply_eq.2 (Subtype.ext hst.symm)
        refine Subtype.ext ?_
        simp only [h1, lev.symm_apply_apply]
        have h2 : (φ x).im / r = t := by
          rw [← hst, (hbφ _).2]
          exact mul_div_cancel_left₀ _ hr.ne'
        exact Eq.trans (congrArg (fun u => b (s, u)) (Subtype.ext h2)) hst
      right_inv := fun w => by
        refine Prod.ext (Subtype.ext (hval _ _)) ?_
        have h1 : B.symm ⟨b (lev.symm w.2, ⟨((w.1 : Circle) : ℂ).im / r, ht w.1⟩),
            mem_range_self _⟩ = (lev.symm w.2, ⟨((w.1 : Circle) : ℂ).im / r, ht w.1⟩) :=
          B.symm_apply_eq.2 (Subtype.ext rfl)
        simp only [h1, lev.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.prodMk ?_ (lev.continuous.comp (continuous_fst.comp
          (B.symm.continuous.comp ?_)))
        · exact (hφ.toCircle.continuous.comp continuous_subtype_val).subtype_mk _
        · exact continuous_subtype_val.subtype_mk _
      continuous_invFun := by
        have h1 : Continuous fun w : ↥U × ↥(hφ.toCircle ⁻¹' {1}) =>
            ((w.1 : Circle) : ℂ).im / r :=
          (him.comp (continuous_subtype_val.comp continuous_fst)).div_const r
        exact (hb.continuous.comp ((lev.symm.continuous.comp continuous_snd).prodMk
          (h1.subtype_mk fun w => ht w.1))).subtype_mk _ }
  refine ⟨U, e, hU, ?_, fun x => rfl⟩
  simpa [U] using hρ.1

end FurtherTheorems.ZeroSurgery

end
