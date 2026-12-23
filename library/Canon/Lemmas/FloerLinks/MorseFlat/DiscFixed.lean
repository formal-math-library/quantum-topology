/-
Homeomorphisms of the plane that fix all outside a disc, or all inside.
-/
import Canon.FoamCategories.Lasagna.MoveFoams
import Canon.Lemmas.FoamCategories.Lasagna.PlaneBends
import Canon.Lemmas.FoamCategories.Lasagna.RoundDisc

/-!
# Homeomorphisms that keep a disc

A homeomorphism of the plane that moves nothing outside a round disc is the end of an isotopy of
the plane: the same map on shrinking discs.  So a chart that keeps the disc may be changed on it.

## Main results

* `FloerLinks.MorseFlat.exists_planeIsotopy_of_fixed`: the isotopy.
* `FloerLinks.MorseFlat.exists_outerChart`: a chart stilled on the disc.
-/

open Set FoamCat
open FoamCat.DrawnCurves (clampUnit continuous_clampUnit)

noncomputable section

namespace FloerLinks.MorseFlat

variable {r : ℝ}

/-- **Shrinking discs.**  A homeomorphism that moves nothing outside the disc of radius `r` about
the origin is the end of an isotopy of the plane. -/
theorem exists_planeIsotopy_of_fixed (F : (ℝ × ℝ) ≃ₜ (ℝ × ℝ))
    (hF : ∀ p ∉ roundDisc 0 r, F p = p) :
    ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = F p := by
  classical
  -- what moves is in a ball
  obtain ⟨C, hC⟩ : ∃ C, ∀ p, ‖F p - p‖ ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_roundDisc 0 r).exists_bound_of_continuousOn
      (f := fun p => F p - p) (F.continuous.sub continuous_id).continuousOn
    refine ⟨max C 0, fun p => ?_⟩
    by_cases hp : p ∈ roundDisc 0 r
    · exact (hC p hp).trans (le_max_left _ _)
    · simp [hF p hp]
  let Ψ : ℝ → (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := fun t =>
    if ht : clampUnit t = 0 then Homeomorph.refl _ else
      ((Homeomorph.smulOfNeZero _ ht).symm.trans F).trans (Homeomorph.smulOfNeZero _ ht)
  have hΨ : ∀ t p, Ψ t p = p + clampUnit t • (F ((clampUnit t)⁻¹ • p) - (clampUnit t)⁻¹ • p) := by
    intro t p
    by_cases ht : clampUnit t = 0
    · simp [Ψ, dif_pos ht, ht]
    · simp [Ψ, dif_neg ht, smul_sub, smul_inv_smul₀ ht]
  have hcont : Continuous fun x : ℝ × (ℝ × ℝ) => Ψ x.1 x.2 := by
    simp only [hΨ]
    refine continuous_snd.add (continuous_iff_continuousAt.2 fun x => ?_)
    have hc : Continuous fun y : ℝ × (ℝ × ℝ) => clampUnit y.1 :=
      continuous_clampUnit.comp continuous_fst
    by_cases hx : clampUnit x.1 = 0
    · rw [ContinuousAt, hx, zero_smul]
      refine squeeze_zero_norm (a := fun y => |clampUnit y.1| * C) (fun y => ?_) ?_
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)
      · have h0 : Continuous fun y : ℝ × (ℝ × ℝ) => |clampUnit y.1| * C :=
          hc.abs.mul continuous_const
        simpa [hx] using h0.tendsto x
    · have hp : ContinuousAt (fun y : ℝ × (ℝ × ℝ) => (clampUnit y.1)⁻¹ • y.2) x :=
        (hc.continuousAt.inv₀ hx).smul continuousAt_snd
      exact hc.continuousAt.smul ((F.continuous.continuousAt.comp hp).sub hp)
  exact ⟨⟨Ψ, hcont, fun p => by simp [hΨ, DrawnCurves.clampUnit_zero]⟩, fun p => by
    show Ψ 1 p = _
    simp [hΨ, DrawnCurves.clampUnit_one]⟩

/-- **A chart stilled on the disc.**  A chart that fixes the rim and keeps the disc agrees outside
with one that fixes the disc, and both are ends of isotopies of the plane. -/
theorem exists_outerChart {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}
    (hfix : EqOn h id (frontier (roundDisc 0 r))) (himg : h '' roundDisc 0 r = roundDisc 0 r)
    (hiso : ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = h p) :
    ∃ g : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), EqOn g id (roundDisc 0 r) ∧
      EqOn g h (interior (roundDisc 0 r))ᶜ ∧ ∃ ψ : PlaneIsotopy, ∀ p, ψ.toFun 1 p = g p := by
  classical
  set U := roundDisc (0 : ℝ × ℝ) r
  have hU : IsClosed U := (isCompact_roundDisc 0 r).isClosed
  have hmem : ∀ {p}, h p ∈ U ↔ p ∈ U := fun {p} =>
    ⟨fun hp => by
      obtain ⟨q, hq, he⟩ := himg.symm.subset hp
      exact h.injective he ▸ hq, fun hp => himg.subset (mem_image_of_mem h hp)⟩
  have hfr : ∀ p ∈ frontier U, h.symm p = p := fun p hp => h.symm_apply_eq.2 (hfix hp).symm
  let K : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
    { toFun := U.piecewise h.symm id
      invFun := U.piecewise h id
      left_inv := fun p => by
        by_cases hp : p ∈ U
        · rw [piecewise_eq_of_mem _ _ _ hp, piecewise_eq_of_mem _ _ _ (hmem.1 (by simpa)),
            Homeomorph.apply_symm_apply]
        · simp [hp]
      right_inv := fun p => by
        by_cases hp : p ∈ U
        · rw [piecewise_eq_of_mem _ _ _ hp, piecewise_eq_of_mem _ _ _ (hmem.2 hp),
            Homeomorph.symm_apply_apply]
        · simp [hp]
      continuous_toFun := continuous_piecewise hfr h.symm.continuous.continuousOn continuousOn_id
      continuous_invFun := continuous_piecewise hfix h.continuous.continuousOn continuousOn_id }
  have hK : ∀ p, K p = U.piecewise h.symm id p := fun _ => rfl
  obtain ⟨ψK, hψK⟩ := exists_planeIsotopy_of_fixed (r := r) K fun p hp => by
    rw [hK, piecewise_eq_of_notMem _ _ _ hp, id]
  obtain ⟨ψh, hψh⟩ := hiso
  refine ⟨K.trans h, fun p hp => ?_, fun p hp => ?_, PlaneBends.transIsotopy ψK ψh, fun p => by
    rw [PlaneBends.transIsotopy_one, hψK, hψh]; rfl⟩
  · show h (K p) = p
    rw [hK, piecewise_eq_of_mem _ _ _ hp, Homeomorph.apply_symm_apply]
  · show h (K p) = h p
    rw [hK]
    by_cases hpU : p ∈ U
    · rw [piecewise_eq_of_mem _ _ _ hpU, Homeomorph.apply_symm_apply]
      exact (hfix (by rw [hU.frontier_eq]; exact ⟨hpU, hp⟩)).symm
    · rw [piecewise_eq_of_notMem _ _ _ hpU, id]

end FloerLinks.MorseFlat

end
