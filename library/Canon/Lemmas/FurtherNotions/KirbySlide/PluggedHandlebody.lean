/-
A small new 1-handle may be added over the feet of a standard one.
-/
import Canon.Lemmas.FurtherNotions.KirbySlide.AddPair
import Canon.Lemmas.FurtherNotions.KirbySlide.NearbyPair

/-!
# Adding a small 1-handle over the feet of a standard one

If there are no other feet over those of a standard 1-handle `φ` of a handlebody, then a small
1-handle may be added there. It is as close as wanted to a given point of the coordinates of `φ`,
and there is a closed band that runs once through `φ` and once through the new handle.

## Main statement

* `OneHandlebody.exists_isPlugged`
-/

open Set Function Metric Skein
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.RelativeHandlebody

variable {s t i : ℕ} {Z σ d T ε e : ℝ}

/-- The standard handle `i` at the height `Z` is a 1-handle of the region, and over its feet
(for `σ = 1`, or below them for `σ = -1`) there are no other feet up to the distance `4`. -/
structure Region.IsFreeOver (R : Region) (i : ℕ) (Z σ : ℝ) : Prop where
  mem_feet : standardFoot i Z ∈ R.feet
  mem_carrier : ∀ b v, 0 < σ * v 2 → ‖v‖ < 4 → standardFoot i Z b v ∈ R.carrier
  eq : ∀ b v, 0 < σ * v 2 → ‖v‖ < 4 → ∀ ψ ∈ R.feet, ∀ (c : Bool), ∀ w ∈ closedBall (0 : Space) 2,
    ψ c w = standardFoot i Z b v → ψ = standardFoot i Z

/-- The small new handle has embedded feet. -/
theorem isFeet_plugFoot (hσ : σ ^ 2 = 1) (hε : ε ≠ 0) (he : e ^ 2 = 1)
    (hd : ∀ w, 0 < (fderiv ℝ (plug σ d T ε e) w).det)
    (h4 : ∀ w ∈ closedBall (0 : Space) 2, ‖plug σ d T ε e w‖ < 4) :
    IsFeet {plugFoot i Z σ d T ε e} := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hdet : ∀ b w, (fderiv ℝ (plugFoot i Z σ d T ε e b) w).det =
      (if b then -1 else 1) / 512 * (fderiv ℝ (plug σ d T ε e) w).det := fun b w => by
    rw [← det_footLinear b]
    have e1 : fderiv ℝ (plugFoot i Z σ d T ε e b) w =
        (footLinear b).toContinuousLinearMap.comp (fderiv ℝ (plug σ d T ε e) w) := by
      rw [← fderiv_standardFoot i Z b (plug σ d T ε e w)]
      exact fderiv_comp w ((contDiff_standardFoot i Z b).differentiable hn _)
        ((contDiff_plug σ d T ε e).differentiable hn w)
    rw [e1]
    exact LinearMap.det_comp _ _
  refine ⟨finite_singleton _, ?_, ?_, ?_, ?_⟩
  · rintro _ rfl b
    exact (contDiff_standardFoot i Z b).comp (contDiff_plug σ d T ε e)
  · rintro _ rfl _ rfl b c v hv w hw e1
    obtain ⟨-, rfl⟩ := eq_of_standardFoot_apply_zero ((PiLp.norm_apply_le _ 0).trans (h4 v hv).le)
      ((PiLp.norm_apply_le _ 0).trans_lt (h4 w hw)) (congrArg (fun p : Space => p 0) e1)
    exact ⟨rfl, rfl, injective_plug hσ hε he (standardFoot_injective _ _ _ e1)⟩
  · rintro _ rfl v -
    rw [hdet]
    simpa using hd v
  · rintro _ rfl v -
    rw [hdet]
    exact mul_neg_of_neg_of_pos (by norm_num) (hd v)

/-- **A small new handle** may be added over the feet of a standard one. -/
theorem OneHandlebody.exists_isPlugged (V : OneHandlebody s t) (hσ : σ ^ 2 = 1)
    (hV : V.region.IsFreeOver i Z σ) (d : ℝ) (h1 : 1 < T) (h2 : T < 2) {N : Set Space}
    (hN : N ∈ 𝓝 (radialPoint σ ((d, 0), T))) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ (ε e : ℝ) (V₁ : OneHandlebody s t), ε < ε₀ ∧ V₁.region.IsPlugged i Z σ d T ε e ∧
      plugFoot i Z σ d T ε e ∉ V.handles ∧ V₁.height = V.height ∧
      V₁.handles = insert (plugFoot i Z σ d T ε e) V.handles ∧
      ∀ w ∈ closedBall (0 : Space) 2, plug σ d T ε e w ∈ N := by
  have hN' : N ∩ {v | 2 < ‖v‖ ∧ ‖v‖ < 4} ∈ 𝓝 (radialPoint σ ((d, 0), T)) := by
    refine Filter.inter_mem hN (((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).mem_nhds ?_)
    have k1 : (2 : ℝ) ^ (1 : ℝ) < 2 ^ T := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h1
    have k2 : (2 : ℝ) ^ T < 2 ^ (2 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt one_lt_two h2
    norm_num at k1 k2
    simpa [norm_radialPoint hσ] using And.intro k1 k2
  obtain ⟨ε, ⟨⟨h3, h4⟩, h5, h6⟩, hε⟩ := ((((eventually_plug_mem hN' 1).and
    (eventually_plug_mem hN' (-1))).and ((eventually_lt_nhds hε₀).and
      (eventually_lt_nhds (show 0 < 2 - T by linarith)))).filter_mono nhdsWithin_le_nhds |>.and
        (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0))).exists
  have hε : 0 < ε := hε
  obtain ⟨e, he, hd⟩ := exists_det_plug_pos hσ hε.ne' d T
  have hmem : ∀ w ∈ closedBall (0 : Space) 2, plug σ d T ε e w ∈ N ∩ {v | 2 < ‖v‖ ∧ ‖v‖ < 4} := by
    obtain rfl | rfl := sq_eq_one_iff.1 he
    · exact h3
    · exact h4
  have hpos : ∀ w, 0 < σ * plug σ d T ε e w 2 := fun w => by
    rw [plug, mul_radialPoint_apply_two hσ]
    exact div_pos (by positivity) (slant_pos _)
  have hne : ∀ b c, ∀ v ∈ closedBall (0 : Space) 2, ∀ w ∈ closedBall (0 : Space) 2,
      standardFoot i Z b v ≠ plugFoot i Z σ d T ε e c w := fun b c v hv w hw e1 => by
    have k := (hmem w hw).2
    obtain ⟨-, rfl⟩ := eq_of_standardFoot_apply_zero ((abs_apply_le hv 0).trans (by norm_num))
      ((PiLp.norm_apply_le (plug σ d T ε e w) 0).trans_lt k.2) (congrArg (fun p : Space => p 0) e1)
    rw [← standardFoot_injective _ _ _ e1] at k
    exact k.1.not_ge (mem_closedBall_zero_iff.1 hv)
  have hne' : ∀ ψ ∈ V.region.feet, ∀ b c, ∀ v ∈ closedBall (0 : Space) 2,
      ∀ w ∈ closedBall (0 : Space) 2, ψ b v ≠ plugFoot i Z σ d T ε e c w :=
    fun ψ hψ b c v hv w hw e1 => by
      obtain rfl := hV.eq c _ (hpos w) (hmem w hw).2.2 ψ hψ b v hv e1
      exact hne b c v hv w hw e1
  have h0 : (0 : Space) ∈ closedBall (0 : Space) 2 := mem_closedBall_self zero_le_two
  have hφ : plugFoot i Z σ d T ε e ∉ V.handles := fun h =>
    hne' _ (Or.inl (Or.inr h)) false false 0 h0 0 h0 rfl
  let V₁ : OneHandlebody s t :=
    { height := V.height
      one_le_height := V.one_le_height
      handles := insert (plugFoot i Z σ d T ε e) V.handles
      isFeet := by
        have e1 : standardFeet s 0 ∪ insert (plugFoot i Z σ d T ε e) V.handles ∪
            standardFeet t V.height = V.region.feet ∪ {plugFoot i Z σ d T ε e} := by
          rw [OneHandlebody.region_feet, insert_eq, union_comm {_}, ← union_assoc,
            union_right_comm]
        rw [e1]
        refine V.isFeet.union (isFeet_plugFoot hσ hε.ne' he hd fun w hw => (hmem w hw).2.2) ?_
        rintro ψ hψ _ rfl b c v hv w hw e2
        exact (hne' ψ hψ b c v hv w hw e2).elim
      mem_slab := by
        rintro ψ (rfl | hψ) b v hv
        · exact hV.mem_carrier b _ (hpos v) (hmem v hv).2.2
        · exact V.mem_slab ψ hψ b v hv }
  have hf : V₁.region.feet = insert (plugFoot i Z σ d T ε e) V.region.feet :=
    (Handlebody.notMem_feet (V₁ := V₁) hφ rfl rfl).2
  refine ⟨ε, e, V₁, h5, ⟨hσ, he, h1, hε, by linarith, hf ▸ Or.inr hV.mem_feet, hf ▸ Or.inl rfl,
    fun w hw => (hmem w hw).2.1, fun w hw => (hmem w hw).2.2, hV.mem_carrier,
    fun b v hv hv' ψ hψ c w hw e1 => ?_⟩, hφ, rfl, rfl, fun w hw => (hmem w hw).1⟩
  obtain rfl | hψ := hf ▸ hψ
  · exact Or.inr rfl
  · exact Or.inl (hV.eq b v hv hv' ψ hψ c w hw e1)

end FurtherNotions.RelativeHandlebody

end
