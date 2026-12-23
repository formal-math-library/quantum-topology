/-
Values of a local cocycle on families of loops and on a punctured disc.
-/
import Canon.Lemmas.FloerAnalysis.MOV.CocycleKilled
import Canon.Lemmas.FurtherProofs.ContactClass.DualCore.Tube

/-!
# Families of loops and punctured discs

The value of a local cocycle on a loop of a continuous family changes by conjugation with the
cocycle along the base points.  Values that follow a cocycle near the puncture of a punctured disc
extend to the whole disc, along the radii.

## Main results

* `FurtherProofs.ContactClass.DualCore.follows_holonomy_family`.
* `FurtherProofs.ContactClass.DualCore.exists_follows_punctured`.
-/

open Set Filter Topology Function IsLocalCocycle

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- The values on a family of loops follow the cocycle by conjugation. -/
theorem follows_holonomy_family {X G Z : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace Z]
    {φ : X → X → G} (hφ : IsLocalCocycle φ) {f : Z → X} {l : ∀ z, Path (f z) (f z)}
    (hl : Continuous fun q : Z × unitInterval => l q.1 q.2) :
    Follows (fun x y => MulAut.conj (φ x y)) f
      fun z => hφ.holonomy (f z) (Path.Homotopic.Quotient.mk (l z)) := by
  have := FloerAnalysis.locallyConnectedSpace_unitInterval
  intro z₀
  have hf : Continuous f := by
    simpa [comp_def] using hl.comp (Continuous.prodMk_left (0 : unitInterval))
  obtain ⟨W, hW, hWo, hz₀⟩ := eventually_nhds_iff.1 ((hf.tendsto z₀).eventually (hφ.trans (f z₀)))
  choose ν hν hν0 using fun z => hφ.exists_follows (l z).continuous (φ (f z₀) (f z))⁻¹
  have hall : Follows φ (fun q : W × unitInterval => l q.1 q.2) fun q => ν q.1 q.2 := by
    refine hφ.follows_prod_of_row (s₀ := (0 : unitInterval))
      (hl.comp (f := fun q : W × unitInterval => (q.1.1, q.2)) (by fun_prop)) (fun z => hν z)
      fun z => ?_
    filter_upwards [((hf.comp continuous_subtype_val).tendsto z).eventually (hW z z.2)] with w hw
    simp only [comp_apply] at hw
    simp [hν0, hw]
  have hend := (hall.comp (f := fun z : W => (z, (1 : unitInterval))) (by fun_prop)) ⟨z₀, hz₀⟩
  have hval : ∀ z, hφ.holonomy (f z) (Path.Homotopic.Quotient.mk (l z)) = ν z 1 * (ν z 0)⁻¹ := by
    intro z
    rw [hφ.holonomy_eq (l z) (fun t => (ν z t)⁻¹) fun t => (hν z t).mono fun s hs => ?_, inv_inv]
    simp only [hs, smul_eq_mul, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [← map_nhds_subtype_coe_eq_nhds hz₀ (hWo.mem_nhds hz₀), eventually_map]
  filter_upwards [hend] with z hz
  simp only [comp_apply, Path.target, smul_eq_mul] at hz
  rw [hval, hval, hz, hν0, hν0, hφ.self]
  simp [mul_assoc]

/-- Values near the puncture extend to the punctured disc. -/
theorem exists_follows_punctured {X G Z : Type*} [TopologicalSpace X] [Group G] [MulAction G Z]
    {φ : X → X → G} (hφ : IsLocalCocycle φ) {f : PuncturedDisc → X} (hf : Continuous f) {r : ℝ}
    (hr : 0 < r) {b₀ : PuncturedDisc → Z}
    (hb₀ : ∀ z : PuncturedDisc, ‖(z : ℂ)‖ < r → ∀ᶠ z' in 𝓝 z, b₀ z = φ (f z) (f z') • b₀ z') :
    ∃ b, Follows φ f b ∧ ∀ z : PuncturedDisc, ‖(z : ℂ)‖ < r → b z = b₀ z := by
  have := FloerAnalysis.locallyConnectedSpace_unitInterval
  -- the segment from the small disc to a point
  let ρ : PuncturedDisc × unitInterval → ℝ := fun q =>
    (1 - q.2) * min 1 (r / 2 / ‖(q.1 : ℂ)‖) + q.2
  have hz : ∀ z : PuncturedDisc, 0 < ‖(z : ℂ)‖ := fun z => norm_pos_iff.2 z.2.2
  have hm : ∀ z : PuncturedDisc, 0 < min 1 (r / 2 / ‖(z : ℂ)‖) := fun z =>
    lt_min one_pos (div_pos (half_pos hr) (hz z))
  have hρ0 : ∀ q, 0 < ρ q := fun ⟨z, t⟩ => by
    rcases t.2.1.eq_or_lt with h | h
    · simpa [ρ, ← h] using hm z
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) (hm z).le) h
  have hρ1 : ∀ q, ρ q ≤ 1 := fun ⟨z, t⟩ => by
    have := mul_le_of_le_one_right (sub_nonneg.2 t.2.2) (min_le_left 1 (r / 2 / ‖(z : ℂ)‖))
    simp only [ρ]
    linarith
  have hn : ∀ q, ‖(ρ q : ℂ) * (q.1 : ℂ)‖ ≤ ‖(q.1 : ℂ)‖ := fun q => by
    rw [norm_mul, Complex.norm_of_nonneg (hρ0 q).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (hρ1 q)
  let c : PuncturedDisc × unitInterval → PuncturedDisc := fun q =>
    ⟨ρ q * q.1, (hn q).trans q.1.2.1, mul_ne_zero (by exact_mod_cast (hρ0 q).ne') q.1.2.2⟩
  have hc : Continuous c := by
    refine Continuous.subtype_mk (.mul (Complex.continuous_ofReal.comp ?_) (by fun_prop)) _
    have : Continuous fun q : PuncturedDisc × unitInterval => r / 2 / ‖(q.1 : ℂ)‖ :=
      continuous_const.div (by fun_prop) fun q => (hz q.1).ne'
    fun_prop
  have hc0 : ∀ z, ‖(c (z, 0) : ℂ)‖ < r := fun z => by
    show ‖(ρ (z, 0) : ℂ) * (z : ℂ)‖ < r
    rw [norm_mul, Complex.norm_of_nonneg (hρ0 _).le]
    calc ρ (z, 0) * ‖(z : ℂ)‖ ≤ r / 2 / ‖(z : ℂ)‖ * ‖(z : ℂ)‖ := by
          gcongr
          simp [ρ]
      _ = r / 2 := div_mul_cancel₀ _ (hz z).ne'
      _ < r := half_lt_self hr
  have hc1 : ∀ z, c (z, 1) = z := fun z => Subtype.ext (by simp [c, ρ])
  choose ν hν hν0 using fun z =>
    hφ.exists_follows (γ := fun t => f (c (z, t))) (by fun_prop) (b₀ (c (z, 0)))
  have hall : Follows φ (f ∘ c) fun q => ν q.1 q.2 := by
    refine hφ.follows_prod_of_row (s₀ := (0 : unitInterval)) (hf.comp hc) hν fun z => ?_
    simp only [hν0]
    exact ((hc.comp (Continuous.prodMk_left (0 : unitInterval))).tendsto z).eventually
      (hb₀ _ (hc0 z))
  refine ⟨fun z => ν z 1, ?_, fun z hzr => ?_⟩
  · simpa [comp_def, hc1] using
      hall.comp (f := fun z : PuncturedDisc => (z, (1 : unitInterval))) (by fun_prop)
  · have h : Follows φ (fun t => f (c (z, t))) fun t => b₀ (c (z, t)) := fun t =>
      ((hc.comp (Continuous.prodMk_right z)).tendsto t).eventually
        (hb₀ _ ((hn (z, t)).trans_lt hzr))
    simpa [hc1] using congrFun ((hν z).eq h (hν0 z)) 1

end FurtherProofs.ContactClass.DualCore

end
