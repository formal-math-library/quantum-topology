/-
The side of the diagram in the capped surface as the punctured surface.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Nice.Cap

/-!
# The punctured surface as a side of the collar

The shift along the radii followed by the inclusion of the second piece carries the punctured
surface onto the side of the diagram in the capped surface.  The α-curves go to the lower circles
and each arc to the part of its glued arc on that side, which therefore is connected.

## Main definitions

* `FloerTheory.BorderedUniqueness.Nice.sideMap`: the homeomorphism onto that side.

## Main results

* `FloerTheory.BorderedUniqueness.Nice.sideMap_mem_lower_iff`: it carries the curves.
* `FloerTheory.BorderedUniqueness.Nice.sideMap_polar`: it near the puncture.
-/

open Set Filter Metric Manifold3 BorderedFloer BorderedFloer.Gluing
open BorderedFloer.AnalyticDiagramTest
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness.Nice

section Radial

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- An arc is made of radii. -/
theorem isRadial_arc (i : Fin (2 * k)) : IsRadial H (range (H.arc i)) := by
  intro z hz hz0 c hc hcz
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  rw [H.arc_rays i _ hcz, H.arc_rays i _ hz]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, Complex.ofReal_mul,
    mul_assoc, mul_eq_zero, hc', false_or, mul_right_inj' hc']

/-- An arc without the puncture is connected. -/
theorem isPreconnected_arc (i : Fin (2 * k)) :
    IsPreconnected (range (H.arc i) \ {H.puncture}) := by
  obtain ⟨he, h1, -, -⟩ := H.arc_spec.1 i
  have h : H.arc i '' {(1 : Circle)}ᶜ = range (H.arc i) \ {H.puncture} := by
    rw [image_compl_eq_range_sdiff_image he.injective, image_singleton, h1]
  rw [← h]
  refine IsPreconnected.image ?_ _ he.continuous.continuousOn
  have himage : ({(1 : Circle)}ᶜ : Set Circle) = Circle.exp '' Ioo 0 (2 * Real.pi) := by
    refine subset_antisymm (fun u hu => ?_) ?_
    · refine ⟨toIocMod Real.two_pi_pos 0 (Complex.arg u), ?_, ?_⟩
      · have hmem := toIocMod_mem_Ioc Real.two_pi_pos 0 (Complex.arg (u : ℂ))
        rw [zero_add] at hmem
        refine ⟨hmem.1, hmem.2.lt_of_ne fun h2 => hu ?_⟩
        rw [mem_singleton_iff, ← Circle.exp_arg u, Circle.exp_eq_one]
        refine ⟨toIocDiv Real.two_pi_pos 0 (Complex.arg (u : ℂ)) + 1, ?_⟩
        have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 (Complex.arg (u : ℂ))
        rw [h2, zsmul_eq_mul] at this
        push_cast
        linarith
      · rw [Circle.exp_eq_exp.2 ⟨-toIocDiv Real.two_pi_pos 0 (Complex.arg (u : ℂ)), ?_⟩,
          Circle.exp_arg]
        have := toIocMod_add_toIocDiv_zsmul Real.two_pi_pos 0 (Complex.arg (u : ℂ))
        rw [zsmul_eq_mul] at this
        push_cast
        linarith
    · rintro _ ⟨θ, hθ, rfl⟩ h
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
      have h0 : (0 : ℝ) < m := by nlinarith [hθ.1, Real.pi_pos]
      have h1 : (m : ℝ) < 1 := by nlinarith [hθ.2, Real.pi_pos]
      have : (0 : ℤ) < m ∧ m < 1 := ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
      omega
  rw [himage]
  exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

end Radial

variable (H : AnalyticBorderedDiagram torusCircle) {ρ : ℝ}

/-- The punctured surface onto the side of the diagram: along the radii, then into the capped
surface. -/
def sideMap (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) :
    OpenPartialHomeomorph H.Surface (GluedSurface cap H) where
  toFun := right cap H ∘ shift H ρ
  invFun := unshift H ρ ∘ (right cap H).symm
  source := {H.puncture}ᶜ
  target := outer H
  map_source' _ hx := ⟨_, shift_mem H hρ hx, rfl⟩
  map_target' := by
    rintro _ ⟨y, hy, rfl⟩
    show unshift H ρ ((right cap H).symm (right cap H y)) ∈ _
    rw [(right cap H).left_inv (outside_subset_source H hy)]
    exact unshift_ne H hρ hy
  left_inv' x hx := by
    show unshift H ρ ((right cap H).symm (right cap H (shift H ρ x))) = x
    rw [(right cap H).left_inv (outside_subset_source H (shift_mem H hρ hx))]
    exact congrArg Subtype.val ((shiftHomeomorph H hρ).symm_apply_apply ⟨x, hx⟩)
  right_inv' := by
    rintro _ ⟨y, hy, rfl⟩
    show right cap H (shift H ρ (unshift H ρ ((right cap H).symm (right cap H y)))) = _
    rw [(right cap H).left_inv (outside_subset_source H hy)]
    exact congrArg (right cap H)
      (congrArg Subtype.val ((shiftHomeomorph H hρ).apply_symm_apply ⟨y, hy⟩))
  open_source := isOpen_compl_singleton
  open_target := isOpen_outer H
  continuousOn_toFun := (right cap H).continuousOn.comp (continuousOn_shift H hρ) fun _ hx =>
    outside_subset_source H (shift_mem H hρ hx)
  continuousOn_invFun := (continuousOn_unshift H hρ).comp ((right cap H).continuousOn_symm.mono
    (image_subset_iff.2 fun _ hy => (right cap H).map_source (outside_subset_source H hy)))
    (by
      rintro _ ⟨y, hy, rfl⟩
      rwa [(right cap H).left_inv (outside_subset_source H hy)])

variable (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1)

theorem sideMap_source : (sideMap H hρ).source = {H.puncture}ᶜ := rfl

theorem sideMap_target : (sideMap H hρ).target = outer H := rfl

theorem sideMap_apply (x : H.Surface) : sideMap H hρ x = right cap H (shift H ρ x) := rfl

/-- The α-curves go to the lower circles. -/
theorem sideMap_mem_lower_iff {x : H.Surface} (hx : x ≠ H.puncture) :
    sideMap H hρ x ∈ circleSet (lowerCircle cap H) ↔ x ∈ H.alphaSet := by
  rw [sideMap_apply, right_mem_lower_iff cap H
    fun h => shift_mem H hρ hx (image_mono ball_subset_closedBall h)]
  exact shift_mem_iff H hρ (alphaSet_radial H) hx

/-- An arc goes to its glued arc. -/
theorem sideMap_mem_gluedArc_iff {x : H.Surface} (hx : x ≠ H.puncture) (i : Fin (2 * 1)) :
    sideMap H hρ x ∈ gluedArc cap H i ↔ x ∈ range (H.arc i) := by
  have hb : shift H ρ x ∉ H.endChart.symm '' ball 0 (1 / 2) :=
    fun h => shift_mem H hρ hx (image_mono ball_subset_closedBall h)
  rw [← shift_mem_iff H hρ (isRadial_arc H i) hx, sideMap_apply]
  exact ⟨mem_arc_of_right cap H hb,
    fun h => (mem_gluedArc_iff cap H i _).2 (.inr (.inl ⟨_, ⟨h, hb⟩, rfl⟩))⟩

/-- A set on the side of the diagram is the image of the points that go into it. -/
theorem image_sideMap_preimage {s : Set (GluedSurface cap H)} :
    sideMap H hρ '' ({H.puncture}ᶜ ∩ sideMap H hρ ⁻¹' s) = outer H ∩ s :=
  (sideMap H hρ).image_source_inter_eq' _ |>.trans (by
    ext z
    refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, ?_⟩⟩
    · simpa [(sideMap H hρ).right_inv h.1] using h.2
    · simpa [(sideMap H hρ).right_inv h.1] using h.2)

/-- A glued arc is connected on the side of the diagram. -/
theorem isPreconnected_gluedArc_inter_outer (i : Fin (2 * 1)) :
    IsPreconnected (gluedArc cap H i ∩ outer H) := by
  have hρ : (3 / 4 : ℝ) ∈ Ioo (1 / 2 : ℝ) 1 := by norm_num
  have h : sideMap H hρ '' (range (H.arc i) \ {H.puncture}) = gluedArc cap H i ∩ outer H := by
    rw [inter_comm (gluedArc cap H i), ← image_sideMap_preimage H hρ]
    congr 1
    ext x
    exact ⟨fun h => ⟨h.2, (sideMap_mem_gluedArc_iff H hρ h.2 i).2 h.1⟩,
      fun h => ⟨(sideMap_mem_gluedArc_iff H hρ h.1 i).1 h.2, h.1⟩⟩
  rw [← h]
  exact (isPreconnected_arc H i).image _
    ((sideMap H hρ).continuousOn.mono fun x hx => hx.2)

/-- On a radius up to `ρ` the side map moves the radius affinely beyond `1/2`. -/
theorem sideMap_polar {t : ℝ} (ht : t ∈ Ioc 0 ρ) {e : ℂ} (he : ‖e‖ = 1) :
    sideMap H hρ (H.endChart.symm ((t : ℂ) * e)) =
      right cap H (H.endChart.symm (((1 / 2 + t * ((ρ - 1 / 2) / ρ) : ℝ) : ℂ) * e)) := by
  have hn : ‖(t : ℂ) * e‖ = t := by
    rw [norm_mul, he, mul_one, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
  have htg := mem_endChart_target H (hn.trans_lt (ht.2.trans_lt hρ.2))
  rw [sideMap_apply, shift, if_pos (H.endChart.map_target htg), H.endChart.right_inv htg, hn,
    ← mul_shiftScale hρ.1 ht, Complex.ofReal_mul]
  ring_nf

end FloerTheory.BorderedUniqueness.Nice
