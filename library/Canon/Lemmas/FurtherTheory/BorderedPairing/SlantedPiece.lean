/-
The inner piece of the solid torus in sheared coordinates.
-/
import Canon.Lemmas.BorderedFloer.DiagonalDiagram
import Canon.Lemmas.FurtherTheory.BorderedPairing.Shear
import Canon.Lemmas.Manifold3.Handlebody

/-!
# The inner piece after a shear

The shear of the solid torus moves the wall of the standard diagram, and with it the piece inside
the wall.  The new piece is the old one with its radii rescaled, so it is again a handlebody of
genus one.

## Main results

* `BorderedFloer.SolidModel.exists_homeomorph_image_innerPiece`: the new piece is a handlebody.
* `BorderedFloer.SolidModel.exists_diagonal_disc`: the diagonal circle bounds a disc in it.
-/

open scoped Manifold ContDiff Real Topology
open Set Complex ComplexConjugate Module
open BorderedFloer.AnalyticDiagramTest (diagonal)

noncomputable section

namespace BorderedFloer.SolidModel

/-- The wall in sheared coordinates. -/
def slantedWall (y : SolidModel) : ℝ := wall (shear 1 y)

/-- The wall does not meet the core. -/
theorem wall_pos (y : SolidModel) : 0 < wall y := by linarith [(wall_mem y).1]

/-- The direction of a number in the coordinates of the distance. -/
theorem inv_norm_mul_smul {c : ℝ} (hc : 0 < c) (w : ℂ) :
    ((‖(c : ℂ) * w‖⁻¹ : ℝ) : ℂ) * ((c : ℂ) * w) = ((‖w‖⁻¹ : ℝ) : ℂ) * w := by
  rw [norm_mul, norm_real, Real.norm_of_nonneg hc.le, mul_inv, mul_comm c⁻¹, ofReal_mul, mul_assoc,
    ← mul_assoc ((c⁻¹ : ℝ) : ℂ), ← ofReal_mul, inv_mul_cancel₀ hc.ne', ofReal_one, one_mul]

/-- The wall depends only on the angles. -/
theorem wall_congr {y y' : SolidModel} {c : ℝ} (hc : 0 < c) (h1 : (coe y').1 = (c : ℂ) * (coe y).1)
    (h2 : (coe y').2 = (coe y).2) : wall y' = wall y ∧ slantedWall y' = slantedWall y := by
  have key : ∀ z z' : SolidModel, (coe z').1 = (c : ℂ) * (coe z).1 → (coe z').2 = (coe z).2 →
      wall z' = wall z := fun z z' h h' => by
    rw [wall, wall, angleDist, angleDist, h, h', inv_norm_mul_smul hc]
  refine ⟨key _ _ h1 h2, key _ _ ?_ ?_⟩
  · rw [coe_shear, coe_shear]
    exact h1
  · rw [coe_shear, coe_shear]
    simp only [h1, h2, direction_smul hc]

/-- The points inside the sheared wall. -/
theorem image_innerPiece : shear (-1) '' innerPiece = {y | ‖(coe y).1‖ ≤ slantedWall y} := by
  ext y
  rw [Equiv.image_eq_preimage_symm, shear_symm, neg_neg]
  change ‖(coe (shear 1 y)).1‖ ≤ wall (shear 1 y) ↔ _
  rw [coe_shear]
  rfl

/-- The point with its radius rescaled from the wall to the sheared wall. -/
def rescale (y : SolidModel) : SolidModel :=
  point (((slantedWall y / wall y : ℝ) : ℂ) * (coe y).1, (coe y).2)

/-- The factor is positive and at most two. -/
theorem ratio_mem (y : SolidModel) :
    0 < slantedWall y / wall y ∧ slantedWall y / wall y ≤ 2 := by
  refine ⟨div_pos (wall_pos _) (wall_pos _), (div_le_iff₀ (wall_pos _)).2 ?_⟩
  linarith [(wall_mem y).1, (wall_mem (shear 1 y)).2, show slantedWall y = wall (shear 1 y) from rfl]

/-- The pair of a rescaled point. -/
theorem coe_rescale {y : SolidModel} (hy : y ∈ innerPiece) :
    coe (rescale y) = (((slantedWall y / wall y : ℝ) : ℂ) * (coe y).1, (coe y).2) := by
  refine coe_point ⟨?_, norm_snd y⟩
  rw [norm_mul, norm_real, Real.norm_of_nonneg (ratio_mem y).1.le, div_mul_eq_mul_div,
    div_le_one (wall_pos y)]
  calc slantedWall y * ‖(coe y).1‖ ≤ 1 * wall y :=
        mul_le_mul (wall_mem _).2 hy (norm_nonneg _) zero_le_one
    _ = wall y := one_mul _

/-- Rescaling keeps the angles and carries the wall to the sheared wall. -/
theorem rescale_spec {y : SolidModel} (hy : y ∈ innerPiece) :
    slantedWall (rescale y) = slantedWall y ∧ ‖(coe (rescale y)).1‖ ≤ slantedWall (rescale y) ∧
      (‖(coe (rescale y)).1‖ = slantedWall (rescale y) ↔ ‖(coe y).1‖ = wall y) := by
  have hc := coe_rescale hy
  have hs : slantedWall (rescale y) = slantedWall y :=
    (wall_congr (ratio_mem y).1 (by rw [hc]) (by rw [hc])).2
  have hn : ‖(coe (rescale y)).1‖ = slantedWall y * (‖(coe y).1‖ / wall y) := by
    rw [hc, norm_mul, norm_real, Real.norm_of_nonneg (ratio_mem y).1.le]
    ring
  have hp : 0 < slantedWall y := wall_pos _
  refine ⟨hs, ?_, ?_⟩
  · rw [hn, hs]
    exact mul_le_of_le_one_right hp.le ((div_le_one (wall_pos y)).2 hy)
  · rw [hn, hs, mul_eq_left₀ hp.ne', div_eq_one_iff_eq (wall_pos y).ne']

/-- Off the core the two walls vary continuously. -/
theorem continuousAt_walls {y : SolidModel} (hy : (coe y).1 ≠ 0) :
    ContinuousAt wall y ∧ ContinuousAt slantedWall y := by
  have key : ∀ z : SolidModel, (coe z).1 ≠ 0 → ContinuousAt wall z := fun z hz =>
    continuousAt_const.sub
      (ContinuousAt.comp contDiff_depth.continuous.continuousAt (continuousAt_angleDist hz))
  exact ⟨key y hy, ContinuousAt.comp (key _ (by rw [coe_shear]; exact hy))
    (preservesAt_shear 1 hy).1.continuousAt⟩

/-- On the inner piece rescaling is continuous. -/
theorem continuous_rescale : Continuous fun y : innerPiece => rescale y := by
  rw [isEmbedding_coe.continuous_iff, show coe ∘ (fun y : innerPiece => rescale y) =
    fun y : innerPiece => (((slantedWall y / wall y : ℝ) : ℂ) * (coe (y : SolidModel)).1,
      (coe (y : SolidModel)).2) from funext fun y => coe_rescale y.2]
  have h1 : Continuous fun y : innerPiece => (coe (y : SolidModel)).1 :=
    continuous_fst.comp (continuous_coe.comp continuous_subtype_val)
  refine Continuous.prodMk (continuous_iff_continuousAt.2 fun y => ?_)
    (continuous_snd.comp (continuous_coe.comp continuous_subtype_val))
  by_cases hy : (coe (y : SolidModel)).1 = 0
  · rw [ContinuousAt, hy, mul_zero]
    refine squeeze_zero_norm (a := fun y : innerPiece => 2 * ‖(coe (y : SolidModel)).1‖)
      (fun z => ?_) ?_
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (ratio_mem _).1.le]
      exact mul_le_mul_of_nonneg_right (ratio_mem _).2 (norm_nonneg _)
    · have h2 : Continuous fun y : innerPiece => 2 * ‖(coe (y : SolidModel)).1‖ :=
        continuous_const.mul h1.norm
      simpa [hy] using h2.tendsto y
  · obtain ⟨hw, hs⟩ := continuousAt_walls hy
    exact (continuous_ofReal.continuousAt.comp ((hs.comp continuousAt_subtype_val).div
      (hw.comp continuousAt_subtype_val) (wall_pos _).ne')).mul h1.continuousAt

/-- **The inner piece after a shear is a handlebody of genus one.** -/
theorem exists_homeomorph_image_innerPiece :
    ∃ f : (shear (-1) '' innerPiece : Set SolidModel) ≃ₜ Manifold3.handlebody 1,
      ∀ y : (shear (-1) '' innerPiece : Set SolidModel),
        ‖(coe (y : SolidModel)).1‖ = slantedWall y ↔
          (f y : ℂ × ℝ) ∈ frontier (Manifold3.handlebody 1) := by
  obtain ⟨f, hf⟩ := exists_homeomorph_innerPiece
  have : CompactSpace (Manifold3.handlebody 1) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody 1)
  have : CompactSpace innerPiece := f.symm.compactSpace
  have hmem : ∀ y : innerPiece, rescale y ∈ shear (-1) '' innerPiece := fun y => by
    rw [image_innerPiece]
    exact (rescale_spec y.2).2.1
  let R : innerPiece → (shear (-1) '' innerPiece : Set SolidModel) := fun y => ⟨rescale y, hmem y⟩
  have hb : Function.Bijective R := by
    refine ⟨fun y y' h => ?_, fun y => ?_⟩
    · have h' : coe (rescale y) = coe (rescale y') := congrArg coe (congrArg Subtype.val h)
      rw [coe_rescale y.2, coe_rescale y'.2, Prod.mk.injEq] at h'
      obtain ⟨h1, h2⟩ := h'
      set c := slantedWall (y : SolidModel) / wall y
      set c' := slantedWall (y' : SolidModel) / wall y'
      have hc : 0 < c := (ratio_mem _).1
      have hc' : 0 < c' := (ratio_mem _).1
      have e1 : (coe (y : SolidModel)).1 = ((c⁻¹ * c' : ℝ) : ℂ) * (coe (y' : SolidModel)).1 := by
        rw [ofReal_mul, mul_assoc, ← h1, ← mul_assoc, ← ofReal_mul, inv_mul_cancel₀ hc.ne',
          ofReal_one, one_mul]
      obtain ⟨e2, e3⟩ := wall_congr (mul_pos (inv_pos.2 hc) hc') e1 h2
      have e4 : c = c' := by simp only [c, c', e2, e3]
      rw [e4, inv_mul_cancel₀ hc'.ne', ofReal_one, one_mul] at e1
      exact Subtype.ext (isEmbedding_coe.injective (Prod.ext e1 h2))
    · obtain ⟨y, hy⟩ := y
      have hy' := hy
      rw [image_innerPiece] at hy'
      have hp : 0 < slantedWall y := wall_pos _
      have hc : 0 < wall y / slantedWall y := div_pos (wall_pos y) hp
      have hn : ‖((wall y / slantedWall y : ℝ) : ℂ) * (coe y).1‖ ≤ wall y := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hc.le, div_mul_eq_mul_div,
          div_le_iff₀ hp]
        exact mul_le_mul_of_nonneg_left hy' (wall_pos y).le
      have hz : coe (point (((wall y / slantedWall y : ℝ) : ℂ) * (coe y).1, (coe y).2)) =
          (((wall y / slantedWall y : ℝ) : ℂ) * (coe y).1, (coe y).2) :=
        coe_point ⟨hn.trans (wall_mem y).2, norm_snd y⟩
      set z := point (((wall y / slantedWall y : ℝ) : ℂ) * (coe y).1, (coe y).2)
      obtain ⟨e1, e2⟩ := wall_congr (y := y) (y' := z) hc (by rw [hz]) (by rw [hz])
      have hzi : z ∈ innerPiece := by
        change ‖(coe z).1‖ ≤ wall z
        rw [e1, hz]
        exact hn
      refine ⟨⟨z, hzi⟩, Subtype.ext (isEmbedding_coe.injective ?_)⟩
      change coe (rescale z) = coe y
      rw [coe_rescale hzi, e1, e2, hz]
      refine Prod.ext ?_ rfl
      change ((slantedWall y / wall y : ℝ) : ℂ) * (((wall y / slantedWall y : ℝ) : ℂ) * _) = _
      rw [← mul_assoc, ← ofReal_mul, div_mul_div_cancel₀ (wall_pos y).ne', div_self hp.ne',
        ofReal_one, one_mul]
  let e : innerPiece ≃ₜ (shear (-1) '' innerPiece : Set SolidModel) :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective R hb)
      (continuous_rescale.subtype_mk hmem)
  refine ⟨e.symm.trans f, fun y => ?_⟩
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_apply, ← hf y]
  exact (rescale_spec y.2).2.2

/-- The diagonal circle stays away from the puncture. -/
theorem one_le_torusDist_neg {u : ℂ} : 1 ≤ torusDist u (-u) := by
  rw [torusDist, neg_re, Real.arccos_neg]
  refine Real.one_le_sqrt.2 ?_
  nlinarith [Real.pi_gt_three, sq_nonneg (2 * Real.arccos u.re - π)]

/-- **The diagonal circle bounds a disc** inside the sheared wall. -/
theorem exists_diagonal_disc : ∃ F : Metric.closedBall (0 : ℂ) 1 → SolidModel,
    Topology.IsEmbedding F ∧ range F ⊆ shear (-1) '' innerPiece ∧
      (∀ z, ‖(coe (F z)).1‖ = slantedWall (F z) ↔ ‖(z : ℂ)‖ = 1) ∧
      F '' {z | ‖(z : ℂ)‖ = 1} = (fun q => shear (-1) (wallMap q)) '' range diagonal := by
  let F : Metric.closedBall (0 : ℂ) 1 → SolidModel := fun z => point ((((1 / 2 : ℝ)) : ℂ) * z, -1)
  have hF : ∀ z : Metric.closedBall (0 : ℂ) 1, coe (F z) = (((1 / 2 : ℝ) : ℂ) * z, -1) ∧
      ‖(coe (F z)).1‖ = ‖(z : ℂ)‖ / 2 ∧ slantedWall (F z) = 1 / 2 := fun z => by
    have hz := mem_closedBall_zero_iff.1 z.2
    have hn : ‖((1 / 2 : ℝ) : ℂ) * (z : ℂ)‖ = ‖(z : ℂ)‖ / 2 := by
      rw [norm_mul, norm_real, Real.norm_of_nonneg (by norm_num)]
      ring
    have he : coe (F z) = (((1 / 2 : ℝ) : ℂ) * z, -1) :=
      coe_point ⟨by rw [hn]; linarith, by simp⟩
    refine ⟨he, by rw [he]; exact hn, ?_⟩
    have hd : 1 ≤ angleDist (shear 1 (F z)) := by
      rw [angleDist, coe_shear, he, inv_norm_mul_smul (by norm_num), direction_smul (by norm_num),
        zpow_one, neg_one_mul]
      by_cases h0 : (z : ℂ) = 0
      · rw [h0, mul_zero, direction, if_pos rfl, torusDist]
        refine Real.one_le_sqrt.2 ?_
        simp only [neg_re, one_re, Real.arccos_neg_one]
        nlinarith [Real.pi_gt_three, sq_nonneg (Real.arccos (0 : ℂ).re)]
      · rw [direction, if_neg h0]
        exact one_le_torusDist_neg
    rw [slantedWall, wall, (depth_spec _).2.2.2.2 hd]
    norm_num
  have hcont : Continuous F := by
    rw [isEmbedding_coe.continuous_iff, show coe ∘ F = _ from funext fun z => (hF z).1]
    fun_prop
  have hinj : Function.Injective F := fun z z' h => Subtype.ext (by
    have h' := congrArg (fun y => (coe y).1) h
    simp only [(hF z).1, (hF z').1] at h'
    exact mul_left_cancel₀ (by norm_num) h')
  have hiff : ∀ z, ‖(coe (F z)).1‖ = slantedWall (F z) ↔ ‖(z : ℂ)‖ = 1 := fun z => by
    rw [(hF z).2.1, (hF z).2.2]
    constructor <;> intro h <;> linarith
  have hcirc : ∀ u : Circle, ∃ z : Metric.closedBall (0 : ℂ) 1, (z : ℂ) = u ∧
      shear (-1) (wallMap (diagonal u)) = F z := fun u => by
    have hpi : (((diagonal u).2 : Circle) : ℂ) = -(u : ℂ) := by
      change ((u * Circle.exp π : Circle) : ℂ) = _
      rw [Circle.coe_mul, Circle.coe_exp, exp_pi_mul_I, mul_neg_one]
    have h1 : coe (wallMap (diagonal u)) = (((1 / 2 : ℝ) : ℂ) * u, -(u : ℂ)) := by
      rw [coe_wallMap_of_one_le ?_, hpi]
      · rfl
      · rw [norm_lift, hpi]
        exact one_le_torusDist_neg
    refine ⟨⟨u, mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩, rfl,
      isEmbedding_coe.injective ?_⟩
    rw [coe_shear, (hF _).1, h1]
    refine Prod.ext rfl ?_
    change -(u : ℂ) * direction (((1 / 2 : ℝ) : ℂ) * u) ^ (-1 : ℤ) = -1
    rw [direction_smul (by norm_num), direction, if_neg u.coe_ne_zero, Circle.norm_coe, inv_one,
      ofReal_one, one_mul, zpow_neg_one, neg_mul, mul_inv_cancel₀ u.coe_ne_zero]
  refine ⟨F, (hcont.isClosedEmbedding hinj).isEmbedding, ?_, hiff, ?_⟩
  · rintro _ ⟨z, rfl⟩
    rw [image_innerPiece]
    change ‖(coe (F z)).1‖ ≤ slantedWall (F z)
    rw [(hF z).2.1, (hF z).2.2]
    linarith [mem_closedBall_zero_iff.1 z.2]
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨z', hz', h⟩ := hcirc ⟨z, mem_sphere_zero_iff_norm.2 hz⟩
      obtain rfl : z' = z := Subtype.ext hz'
      exact ⟨_, mem_range_self _, h⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      obtain ⟨z, hz, h⟩ := hcirc u
      exact ⟨z, by rw [mem_ofPred_eq, hz, Circle.norm_coe], h.symm⟩

end BorderedFloer.SolidModel
