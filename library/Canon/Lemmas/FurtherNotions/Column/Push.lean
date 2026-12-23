/-
The push of a three-manifold away from a cocore of the handle over a disc of a column.
-/
import Canon.Lemmas.FurtherNotions.Column.Basic
import Canon.Lemmas.Skein.Relative.CocorePush.Radial

/-!
# Pushing a three-manifold away from a cocore

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold and `w` a point of the open unit
disc.  The *cocore* over `w` is the segment `Φ ({w} × [3/4, 1])`.

`FurtherNotions.Column.pushMap Φ w τ`, for `0 ≤ τ < 1`, is the self-map of `W` which at every height
`t` of the column pushes the plane away from `w`, by the radial push `pushPlane w (τ χ(t))`, where
`χ` vanishes for `t ≤ 5/8` and is `1` for `t ≥ 3/4`.  It preserves the heights, it is the identity
at the heights up to `5/8` and outside the disc of radius `4` times `[0, 1]`, and it is a
diffeomorphism with inverse `FurtherNotions.Column.pullMap Φ w τ`.

## Main results

* `FurtherNotions.Column.pushMap_mem_outer`: the push keeps the complement of the open disc times
  `[0, 1]` in itself.
* `FurtherNotions.Column.pushMap_mem_outer_of_notMem_tube`: a point of the region with a dent outside
  the tube `closedBall w (2 (1 - τ)) × [3/4, 1]` around the cocore is pushed into the complement of
  the open disc times `[0, 1]`.
* `FurtherNotions.Column.pushMap_mem_diff_cocore`: the push keeps the complement of the cocore in the
  region with a dent in itself.
* `FurtherNotions.Column.IsColumn.contMDiff_pushMap_comp`, `contMDiff_pullMap_comp`: the pushes and
  their inverses are smooth in the parameters and the point together.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein.CocorePush

noncomputable section

namespace FurtherNotions.Column

/-! ### The cut-off in the height -/

/-- The cut-off in the height: a smooth function with values in `[0, 1]` which vanishes for
`t ≤ 5/8` and is `1` for `t ≥ 3/4`. -/
def heightCut (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * t - 5)

/-- The cut-off takes its values in `[0, 1]`. -/
theorem heightCut_mem (t : ℝ) : heightCut t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The cut-off vanishes at the heights up to `5/8`. -/
theorem heightCut_of_le {t : ℝ} (ht : t ≤ 5 / 8) : heightCut t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The cut-off is `1` at the heights from `3/4` on. -/
theorem heightCut_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : heightCut t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The cut-off is smooth. -/
theorem contDiff_heightCut : ContDiff ℝ ∞ heightCut :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- A parameter in `[0, c]` multiplied by the cut-off stays in `[0, c]`. -/
theorem mul_heightCut_mem_Icc {τ c : ℝ} (hτ : τ ∈ Icc (0 : ℝ) c) (t : ℝ) :
    τ * heightCut t ∈ Icc (0 : ℝ) c := by
  have h := heightCut_mem t
  exact ⟨mul_nonneg hτ.1 h.1, (mul_le_of_le_one_right hτ.1 h.2).trans hτ.2⟩

/-- A parameter in `[0, 1)` multiplied by the cut-off stays in `[0, 1)`. -/
theorem mul_heightCut_mem {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) (t : ℝ) :
    τ * heightCut t ∈ Ico (0 : ℝ) 1 := by
  have h := heightCut_mem t
  exact ⟨mul_nonneg hτ.1 h.1, (mul_le_of_le_one_right hτ.1 h.2).trans_lt hτ.2⟩

/-! ### The push and its inverse -/

section Push

variable {W : Type*} {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}
  {w : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}

/-- The push of `W` away from the cocore over `w`: at the height `t` of the column it is the
radial push `pushPlane w (τ * heightCut t)` of the plane, and outside the column it is the
identity. -/
def pushMap (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) (w : EuclideanSpace ℝ (Fin 2))
    (τ : ℝ) : W → W :=
  planeLift Φ fun p => pushPlane w (τ * heightCut p.2) p.1

/-- The inverse of the push: at the height `t` of the column it is the radial pull
`pullPlane w (τ * heightCut t)` of the plane. -/
def pullMap (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) (w : EuclideanSpace ℝ (Fin 2))
    (τ : ℝ) : W → W :=
  planeLift Φ fun p => pullPlane w (τ * heightCut p.2) p.1

/-- The push at a point of the column. -/
theorem pushMap_apply (hΦ : Injective Φ) (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × unitInterval) :
    pushMap Φ w τ (Φ p) = Φ (pushPlane w (τ * heightCut p.2) p.1, p.2) :=
  planeLift_apply hΦ _ p

/-- The push is the identity outside the column. -/
theorem pushMap_of_notMem (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) {x : W} (hx : x ∉ range Φ) :
    pushMap Φ w τ x = x :=
  planeLift_of_notMem _ hx

/-- Pushing and then pulling gives the identity. -/
theorem pullMap_pushMap (hΦ : Injective Φ) (w : EuclideanSpace ℝ (Fin 2))
    (hτ : τ ∈ Ico (0 : ℝ) 1) (x : W) : pullMap Φ w τ (pushMap Φ w τ x) = x :=
  planeLift_planeLift hΦ (fun p => pullPlane_pushPlane w (mul_heightCut_mem hτ _) p.1) x

/-- Pulling and then pushing gives the identity. -/
theorem pushMap_pullMap (hΦ : Injective Φ) (w : EuclideanSpace ℝ (Fin 2))
    (hτ : τ ∈ Ico (0 : ℝ) 1) (x : W) : pushMap Φ w τ (pullMap Φ w τ x) = x :=
  planeLift_planeLift hΦ (fun p => pushPlane_pullPlane w (mul_heightCut_mem hτ _) p.1) x

/-- The push with parameter `0` at a height is the identity. -/
theorem pushMap_of_mul_eq_zero (hΦ : Injective Φ) (w : EuclideanSpace ℝ (Fin 2)) {x : W}
    (h : τ * heightCut (height Φ x) = 0) : pushMap Φ w τ x = x :=
  planeLift_eq_self hΦ (by rw [h, pushPlane_zero])

/-- At the parameter `0` the push is the identity. -/
theorem pushMap_zero (hΦ : Injective Φ) (w : EuclideanSpace ℝ (Fin 2)) (x : W) :
    pushMap Φ w 0 x = x :=
  pushMap_of_mul_eq_zero hΦ w (zero_mul _)

/-- The push is the identity at the heights up to `5/8`. -/
theorem pushMap_of_le (hΦ : Injective Φ) (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) {x : W}
    (hx : height Φ x ≤ 5 / 8) : pushMap Φ w τ x = x :=
  pushMap_of_mul_eq_zero hΦ w (by rw [heightCut_of_le hx, mul_zero])

/-! ### The push and the region with a dent -/

/-- The tube around the cocore over `w`: the closed disc of radius `2 (1 - τ)` about `w`, times
`[3/4, 1]`.  The tubes shrink to the cocore as `τ` tends to `1`. -/
def tube (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) (w : EuclideanSpace ℝ (Fin 2)) (τ : ℝ) :
    Set W :=
  Φ '' (Metric.closedBall w (2 * (1 - τ)) ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})

/-- The points of the column in the tube around the cocore over `w`. -/
theorem apply_mem_tube_iff (hΦ : Injective Φ) {p : EuclideanSpace ℝ (Fin 2) × unitInterval} :
    Φ p ∈ tube Φ w τ ↔ ‖p.1 - w‖ ≤ 2 * (1 - τ) ∧ 3 / 4 ≤ (p.2 : ℝ) := by
  rw [tube, hΦ.mem_set_image, mem_prod, mem_closedBall_iff_norm, mem_ofPred_eq]

/-- The tubes decrease as the parameter increases. -/
theorem tube_subset_tube (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W)
    (w : EuclideanSpace ℝ (Fin 2)) {τ τ' : ℝ} (h : τ ≤ τ') : tube Φ w τ' ⊆ tube Φ w τ :=
  image_mono (prod_mono (Metric.closedBall_subset_closedBall (by linarith)) subset_rfl)

/-- The push keeps the complement of the open disc times `[0, 1]` in itself. -/
theorem pushMap_mem_outer (hΦ : Injective Φ) (hw : ‖w‖ < 1) (hτ : τ ∈ Ico (0 : ℝ) 1) {x : W}
    (hx : x ∈ outer Φ) : pushMap Φ w τ x ∈ outer Φ := by
  by_cases hr : x ∈ range Φ
  · obtain ⟨p, rfl⟩ := hr
    rw [pushMap_apply hΦ, apply_mem_outer_iff hΦ]
    exact one_le_norm_pushPlane hw (mul_heightCut_mem hτ _) ((apply_mem_outer_iff hΦ).1 hx)
  · rwa [pushMap_of_notMem w τ hr]

/-- A point of the region with a dent outside the tube around the cocore is pushed into the
complement of the open disc times `[0, 1]`. -/
theorem pushMap_mem_outer_of_notMem_tube (hΦ : Injective Φ) (hw : ‖w‖ < 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) {x : W} (hx : x ∈ dented Φ) (hxt : x ∉ tube Φ w τ) :
    pushMap Φ w τ x ∈ outer Φ := by
  by_cases hout : x ∈ outer Φ
  · exact pushMap_mem_outer hΦ hw hτ hout
  · obtain ⟨p, -, rfl⟩ := not_not.1 hout
    have ht : 3 / 4 ≤ (p.2 : ℝ) :=
      ((apply_mem_dented_iff hΦ).1 hx).resolve_left fun h => hout ((apply_mem_outer_iff hΦ).2 h)
    have hvw : 2 * (1 - τ) < ‖p.1 - w‖ :=
      not_le.1 fun h => hxt ((apply_mem_tube_iff hΦ).2 ⟨h, ht⟩)
    rw [pushMap_apply hΦ, heightCut_of_ge ht, mul_one, apply_mem_outer_iff hΦ]
    exact (one_lt_norm_pushPlane hw hτ hvw).le

/-- The push keeps the complement of the cocore in the region with a dent in itself. -/
theorem pushMap_mem_diff_cocore (hΦ : Injective Φ) (hw : ‖w‖ < 1) (hτ : τ ∈ Ico (0 : ℝ) 1) {x : W}
    (hx : x ∈ dented Φ \ cocore Φ w) : pushMap Φ w τ x ∈ dented Φ \ cocore Φ w := by
  by_cases hout : x ∈ outer Φ
  · have h1 := pushMap_mem_outer hΦ hw hτ hout
    refine ⟨Or.inl h1, fun hc => ?_⟩
    obtain ⟨p, hp, hpx⟩ := hc
    rw [← hpx, apply_mem_outer_iff hΦ, mem_singleton_iff.1 hp.1] at h1
    linarith
  · obtain ⟨p, -, rfl⟩ := not_not.1 hout
    have ht : 3 / 4 ≤ (p.2 : ℝ) :=
      ((apply_mem_dented_iff hΦ).1 hx.1).resolve_left fun h =>
        hout ((apply_mem_outer_iff hΦ).2 h)
    have hvw : p.1 ≠ w := fun h => hx.2 ((apply_mem_cocore_iff hΦ).2 ⟨h, ht⟩)
    rw [pushMap_apply hΦ]
    exact ⟨(apply_mem_dented_iff hΦ).2 (Or.inr ht), fun hc =>
      pushPlane_ne (mul_heightCut_mem hτ _) hvw ((apply_mem_cocore_iff hΦ).1 hc).1⟩

end Push

/-! ### Smoothness -/

section Smooth

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W} {w : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}

namespace IsColumn

/-- The pushes away from a moving cocore are smooth in the time and the point together: the
centre `γ u` stays in the closed unit disc and the parameter `θ u` in a compact part of
`[0, 1)`. -/
theorem contMDiff_pushMap_comp (hΦ : IsColumn I Φ) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ ∞ γ) (hγ1 : ∀ u, ‖γ u‖ ≤ 1) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) {c : ℝ}
    (hc : c < 1) (hθc : ∀ u, θ u ∈ Icc (0 : ℝ) c) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × W => pushMap Φ (γ p.1) (θ p.1) p.2) := by
  have hθ' : ∀ v : ℝ × ℝ, θ v.1 * heightCut v.2 ∈ Icc (0 : ℝ) c := fun v =>
    mul_heightCut_mem_Icc (hθc v.1) v.2
  have hh : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) =>
      pushPlane (γ z.1.1) (θ z.1.1 * heightCut z.1.2) z.2 :=
    contDiff_pushPlane_comp (V := ℝ × ℝ) (γ := fun v => γ v.1)
      (θ := fun v => θ v.1 * heightCut v.2) (hγ.comp contDiff_fst)
      ((hθ.comp contDiff_fst).mul (contDiff_heightCut.comp contDiff_snd)) hc hθ'
  refine hΦ.contMDiff_planeLift (V := ℝ) (K := Metric.closedBall 0 4)
    (G := fun q => pushPlane (γ q.1) (θ q.1 * heightCut q.2.2) q.2.1)
    (hh.comp ((contDiff_fst.prodMk contDiff_snd.snd).prodMk contDiff_snd.fst))
    (isCompact_closedBall 0 4) fun u q t hq => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
  refine pushPlane_of_le_norm_sub ⟨(hθ' (u, t)).1, (hθ' (u, t)).2.trans_lt hc⟩ ?_
  have h1 := norm_sub_norm_le q (γ u)
  have h2 := hγ1 u
  linarith

/-- The inverses of the pushes away from a moving cocore are smooth in the time and the point
together. -/
theorem contMDiff_pullMap_comp (hΦ : IsColumn I Φ) {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : ContDiff ℝ ∞ γ) (hγ1 : ∀ u, ‖γ u‖ ≤ 1) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × W => pullMap Φ (γ p.1) (θ p.1) p.2) := by
  have hh : ContDiff ℝ ∞ fun z : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) =>
      pullPlane (γ z.1.1) (θ z.1.1 * heightCut z.1.2) z.2 :=
    contDiff_pullPlane_comp (V := ℝ × ℝ) (γ := fun v => γ v.1)
      (θ := fun v => θ v.1 * heightCut v.2) (hγ.comp contDiff_fst)
      ((hθ.comp contDiff_fst).mul (contDiff_heightCut.comp contDiff_snd))
  refine hΦ.contMDiff_planeLift (V := ℝ) (K := Metric.closedBall 0 4)
    (G := fun q => pullPlane (γ q.1) (θ q.1 * heightCut q.2.2) q.2.1)
    (hh.comp ((contDiff_fst.prodMk contDiff_snd.snd).prodMk contDiff_snd.fst))
    (isCompact_closedBall 0 4) fun u q t hq => ?_
  rw [Metric.mem_closedBall, dist_zero_right, not_le] at hq
  refine pullPlane_of_le_norm_sub _ ?_
  have h1 := norm_sub_norm_le q (γ u)
  have h2 := hγ1 u
  linarith

/-- The push away from a cocore is smooth. -/
theorem contMDiff_pushMap (hΦ : IsColumn I Φ) (hw : ‖w‖ ≤ 1) (hτ : τ ∈ Ico (0 : ℝ) 1) :
    ContMDiff I I ∞ (pushMap Φ w τ) :=
  (hΦ.contMDiff_pushMap_comp (γ := fun _ => w) (θ := fun _ => τ) contDiff_const (fun _ => hw)
    contDiff_const hτ.2 fun _ => ⟨hτ.1, le_rfl⟩).comp
    ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

/-- The inverse of the push away from a cocore is smooth. -/
theorem contMDiff_pullMap (hΦ : IsColumn I Φ) (hw : ‖w‖ ≤ 1) (τ : ℝ) :
    ContMDiff I I ∞ (pullMap Φ w τ) :=
  (hΦ.contMDiff_pullMap_comp (γ := fun _ => w) (θ := fun _ => τ) contDiff_const (fun _ => hw)
    contDiff_const).comp ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

end IsColumn

end Smooth

end FurtherNotions.Column
