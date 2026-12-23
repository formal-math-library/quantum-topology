/-
Pushing a thin pillar of the region with a dent onto the handle.
-/
import Canon.Lemmas.FurtherNotions.Column.PushEquiv

/-!
# Thin pillars

Let `Φ : plane × [0, 1] → W` be a column in a three-manifold, let `FurtherNotions.Column.outer Φ` be the
complement of the open disc times `[0, 1]` and `FurtherNotions.Column.dented Φ` its union with the
handle, the closed unit disc times `[3/4, 1]`.

For a closed disc of radius `r` about `c` inside the open unit disc the *pillar*
`FurtherNotions.Column.pillar Φ c r` is the part of the handle over it.  The radial push
`FurtherNotions.Column.pushMap Φ w τ` away from the point `w = (1 - r)⁻¹ c`, with the parameter
`τ = 1 - r`, carries this thin pillar exactly onto the handle, and the rest of the region with a
dent into `outer Φ`: a radial scaling about `w` by the factor `1 / r` maps the disc of radius `r`
about `c = τ w` onto the unit disc.  Hence:

* `FurtherNotions.Column.IsColumn.isRelLink_image_pushMap_of_disjoint_pillar`: the push carries every
  relative framed link of the region with a dent that misses the thin pillar to a relative framed
  link of `outer Φ`;
* `FurtherNotions.Column.IsColumn.relBandIsotopic_image_pushMap_of_disjoint_pillar`: the link and its
  image are joined by an isotopy of bands in the complement of the cocore over every point of the
  thin disc.
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.CocorePush

noncomputable section

namespace FurtherNotions.Column

/-! ### The radial push is a scaling near its centre -/

section Plane

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- On the ball of radius `2` the shrinking map is the multiplication by `1 - τ`. -/
theorem shrink_of_norm_le (τ : ℝ) {x : P} (hx : ‖x‖ ≤ 2) : shrink τ x = (1 - τ) • x := by
  have h : ‖x‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg x]
  rw [shrink, shrinkFactor_of_le τ h]

/-- The radial push away from a point `w` of the closed unit ball is, on the preimage of the
closed unit ball, the scaling about `w` by the factor `(1 - τ)⁻¹`: it sends `v` to
`(1 - τ)⁻¹ • (v - τ • w)` as soon as this point, or the image of `v`, has norm at most `1`. -/
theorem pushPlane_eq_smul_sub {w : P} (hw : ‖w‖ ≤ 1) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1) {v : P}
    (h : ‖v - τ • w‖ ≤ 1 - τ ∨ ‖pushPlane w τ v‖ ≤ 1) :
    pushPlane w τ v = (1 - τ)⁻¹ • (v - τ • w) := by
  have hpos : 0 < 1 - τ := sub_pos.2 hτ.2
  have key : ∀ u : P, ‖u‖ ≤ 1 → pullPlane w τ u = τ • w + (1 - τ) • u := by
    intro u hu
    have h2 : ‖u - w‖ ≤ 2 := (norm_sub_le u w).trans (by linarith)
    rw [pullPlane, shrink_of_norm_le τ h2]
    module
  rcases h with h | h
  · have hu : ‖(1 - τ)⁻¹ • (v - τ • w)‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos, mul_one]
      exact h
    have h3 := key _ hu
    rw [smul_inv_smul₀ hpos.ne', add_sub_cancel] at h3
    have h4 := pushPlane_pullPlane w hτ ((1 - τ)⁻¹ • (v - τ • w))
    rwa [h3] at h4
  · have h3 := key _ h
    rw [pullPlane_pushPlane w hτ] at h3
    rw [sub_eq_of_eq_add' h3, inv_smul_smul₀ hpos.ne']

/-- The radial push away from `w` with the parameter `τ` carries the closed ball of radius
`1 - τ` about `τ • w`, and nothing else, into the closed unit ball. -/
theorem norm_pushPlane_le_one_iff {w : P} (hw : ‖w‖ ≤ 1) {τ : ℝ} (hτ : τ ∈ Ico (0 : ℝ) 1)
    (v : P) : ‖pushPlane w τ v‖ ≤ 1 ↔ ‖v - τ • w‖ ≤ 1 - τ := by
  have hpos : 0 < 1 - τ := sub_pos.2 hτ.2
  constructor
  · intro h
    rw [pushPlane_eq_smul_sub hw hτ (Or.inr h), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos, mul_one] at h
    exact h
  · intro h
    rw [pushPlane_eq_smul_sub hw hτ (Or.inl h), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.2 hpos.le), inv_mul_le_iff₀ hpos, mul_one]
    exact h

end Plane

/-! ### Pillars -/

section Pillar

variable {W : Type*} {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}
  {w : EuclideanSpace ℝ (Fin 2)} {τ : ℝ}

/-- The pillar over the closed disc of radius `r` about `c`: this disc times `[3/4, 1]`.  The pillar
over the closed unit disc is the handle. -/
def pillar (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W) (c : EuclideanSpace ℝ (Fin 2))
    (r : ℝ) : Set W :=
  Φ '' (Metric.closedBall c r ×ˢ {t : unitInterval | 3 / 4 ≤ (t : ℝ)})

/-- The points of the column in a pillar. -/
theorem apply_mem_pillar_iff (hΦ : Injective Φ) {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    {p : EuclideanSpace ℝ (Fin 2) × unitInterval} :
    Φ p ∈ pillar Φ c r ↔ ‖p.1 - c‖ ≤ r ∧ 3 / 4 ≤ (p.2 : ℝ) := by
  rw [pillar, hΦ.mem_set_image, mem_prod, mem_closedBall_iff_norm, mem_ofPred_eq]

/-- The cocore over a point of the disc of a pillar lies in the pillar. -/
theorem cocore_subset_pillar (Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W)
    {c q : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hq : q ∈ Metric.closedBall c r) :
    cocore Φ q ⊆ pillar Φ c r :=
  image_mono (prod_mono (singleton_subset_iff.2 hq) subset_rfl)

/-- The push away from the cocore over `w` with the parameter `τ` carries the pillar of radius
`1 - τ` about `τ • w` into the handle. -/
theorem pushMap_mem_pillar_of_mem_pillar (hΦ : Injective Φ) (hw : ‖w‖ ≤ 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) {x : W} (hx : x ∈ pillar Φ (τ • w) (1 - τ)) :
    pushMap Φ w τ x ∈ pillar Φ 0 1 := by
  obtain ⟨p, hp, rfl⟩ := hx
  have ht : 3 / 4 ≤ (p.2 : ℝ) := hp.2
  rw [pushMap_apply hΦ, heightCut_of_ge ht, mul_one, apply_mem_pillar_iff hΦ, sub_zero]
  exact ⟨(norm_pushPlane_le_one_iff hw hτ p.1).2 (mem_closedBall_iff_norm.1 hp.1), ht⟩

/-- The push away from the cocore over `w` with the parameter `τ` carries the points of the region
with a dent outside the pillar of radius `1 - τ` about `τ • w` into the complement of the open disc
times `[0, 1]`. -/
theorem pushMap_mem_outer_of_notMem_pillar (hΦ : Injective Φ) (hw : ‖w‖ < 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) {x : W} (hx : x ∈ dented Φ) (hxp : x ∉ pillar Φ (τ • w) (1 - τ)) :
    pushMap Φ w τ x ∈ outer Φ := by
  by_cases hout : x ∈ outer Φ
  · exact pushMap_mem_outer hΦ hw hτ hout
  · obtain ⟨p, -, rfl⟩ := not_not.1 hout
    have ht : 3 / 4 ≤ (p.2 : ℝ) :=
      ((apply_mem_dented_iff hΦ).1 hx).resolve_left fun h => hout ((apply_mem_outer_iff hΦ).2 h)
    have hvw : ¬ ‖pushPlane w τ p.1‖ ≤ 1 := fun h =>
      hxp ((apply_mem_pillar_iff hΦ).2 ⟨(norm_pushPlane_le_one_iff hw.le hτ p.1).1 h, ht⟩)
    rw [pushMap_apply hΦ, heightCut_of_ge ht, mul_one, apply_mem_outer_iff hΦ]
    exact (not_le.1 hvw).le

/-- A push away from the cocore over a point `w` of a disc carries no point outside the pillar over
the disc into the cocore over a point `q` of the disc: the point which is pushed to `q` lies over
the segment from `q` to `w`. -/
theorem pushMap_notMem_cocore_of_notMem_pillar (hΦ : Injective Φ) (hw : ‖w‖ ≤ 1)
    (hτ : τ ∈ Ico (0 : ℝ) 1) {c q : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hwc : w ∈ Metric.closedBall c r) (hq : q ∈ Metric.closedBall c r) (hq1 : ‖q‖ ≤ 1) {x : W}
    (hx : x ∉ pillar Φ c r) : pushMap Φ w τ x ∉ cocore Φ q := by
  intro hcon
  by_cases hr : x ∈ range Φ
  · obtain ⟨p, rfl⟩ := hr
    rw [pushMap_apply hΦ, apply_mem_cocore_iff hΦ] at hcon
    have ht : 3 / 4 ≤ (p.2 : ℝ) := hcon.2
    have hvq : pushPlane w (τ * heightCut p.2) p.1 = q := hcon.1
    rw [heightCut_of_ge ht, mul_one] at hvq
    have hpos : 0 < 1 - τ := sub_pos.2 hτ.2
    have h2 := pushPlane_eq_smul_sub hw hτ (v := p.1) (Or.inr (hvq ▸ hq1))
    rw [hvq] at h2
    have hv' : p.1 = τ • w + (1 - τ) • q := by
      rw [h2, smul_inv_smul₀ hpos.ne', add_sub_cancel]
    refine hx ((apply_mem_pillar_iff hΦ).2 ⟨?_, ht⟩)
    rw [← mem_closedBall_iff_norm, hv']
    exact convex_closedBall c r hwc hq hτ.1 hpos.le (by ring)
  · rw [pushMap_of_notMem w τ hr] at hcon
    exact hr (image_subset_range _ _ hcon)

end Pillar

/-! ### Links that miss a thin pillar -/

/-- The centre and the parameter of the push that carries the pillar of radius `r` about `c`
onto the handle. -/
theorem pillar_push_param {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hc : ‖c‖ + r < 1) :
    ‖(1 - r)⁻¹ • c‖ < 1 ∧ 1 - r ∈ Ioo (0 : ℝ) 1 ∧ (1 - r) • (1 - r)⁻¹ • c = c ∧
      1 - (1 - r) = r := by
  have h1 : 0 < 1 - r := by linarith [norm_nonneg c]
  refine ⟨?_, ⟨h1, by linarith⟩, smul_inv_smul₀ h1.ne' c, sub_sub_cancel 1 r⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 h1.le), inv_mul_lt_iff₀ h1]
  linarith

namespace IsColumn

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {Φ : EuclideanSpace ℝ (Fin 2) × unitInterval → W}
  {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {k : ℕ} {ξ : Fin k → ℝ → W}

omit [IsManifold I ∞ W] in
/-- A pillar is closed. -/
theorem isClosed_pillar (hΦ : IsColumn I Φ) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    IsClosed (pillar Φ c r) :=
  (((isCompact_closedBall c r).prod (isClosed_le continuous_const
    continuous_subtype_val).isCompact).image hΦ.contMDiff.continuous).isClosed

/-- **Pushing off a thin pillar.**  Let the closed disc of radius `r` about `c` lie in the open
unit disc.  The radial push away from the point `(1 - r)⁻¹ c` with the parameter `1 - r` carries
every relative framed link of the region with a dent which misses the pillar over this
disc to a relative framed link of the complement of the open unit disc times `[0, 1]`. -/
theorem isRelLink_image_pushMap_of_disjoint_pillar (hΦ : IsColumn I Φ) (hr : 0 < r)
    (hc : ‖c‖ + r < 1) (hξ : IsFramedPoints I (outer Φ) ξ)
    (hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) ≤ 5 / 8) {K : Set W}
    (hK : Directed.IsRelLink I (dented Φ) ξ K)
    (hd : Disjoint K (pillar Φ c r)) :
    Directed.IsRelLink I (outer Φ) ξ
      (pushMap Φ ((1 - r)⁻¹ • c) (1 - r) '' K) := by
  obtain ⟨hw, hτ, hcw, hrr⟩ := pillar_push_param hr hc
  have hτ' : 1 - r ∈ Ico (0 : ℝ) 1 := ⟨hτ.1.le, hτ.2⟩
  refine hK.regionPush (isRegionPush_pushMap hΦ hw hτ' hξh
    (hΦ.isClosed_pillar c r).isOpen_compl
    (fun x hx hxp => disjoint_left.1 hd hx hxp) fun x hx => ?_) hξ.2.2.2
  refine pushMap_mem_outer_of_notMem_pillar hΦ.injective hw hτ' hx.1 ?_
  rw [hcw, hrr]
  exact hx.2

/-- **The isotopy off a thin pillar.**  Let the closed disc of radius `r` about `c` lie in the
open unit disc and let `K` be a relative framed link of the region with a dent which
misses the pillar over this disc.  Then `K` is joined to its image under the radial push away
from `(1 - r)⁻¹ c` with the parameter `1 - r`, a relative framed link of the complement of the
open unit disc times `[0, 1]`, by an isotopy of bands in the complement of the cocore over any
point `q` of the disc: the pushes with smaller parameters carry into this cocore only points
over the segment from `q` to the centre of the push, which lies in the disc. -/
theorem relBandIsotopic_image_pushMap_of_disjoint_pillar (hΦ : IsColumn I Φ) (hr : 0 < r)
    (hc : ‖c‖ + r < 1) (hξ : IsFramedPoints I (outer Φ) ξ)
    (hξc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ lowCircle Φ)
    {K : Set W} (hK : Directed.IsRelLink I (dented Φ) ξ K)
    (hd : Disjoint K (pillar Φ c r)) {q : EuclideanSpace ℝ (Fin 2)}
    (hq : q ∈ Metric.closedBall c r) :
    Directed.RelBandIsotopic I (dented Φ \ cocore Φ q) ξ K
      (pushMap Φ ((1 - r)⁻¹ • c) (1 - r) '' K) := by
  obtain ⟨hw, hτ, hcw, hrr⟩ := pillar_push_param hr hc
  have hinj : Injective Φ := hΦ.injective
  have hξh : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, height Φ (ξ i t) ≤ 5 / 8 := fun i t ht =>
    (height_lt_of_mem_lowCircle hΦ.injective (hξc i t ht)).le
  set w : EuclideanSpace ℝ (Fin 2) := (1 - r)⁻¹ • c with hwdef
  -- the centre of the push lies in the thin disc
  have hwc : w ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have h1 : w - c = r • w := by
      rw [← hcw]
      module
    rw [h1, norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hw.le
  have hq1 : ‖q‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hq
    have h1 : ‖q‖ ≤ ‖q - c‖ + ‖c‖ := by
      have h2 := norm_add_le (q - c) c
      rwa [sub_add_cancel] at h2
    linarith
  obtain ⟨n, m, b, a, hp, rfl⟩ := hK
  have hθc : ∀ u : ℝ, (1 - r) * Real.smoothTransition u ∈ Icc (0 : ℝ) (1 - r) := fun u =>
    ⟨mul_nonneg hτ.1.le (Real.smoothTransition.nonneg u),
      mul_le_of_le_one_right hτ.1.le (Real.smoothTransition.le_one u)⟩
  have key := relBandIsotopic_pushMap_image hΦ hξh
    (isFramedPoints_diff_cocore hΦ q hξ hξc).2.2.2 (b := b) (a := a)
    (γ := fun _ => w) contDiff_const (fun _ => hw)
    (θ := fun u => (1 - r) * Real.smoothTransition u)
    (contDiff_const.mul Real.smoothTransition.contDiff) hτ.2 hθc
    fun u _ => ⟨dented Φ, hp, (pillar Φ c r)ᶜ,
      (hΦ.isClosed_pillar c r).isOpen_compl,
      fun x hx hxp => disjoint_left.1 hd hx hxp, fun x hx => by
        have hτu : (1 - r) * Real.smoothTransition u ∈ Ico (0 : ℝ) 1 :=
          ⟨(hθc u).1, (hθc u).2.trans_lt hτ.2⟩
        exact ⟨(pushMap_mem_diff_cocore hinj hw hτu
          ⟨hx.1, fun hxw => hx.2 (cocore_subset_pillar Φ hwc hxw)⟩).1,
          pushMap_notMem_cocore_of_notMem_pillar hinj hw.le hτu hwc hq hq1 hx.2⟩⟩
  have h0 : pushMap Φ w ((1 - r) * Real.smoothTransition 0) '' (bandSet b ∪ arcSet a) =
      bandSet b ∪ arcSet a := by
    rw [Real.smoothTransition.zero, mul_zero]
    exact (image_congr fun x _ => pushMap_zero hinj w x).trans (image_id' _)
  have h1 : (1 - r) * Real.smoothTransition 1 = 1 - r := by
    rw [Real.smoothTransition.one, mul_one]
  rw [h0, h1] at key
  exact key

end IsColumn

end FurtherNotions.Column
