/-
The front boundary of a relative handlebody cut open along one sphere in every 1-handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.FrontPages
import Canon.Lemmas.FurtherNotions.KirbyIsotopy.Unfold
import Canon.Lemmas.FurtherNotions.KirbyValue.Drawn
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Composition

/-!
# The front boundary cut open

The front boundary is cut along spheres in the tubes of the 1-handles.  What remains is an open
region of space: the slab without the balls that are bounded by these spheres.

## Main definitions

* `FurtherNotions.RelativeHandlebody.OneHandlebody.cut V ρ`: this region.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.image_cut`: for one radius in all handles it is the
  front boundary without the page of this radius.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.exists_isSupportedFamily_cut`: an isotopy of the
  front boundary with compact support off the spheres is an isotopy of this region with compact
  support.
-/

open Set Function Metric Topology TopologicalSpace Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody

namespace OneHandlebody

variable {s t : ℕ} (V : OneHandlebody s t) (ρ : AttachingMap → Bool → ℝ)

/-- The slab without the balls that are bounded by the spheres of the cut `ρ`. -/
def cut : Opens Space where
  carrier := (slab V.height : Set Space) \
    ⋃ φ ∈ V.region.feet, ⋃ e, φ e '' closedBall 0 (ρ φ e)
  is_open' := (slab V.height).isOpen.sdiff <|
    V.region.isFeet.finite.isClosed_biUnion fun φ hφ => isClosed_iUnion_of_finite fun e =>
      ((isCompact_closedBall 0 _).image (V.region.isFeet.contDiff φ hφ e).continuous).isClosed

variable {V ρ}

/-- A point of space belongs to the region exactly when it lies in the slab and outside the closed
balls of the cut. -/
theorem mem_cut {p : Space} : p ∈ V.cut ρ ↔
    p ∈ slab V.height ∧ ∀ φ ∈ V.region.feet, ∀ e v, φ e v = p → ρ φ e < ‖v‖ := by
  refine and_congr_right fun _ => ?_
  simp only [mem_iUnion, mem_image, mem_closedBall_zero_iff, not_exists, not_and]
  exact ⟨fun h φ hφ b v e => lt_of_not_ge fun hv => h φ hφ b v hv e,
    fun h φ hφ b v hv e => (h φ hφ b v e).not_ge hv⟩

/-- A point of space lies outside the feet exactly when it lies in the slab and its distance from
the centres of the feet, in their coordinates, is more than `1 / 2`. -/
theorem mem_outside {p : Space} : p ∈ V.region.outside ↔
    p ∈ slab V.height ∧ ∀ φ ∈ V.region.feet, ∀ e v, φ e v = p → 1 / 2 < ‖v‖ := by
  refine and_congr_right fun _ => ?_
  simp only [mem_iUnion, mem_image, mem_closedBall_zero_iff, not_exists, not_and]
  exact ⟨fun h φ hφ b v e => lt_of_not_ge fun hv => h φ hφ b v hv e,
    fun h φ hφ b v hv e => (h φ hφ b v e).not_ge hv⟩

/-- The points of the collars of the feet are outside the feet. -/
theorem apply_mem_outside {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {e : Bool} {v : Space}
    (hv : v ∈ shell) (h : φ e v ∈ slab V.height) : φ e v ∈ V.region.outside := by
  refine mem_outside.2 ⟨h, fun ψ hψ d w e' => ?_⟩
  by_contra hw
  obtain ⟨-, -, rfl⟩ := V.region.isFeet.injective ψ hψ φ hφ d e w
    (mem_closedBall_zero_iff.2 ((not_lt.1 hw).trans (by norm_num))) v
    (mem_closedBall_of_mem_shell hv) e'
  exact hw hv.1

/-- The front boundary has points: the slab is unbounded, and the feet are bounded. -/
instance nonempty_front : Nonempty V.region.Front := by
  have hK : IsCompact (⋃ φ ∈ V.region.feet, ⋃ e, φ e '' closedBall 0 (1 / 2)) :=
    V.region.isFeet.finite.isCompact_biUnion fun φ hφ => isCompact_iUnion fun e =>
      (isCompact_closedBall 0 _).image (V.region.isFeet.contDiff φ hφ e).continuous
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  have hp : !₂[|r| + 1, 0, V.height / 2] ∈ V.region.outside := by
    refine ⟨V.mem_region_carrier.2 ?_, fun h => ?_⟩
    · have := V.height_pos
      exact ⟨by simpa using this, by simpa using half_lt_self this⟩
    · have h1 := (PiLp.norm_apply_le _ 0).trans (mem_closedBall_zero_iff.1 (hr h))
      have h2 : ‖|r| + 1‖ ≤ r := h1
      rw [Real.norm_of_nonneg (by positivity)] at h2
      linarith [le_abs_self r]
  exact ⟨V.region.toFront ⟨_, hp⟩⟩

/-- The product of the radii at the two feet of a handle. -/
theorem IsCut.one_le (hρ : V.IsCut ρ) {φ : AttachingMap} (hφ : φ ∈ V.region.feet) (e : Bool) :
    1 ≤ ρ φ e * ρ φ (!e) := by
  cases e
  · exact hρ.one_le_mul φ hφ
  · rw [mul_comm]
    exact hρ.one_le_mul φ hφ

variable (hρ : V.IsCut ρ)
include hρ

/-- The region that remains lies outside the feet. -/
theorem cut_le_outside : V.cut ρ ≤ V.region.outside := fun _ hp =>
  mem_outside.2 ⟨(mem_cut.1 hp).1, fun φ hφ e v h =>
    (hρ.mem φ hφ e).1.trans ((mem_cut.1 hp).2 φ hφ e v h)⟩

/-- The points of a foot beyond the sphere of the cut belong to the region. -/
theorem apply_mem_cut {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {e : Bool} {v : Space}
    (h2 : ‖v‖ ≤ 2) (hv : ρ φ e < ‖v‖) (h : φ e v ∈ slab V.height) : φ e v ∈ V.cut ρ := by
  refine mem_cut.2 ⟨h, fun ψ hψ d w e' => ?_⟩
  by_contra hw
  obtain ⟨rfl, rfl, rfl⟩ := V.region.isFeet.injective ψ hψ φ hφ d e w
    (mem_closedBall_zero_iff.2 ((not_lt.1 hw).trans (hρ.mem ψ hψ d).2.le)) v
    (mem_closedBall_zero_iff.2 h2) e'
  exact hw hv

/-- No point outside a sphere of the cut is identified with a point outside or on the other sphere
of the same handle. -/
theorem norm_invert_lt {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {e : Bool} {v : Space}
    (hv : ρ φ e < ‖v‖) : ‖invert v‖ < ρ φ (!e) := by
  have h0 : 0 < ρ φ e := by linarith [(hρ.mem φ hφ e).1]
  have h1 : 0 < ρ φ (!e) := by linarith [(hρ.mem φ hφ !e).1]
  rw [norm_invert, inv_lt_iff_one_lt_mul₀ (h0.trans hv)]
  exact (hρ.one_le hφ e).trans_lt (by rw [mul_comm]; exact mul_lt_mul_of_pos_left hv h1)

/-- No two points of the region are identified in the front boundary. -/
theorem eq_of_rel_of_mem_cut {p q : Space} (hp : p ∈ V.cut ρ) (hq : q ∈ V.cut ρ)
    (h : V.region.Rel p q) : p = q := by
  obtain h | ⟨φ, hφ, e, v, hv, rfl, rfl⟩ := h
  · exact h
  exact absurd ((mem_cut.1 hq).2 φ hφ (!e) (invert v) rfl)
    (norm_invert_lt hρ hφ ((mem_cut.1 hp).2 φ hφ e v rfl)).not_gt

variable {x₀ : V.region.Front}

/-- Different points of the region are different points of the front boundary. -/
theorem injOn_point_cut : InjOn (V.region.point x₀) (V.cut ρ) := fun _ hp _ hq h =>
  eq_of_rel_of_mem_cut hρ hp hq
    ((Region.point_eq_point_iff (cut_le_outside hρ hp) (cut_le_outside hρ hq)).1 h)

/-- The points of the spheres of the cut are not in the region. -/
theorem norm_ne_of_mem_image_cut {p : V.region.outside}
    (h : V.region.toFront p ∈ V.region.point x₀ '' V.cut ρ) {φ : AttachingMap}
    (hφ : φ ∈ V.region.feet) {e : Bool} {v : Space} (hv : φ e v = (p : Space)) : ‖v‖ ≠ ρ φ e := by
  intro h'
  obtain ⟨q, hq, h⟩ := h
  rw [← Region.point_coe (x₀ := x₀) p, Region.point_eq_point_iff (cut_le_outside hρ hq) p.2] at h
  have hs : v ∈ shell := by
    rw [shell, mem_ofPred_eq, h']
    exact hρ.mem φ hφ e
  obtain h | ⟨ψ, hψ, d, w, hw, rfl, hw'⟩ := h
  · exact ((mem_cut.1 hq).2 φ hφ e v (hv.trans h.symm)).ne' h'
  · obtain ⟨rfl, rfl, rfl⟩ := V.region.isFeet.injective φ hφ ψ hψ e (!d) v
      (mem_closedBall_of_mem_shell hs) (invert w)
      (mem_closedBall_of_mem_shell (invert_mem_shell hw)) (hv.trans hw')
    exact (norm_invert_lt hρ hφ ((mem_cut.1 hq).2 φ hφ d w rfl)).ne h'

/-- **Isotopies off the spheres of a cut.**  An isotopy of the front boundary with compact support
off the spheres of a cut is an isotopy of space with compact support in the region that remains. -/
theorem exists_isSupportedFamily_cut
    {Φ : (ℝ × V.region.Front) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × V.region.Front)}
    (h1 : ∀ q, (Φ q).1 = q.1) (h0 : ∀ x, Φ (0, x) = (0, x)) {K : Set V.region.Front}
    (hK : IsCompact K) (hKc : K ⊆ V.region.point x₀ '' V.cut ρ)
    (hKΦ : ∀ t, ∀ x ∉ K, Φ (t, x) = (t, x)) :
    ∃ Θ : ℝ → Space → Space, Manifold.IsSupportedFamily (V.cut ρ) Θ ∧
      ∀ t, ∀ p ∈ V.cut ρ, V.region.point x₀ (Θ t p) = (Φ (t, V.region.point x₀ p)).2 :=
  KirbyIsotopy.exists_isSupportedFamily_unfold (V.cut ρ).isOpen
    (fun _ hp => Region.isLocalDiffeomorphAt_point (cut_le_outside hρ hp)) (injOn_point_cut hρ)
    h1 h0 hK hKc hKΦ

omit hρ

/-- The points of the front boundary that are not in the region lie on the spheres of the cut, when
every handle is cut along one sphere. -/
theorem mem_image_cut_iff {c : AttachingMap → ℝ}
    (hc : ∀ φ ∈ V.region.feet, c φ ∈ Ioo (1 / 2 : ℝ) 2) {p : V.region.outside} :
    V.region.toFront p ∈ V.region.point x₀ '' V.cut (cutRadius c) ↔ ∀ φ ∈ V.region.feet, ∀ e v,
      φ e v = (p : Space) → ‖v‖ ≠ cutRadius c φ e := by
  have hρ := isCut_cutRadius hc
  refine ⟨fun h φ hφ e v hv => norm_ne_of_mem_image_cut hρ h hφ hv, fun hx => ?_⟩
  by_cases hp : (p : Space) ∈ V.cut (cutRadius c)
  · exact ⟨p, hp, Region.point_coe p⟩
  have h : ∃ φ ∈ V.region.feet, ∃ e v, φ e v = (p : Space) ∧ ‖v‖ ≤ cutRadius c φ e := by
    by_contra! h
    exact hp (mem_cut.2 ⟨p.2.1, h⟩)
  obtain ⟨φ, hφ, e, v, h, hv⟩ := h
  have hlt : ‖v‖ < cutRadius c φ e := hv.lt_of_ne (hx φ hφ e v h)
  have hs : v ∈ shell :=
    ⟨(mem_outside.1 p.2).2 φ hφ e v h, hlt.trans (hρ.mem φ hφ e).2⟩
  have hq : φ (!e) (invert v) ∈ V.cut (cutRadius c) := by
    refine apply_mem_cut hρ hφ (invert_mem_shell hs).2.le ?_
      (apply_invert_mem_carrier hφ e hs (h ▸ p.2.1))
    rw [cutRadius_not, norm_invert]
    exact (inv_lt_inv₀ (by linarith [(hρ.mem φ hφ e).1]) (by linarith [hs.1])).2 hlt
  refine ⟨_, hq, ?_⟩
  rw [← Region.point_coe (x₀ := x₀) p, Region.point_eq_point_iff (cut_le_outside hρ hq) p.2]
  exact Region.Rel.symm (Or.inr ⟨φ, hφ, e, v, hs, h.symm, rfl⟩)

/-- For one radius `r` in all handles the region is the front boundary without the page of
radius `r`. -/
theorem image_cut {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 2) :
    V.region.point x₀ '' V.cut (cutRadius fun _ => r) = (V.region.pages {r})ᶜ := by
  ext x
  obtain ⟨p, rfl⟩ := V.region.surjective_toFront x
  rw [mem_image_cut_iff fun _ _ => hr, mem_compl_iff, Region.mem_pages_iff (by simpa using hr)]
  simp only [mem_singleton_iff, not_exists, not_and, not_or]
  constructor
  · intro h φ hφ v hv
    refine ⟨fun e => h φ hφ false v e.symm hv, fun e => h φ hφ true (invert v) e.symm ?_⟩
    rw [norm_invert, hv]
    rfl
  · rintro h φ hφ (_ | _) v e hv
    · exact (h φ hφ v hv).1 e.symm
    · refine (h φ hφ (invert v) ?_).2 (by rw [invert_invert, e])
      rw [norm_invert, hv]
      exact inv_inv r

end OneHandlebody

end FurtherNotions.RelativeHandlebody

end
