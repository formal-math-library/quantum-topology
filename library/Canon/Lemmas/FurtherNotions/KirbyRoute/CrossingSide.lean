/-
The two ribbons of a picture at a place where a core is cut.
-/
import Canon.Lemmas.FurtherNotions.KirbyRoute.CoreOrder

/-!
# The ribbons at a crossing of a core with a handle

Where a core crosses the sphere of the cut in a handle, it is drawn at both feet of the handle: one
ribbon of the picture ends at one of the two coupons, and another ribbon starts at the other one.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.Shows.isOuterLift`: the side of the crossing on which
  a ribbon runs.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.Shows.beq_dir_eq_not`: one ribbon ends at the
  crossing, and the other one starts there.
-/

open Set Function Filter Metric Topology RibbonGraphB CategoryTheory
open scoped ContDiff

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody.Shows

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}
  {s t n : ℕ} {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ}
  {g : Fin n → ℝ × ℝ → V.region.Front} {X : Set (ℝ × ℝ × ℝ)} {D : Diagram A B}

/-- **The side of a crossing on which a ribbon runs.**  A ribbon that ends at the crossing of the
core `i` with a sphere of the cut draws the core before the crossing, and a ribbon that starts there
draws it behind the crossing. -/
theorem isOuterLift (hD : V.Shows ρ g X D) (hg : V.IsStraight ρ g) {i : Fin n} {x : ℝ}
    {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {e : Bool} {v : Space} (hv : ‖v‖ = ρ φ e)
    {k : ℝ × ℝ → Space}
    (hk : ∀ᶠ z in 𝓝 (x, 0), ContDiffAt ℝ ∞ k z ∧ k z ∈ V.region.trace {g i z})
    (hkv : k (x, 0) = φ e v) {b : Fin D.graph.ribbons × Bool}
    (hb : D.strand b.1 (level b.2) = toCube V.height (φ e v)) :
    V.IsOuterLift ρ g i x (b.2 == D.graph.dir b.1) k := by
  have hh := V.height_pos
  have hr := hg.isCut.mem φ hφ e
  have hvs : v ∈ shell := by
    rw [← hv] at hr
    exact hr
  have hv2 := mem_closedBall_of_mem_shell hvs
  obtain ⟨κ, h1, h2, h3, -, -, ⟨a, ha, h4, h5⟩, -⟩ := hg.exists_radial_lift hφ hv hk hkv
  set σ₀ := level b.2 with hσ₀
  let γ : ℝ → Space := fun σ => fromCube V.height (D.strand b.1 σ)
  have hγ : ContDiffAt ℝ ∞ γ σ₀ := by
    refine ContDiffAt.comp (g := fromCube V.height) σ₀ ((contDiffOn_fromCube V.height).contDiffAt
      (isOpen_column.mem_nhds ?_)) (D.strand_contDiff b.1).contDiffAt
    rw [hb]
    exact toCube_mem_column _ _
  have hγ₀ : γ σ₀ = φ e v := by
    simp only [γ]
    rw [hb, fromCube_toCube hh]
  obtain ⟨κ', h6, h7, h8⟩ := Region.exists_ball_lift hφ e hv2 hγ hγ₀
  obtain ⟨p, τ, ν, hp, h9, a', ha', h10⟩ := hD.exists_isPicturePoint b.1 σ₀ (Diagram.level_mem b.2)
  obtain rfl : p = φ e v := V.injective_toCube (h9.trans hb)
  have hcar := V.mem_region_carrier.1 (hkv ▸ hk.self_of_nhds.2.1.1)
  have hτ : τ = fderiv ℝ k (x, 0) (1, 0) :=
    ((hp.isFrame hg.isCut hcar).1.eq_fderiv hg.isBandGerm
      (hk.mono fun _ h => h.2) hk.self_of_nhds.1.continuousAt hkv).1
  -- the velocity of the ribbon in the coordinates of the ball
  have hφd : DifferentiableAt ℝ (φ e) v :=
    (V.region.isFeet.contDiff φ hφ e).contDiffAt.differentiableAt (by simp)
  have hinj : Function.Injective (fderiv ℝ (φ e) v) :=
    (ContinuousLinearMap.toContinuousLinearEquivOfDetNeZero _
      (V.region.det_ne_zero hφ e hv2)).injective
  have h11 : fderiv ℝ (φ e) v (a • v) = τ := by
    have h12 : φ e ∘ κ =ᶠ[𝓝 (x, 0)] k := h3
    rw [hτ, ← h12.fderiv_eq, fderiv_comp _ (by rwa [h2]) (h1.differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, h4, h2]
  have h12 : fderiv ℝ (φ e) v (deriv κ' σ₀) =
      fderiv ℝ (fromCube V.height) (D.strand b.1 σ₀) (deriv (D.strand b.1) σ₀) := by
    have h13 : HasDerivAt (φ e ∘ κ') (fderiv ℝ (φ e) v (deriv κ' σ₀)) σ₀ :=
      HasFDerivAt.comp_hasDerivAt σ₀ (by rw [h7]; exact hφd.hasFDerivAt)
        (h6.differentiableAt (by simp)).hasDerivAt
    refine (h13.congr_of_eventuallyEq (h8.mono fun _ h => h.symm)).unique ?_
    refine HasFDerivAt.comp_hasDerivAt (l := fromCube V.height) σ₀ ?_
      ((D.strand_contDiff b.1).differentiable (by simp) σ₀).hasDerivAt
    refine (((contDiffOn_fromCube V.height).contDiffAt
      (isOpen_column.mem_nhds ?_)).differentiableAt (by simp)).hasFDerivAt
    rw [hb]
    exact toCube_mem_column _ _
  have hoo : ∀ d : Bool, outward d * outward d = 1 := fun d => by cases d <;> simp [outward]
  have h13 : deriv κ' σ₀ = (outward (D.graph.dir b.1) * (a' * a)) • κ' σ₀ := by
    have h14 : fderiv ℝ (φ e) v (outward (D.graph.dir b.1) • deriv κ' σ₀) =
        fderiv ℝ (φ e) v ((a' * a) • v) := by
      rw [map_smul, h12, ← map_smul, h10, hb, map_smul, mul_smul, map_smul, h11]
      exact congrArg (a' • ·) (DFunLike.congr_fun (fderiv_fromCube_comp_fderiv_toCube hh _) τ)
    rw [h7, mul_smul, ← hinj h14, smul_smul, hoo, one_smul]
  -- the inner points of the ribbon lie outside the sphere
  have hA : outward (D.graph.dir b.1) * (a' * a) ≠ 0 := by
    have : outward (D.graph.dir b.1) ≠ 0 := fun h => by simpa [h] using hoo (D.graph.dir b.1)
    exact mul_ne_zero this (mul_ne_zero ha'.ne' ha)
  have h14 := eventually_norm_lt_iff (κ := κ') (x := σ₀)
    (by rw [h7]; exact ne_zero_of_mem_shell hvs) hA
    (h13 ▸ (h6.differentiableAt (by simp)).hasDerivAt)
  have h15 : ∀ᶠ σ in side b.2 σ₀, σ ∈ Ioo (0 : ℝ) 1 ∧ outward b.2 * (σ - σ₀) < 0 := by
    rw [hσ₀]
    cases b.2
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with σ hσ
      exact ⟨hσ, by simpa [outward, level] using hσ.1⟩
    · filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with σ hσ
      exact ⟨hσ, by simpa [outward, level] using hσ.2⟩
  have h16 : ∀ᶠ σ in 𝓝 σ₀, γ σ ∈ V.region.carrier :=
    hγ.continuousAt.eventually_mem (V.region.carrier.isOpen.mem_nhds
      (V.mem_region_carrier.2 (hγ₀ ▸ hcar)))
  obtain ⟨σ, ⟨⟨h17, h18⟩, h19⟩, h20, h21⟩ := (((h14.and h8).and h16).filter_mono
    (side_le b.2 σ₀)).and h15 |>.exists
  have h22 : ρ φ e < ‖κ' σ‖ := by
    obtain ⟨q, τ', ν', hq, h23, -⟩ := hD.exists_isPicturePoint b.1 σ (Ioo_subset_Icc_self h20)
    obtain rfl : γ σ = q := by
      simp only [γ]
      rw [← h23, fromCube_toCube hh]
    obtain ⟨j, y, l, -, h24, h25, -⟩ := (hq.isFrame hg.isCut (V.mem_region_carrier.1 h19)).1
    have h26 := h24.self_of_nhds
    rw [id, h25] at h26
    obtain ⟨q, hq, -, h27⟩ := hD.exists_mem_cut hg h20 ⟨_, h26, h23⟩
    obtain rfl := V.injective_toCube (h27.trans h23.symm)
    exact (mem_cut.1 hq).2 φ hφ e _ h18
  rw [h7, hv] at h17
  have h23 := h17.1 h22
  have h24 : a * outward (b.2 == D.graph.dir b.1) < 0 := by
    have h25 : outward (b.2 == D.graph.dir b.1) = outward b.2 * outward (D.graph.dir b.1) := by
      cases b.2 <;> cases D.graph.dir b.1 <;> simp [outward]
    by_contra! h26
    refine (mul_neg_of_pos_of_neg h23 h21).not_ge ?_
    rw [h25] at h26
    calc 0 ≤ a' * (σ - σ₀) ^ 2 * (a * (outward b.2 * outward (D.graph.dir b.1))) := by positivity
      _ = _ := by ring
  refine ⟨hk, ?_⟩
  generalize (b.2 == D.graph.dir b.1) = d at h24
  cases d
  · filter_upwards [side_le _ _ h5, (self_mem_nhdsWithin : Ioi x ∈ 𝓝[>] x)] with y h hy
    exact h.2 (mul_pos (by simpa [outward] using h24) (sub_pos.2 hy))
  · filter_upwards [side_le _ _ h5, (self_mem_nhdsWithin : Iio x ∈ 𝓝[<] x)] with y h hy
    exact h.2 (mul_pos_of_neg_of_neg (by simpa [outward] using h24) (sub_neg.2 hy))

/-- **The two ribbons at a crossing.**  If the ribbon at one foot of the handle ends there, then the
ribbon at the other foot starts there. -/
theorem beq_dir_eq_not (hD : V.Shows ρ g X D) (hg : V.IsStraight ρ g) {i : Fin n} {x : ℝ}
    {φ : AttachingMap} (hφ : φ ∈ V.region.feet) {e : Bool} {v v' : Space} (hv : ‖v‖ = ρ φ e)
    (hv' : ‖v'‖ = ρ φ !e) (h : φ e v ∈ V.region.trace {g i (x, 0)})
    (h' : φ (!e) v' ∈ V.region.trace {g i (x, 0)}) {b b' : Fin D.graph.ribbons × Bool}
    (hb : D.strand b.1 (level b.2) = toCube V.height (φ e v))
    (hb' : D.strand b'.1 (level b'.2) = toCube V.height (φ (!e) v')) :
    (b'.2 == D.graph.dir b'.1) = !(b.2 == D.graph.dir b.1) := by
  obtain ⟨k, hk, hk'⟩ := Region.exists_lift (hg.isBandGerm.1 i) h
  obtain ⟨l, hl, hl'⟩ := Region.exists_lift (hg.isBandGerm.1 i) h'
  refine Bool.eq_not_of_ne fun h1 => ?_
  have h2 := hD.isOuterLift hg hφ hv' hl' hl hb'
  rw [h1] at h2
  have h3 := (h2.eventuallyEq hg.isCut (hD.isOuterLift hg hφ hv hk' hk hb)).self_of_nhds
  rw [hk, hl] at h3
  obtain ⟨-, h4, -⟩ := V.region.isFeet.injective φ hφ φ hφ _ _ v'
    (mem_closedBall_zero_iff.2 (hv'.trans_le (hg.isCut.mem φ hφ _).2.le)) v
    (mem_closedBall_zero_iff.2 (hv.trans_le (hg.isCut.mem φ hφ e).2.le)) h3
  cases e <;> simp at h4

end FurtherNotions.RelativeHandlebody.OneHandlebody.Shows

end
