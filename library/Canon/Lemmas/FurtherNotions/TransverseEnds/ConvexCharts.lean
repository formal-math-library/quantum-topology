/-
Regions which look like convex sets can be pushed inwards.
-/
import Canon.Lemmas.FurtherNotions.TransverseEnds.Class
import Canon.Lemmas.FurtherNotions.TransverseEnds.Strict

/-!
# Regions which look like convex sets

Near a point of its boundary let a region of a manifold without boundary look, in some coordinates,
like a convex set with interior points.  Then it can be pushed inwards near this point, towards an
interior point of the convex set.  So it can be pushed inwards near every compact part which
consists of such points.

## Main definitions and results

* `FurtherNotions.TransverseEnds.IsConvexChart I N φ C`: in the coordinates `φ` the region `N` is the
  convex set `C`.
* `FurtherNotions.TransverseEnds.isPushable_of_convexChart`: regions with convex charts can be pushed
  inwards.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In the smooth coordinates `φ` the region `N` is the convex set `C`, which has interior
points. -/
structure IsConvexChart (N : Set W) (φ : OpenPartialHomeomorph W V) (C : Set V) : Prop where
  /-- The coordinates are smooth. -/
  contMDiffOn : ContMDiffOn I 𝓘(ℝ, V) ∞ φ φ.source
  /-- Their inverse is smooth. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, V) I ∞ φ.symm φ.target
  /-- The set is convex. -/
  convex : Convex ℝ C
  /-- The set has interior points. -/
  nonempty : (interior C).Nonempty
  /-- In the coordinates the region is the set. -/
  isImage : φ.IsImage N C

variable {I} {N K : Set W} {φ : OpenPartialHomeomorph W V} {C : Set V}

/-- The coordinates and their inverse are differentiable. -/
theorem IsConvexChart.mdifferentiable (h : IsConvexChart I N φ C) : φ.MDifferentiable I 𝓘(ℝ, V) :=
  ⟨h.contMDiffOn.mdifferentiableOn (by simp), h.contMDiffOn_symm.mdifferentiableOn (by simp)⟩

/-- A function with a nonzero differential, read in smooth coordinates, has a nonzero
differential. -/
theorem IsConvexChart.exists_hasFDerivAt (h : IsConvexChart I N φ C) {p : W} (hp : p ∈ φ.source)
    {f : W → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) (hne : mfderiv I 𝓘(ℝ, ℝ) f p ≠ 0) :
    ∃ g' : V →L[ℝ] ℝ, g' ≠ 0 ∧ HasFDerivAt (fun y => f (φ.symm y)) g' (φ p) := by
  have hinv : φ.symm (φ p) = p := φ.left_inv hp
  have hd := h.mdifferentiable.symm
  have hz : φ p ∈ φ.symm.source := φ.map_source hp
  have hf' : HasMFDerivAt I 𝓘(ℝ, ℝ) f (φ.symm (φ p)) (mfderiv I 𝓘(ℝ, ℝ) f (φ.symm (φ p))) := by
    rw [hinv]
    exact hf.hasMFDerivAt
  have h1 := hf'.comp (φ p) (hd.mdifferentiableAt hz).hasMFDerivAt
  refine ⟨_, fun h0 => ?_, h1.hasFDerivAt⟩
  have hne' : mfderiv I 𝓘(ℝ, ℝ) f (φ.symm (φ p)) ≠ 0 := by
    rw [hinv]
    exact hne
  refine hne' (ContinuousLinearMap.ext fun v => ?_)
  obtain ⟨w, rfl⟩ := hd.mfderiv_surjective hz v
  exact DFunLike.congr_fun h0 w

variable [BoundarylessManifold I W]

/-- The boundary of a region of a manifold without boundary consists of the points which are not
in the interior. -/
theorem notMem_regionBoundary_iff {x : W} (hx : x ∈ N) :
    x ∉ regionBoundary I N ↔ x ∈ interior N := by
  rw [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty, union_empty,
    frontier, Set.mem_sdiff]
  exact ⟨fun h => by_contra fun h' => h ⟨subset_closure hx, h'⟩, fun h h' => h'.2 h⟩

/-- The functions that support a region at a point with a convex chart detect the boundary. -/
theorem IsConvexChart.detectsBoundaryAt (h : IsConvexChart I N φ C) {p : W} (hp : p ∈ φ.source)
    (hpN : p ∈ N) : DetectsBoundaryAt I N p := by
  refine detectsBoundaryAt_of_map (φ := φ)
    ((h.contMDiffOn p hp).contMDiffAt (φ.open_source.mem_nhds hp))
    (h.mdifferentiable.mfderiv_surjective hp) h.convex h.nonempty ((h.isImage hp).2 hpN) ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (φ.open_source.mem_nhds hp), self_mem_nhdsWithin]
      with x hx hxN
    exact (h.isImage hx).2 hxN
  · filter_upwards [φ.open_source.mem_nhds hp] with x hx hxC
    have h1 := (h.isImage.interior hx).1 hxC
    exact (notMem_regionBoundary_iff (interior_subset h1)).2 h1

variable [FiniteDimensional ℝ E] [T2Space W] [IsManifold I ∞ W]

open Classical in
/-- The push in the coordinates `φ` towards the point `c`, with the speed `χ`: the points of `D`
move along the segments to `c`, the others stay. -/
def convexPush (φ : OpenPartialHomeomorph W V) (D : Set W) (c : V) (χ : W → ℝ) (q : ℝ × W) : W :=
  if q.2 ∈ D then φ.symm (φ q.2 + (q.1 * χ q.2) • (c - φ q.2)) else q.2

/-- **A region with a convex chart can be pushed inwards** near every point of the chart. -/
theorem IsConvexChart.exists_isInwardPush_nhds (h : IsConvexChart I N φ C) {p₀ : W}
    (hp₀ : p₀ ∈ φ.source) (hp₀N : p₀ ∈ N) :
    ∃ U ∈ 𝓝 p₀, ∃ P : ℝ × W → W, IsInwardPush I N (U ∩ N) P := by
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1 (φ.open_target.mem_nhds (φ.map_source hp₀))
  -- an interior point of the convex set near the image of `p₀`
  obtain ⟨c, hcB, hcC⟩ : (Metric.ball (φ p₀) r ∩ interior C).Nonempty := by
    have h1 : φ p₀ ∈ closure (interior C) :=
      h.convex.closure_interior_eq_closure_of_nonempty_interior h.nonempty ▸
        subset_closure ((h.isImage hp₀).2 hp₀N)
    exact mem_closure_iff.1 h1 _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  set D : Set W := φ.source ∩ φ ⁻¹' Metric.ball (φ p₀) r with hD
  have hDo : IsOpen D := φ.isOpen_inter_preimage Metric.isOpen_ball
  -- a bump function supported in the ball
  obtain ⟨χ, -, hχD⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) p₀).mem_iff.1
    (hDo.mem_nhds ⟨hp₀, Metric.mem_ball_self hr⟩)
  have hχs : ContMDiff I 𝓘(ℝ, ℝ) ∞ χ := χ.contMDiff
  have hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x => ⟨χ.nonneg, χ.le_one⟩
  have hmul : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → ∀ x, τ * χ x ∈ Icc (0 : ℝ) 1 := fun hτ x =>
    ⟨mul_nonneg hτ.1 (hχ01 x).1, mul_le_one₀ hτ.2 (hχ01 x).1 (hχ01 x).2⟩
  have hball : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → ∀ x ∈ D,
      φ x + (τ * χ x) • (c - φ x) ∈ Metric.ball (φ p₀) r := fun hτ x hx =>
    (convex_ball _ _).add_smul_sub_mem hx.2 hcB (hmul hτ x)
  have hout : ∀ q : ℝ × W, q.2 ∉ tsupport χ → convexPush φ D c χ q = q.2 := fun q hq => by
    unfold convexPush
    split_ifs with hqD
    · rw [image_eq_zero_of_notMem_tsupport hq, mul_zero, zero_smul, add_zero, φ.left_inv hqD.1]
    · rfl
  refine ⟨Function.support χ, χ.support_mem_nhds, convexPush φ D c χ, ⟨?_, fun x => ?_,
    fun τ hτ x hx => ?_, fun τ hτ x hx hxb => ?_, fun p hp f hf => ?_⟩⟩
  · -- smoothness
    rintro ⟨τ, x⟩ ⟨hτ, -⟩
    by_cases hx : x ∈ D
    · have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞ (fun q : ℝ × W => φ q.2)
          (Icc (0 : ℝ) 1 ×ˢ D) :=
        h.contMDiffOn.comp contMDiff_snd.contMDiffOn fun q hq => hq.2.1
      have h2 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × W => q.1 * χ q.2)
          (Icc (0 : ℝ) 1 ×ˢ D) :=
        contMDiff_fst.contMDiffOn.mul (hχs.comp contMDiff_snd).contMDiffOn
      have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, V) ∞
          (fun q : ℝ × W => φ q.2 + (q.1 * χ q.2) • (c - φ q.2)) (Icc (0 : ℝ) 1 ×ˢ D) :=
        h1.add (h2.smul (contMDiffOn_const.sub h1))
      have h4 := h.contMDiffOn_symm.comp h3 fun q hq => hrt (hball hq.1 q.2 hq.2)
      have h5 : Icc (0 : ℝ) 1 ×ˢ D ∈ 𝓝[Icc 0 1 ×ˢ univ] (τ, x) := by
        rw [show Icc (0 : ℝ) 1 ×ˢ D = (Icc 0 1 ×ˢ univ) ∩ (univ ×ˢ D) by ext q; simp [and_comm]]
        exact inter_mem_nhdsWithin _ ((isOpen_univ.prod hDo).mem_nhds ⟨mem_univ _, hx⟩)
      exact ((h4 (τ, x) ⟨hτ, hx⟩).congr (fun q hq => if_pos hq.2)
        (if_pos hx)).mono_of_mem_nhdsWithin h5
    · have hx' : x ∉ tsupport χ := fun h => hx (hχD h)
      refine (contMDiffAt_snd.congr_of_eventuallyEq ?_).contMDiffWithinAt
      filter_upwards [(isOpen_univ.prod (isClosed_tsupport χ).isOpen_compl).mem_nhds
        (show ((τ, x) : ℝ × W) ∈ univ ×ˢ (tsupport χ)ᶜ from ⟨mem_univ _, hx'⟩)] with q hq
      exact hout q hq.2
  · unfold convexPush
    split_ifs with hxD
    · rw [zero_mul, zero_smul, add_zero, φ.left_inv hxD.1]
    · rfl
  · unfold convexPush
    split_ifs with hxD
    · have h1 := hrt (hball hτ x hxD)
      rw [← h.isImage (φ.map_target h1), φ.right_inv h1]
      exact h.convex.add_smul_sub_mem ((h.isImage hxD.1).2 hx) (interior_subset hcC) (hmul hτ x)
    · exact hx
  · -- interior points stay in the interior
    rw [notMem_regionBoundary_iff hx] at hxb
    unfold convexPush
    split_ifs with hxD
    · have h1 := hrt (hball hτ x hxD)
      have h2 : φ.symm (φ x + (τ * χ x) • (c - φ x)) ∈ interior N := by
        rw [← h.isImage.interior (φ.map_target h1), φ.right_inv h1]
        exact h.convex.interior.add_smul_sub_mem ((h.isImage.interior hxD.1).2 hxb) hcC (hmul hτ x)
      exact (notMem_regionBoundary_iff (interior_subset h2)).2 h2
    · exact (notMem_regionBoundary_iff hx).2 hxb
  · -- the speed at a point of the region
    have hpD : p ∈ D := hχD (subset_tsupport _ hp.1)
    have hz : φ p ∈ C := (h.isImage hpD.1).2 hp.2
    obtain ⟨g', hg'0, hg'⟩ := h.exists_hasFDerivAt hpD.1
      (hf.contMDiffAt.mdifferentiableAt (by simp)) hf.mfderiv_ne
    have hχp : 0 < χ p := lt_of_le_of_ne (hχ01 p).1 (Ne.symm hp.1)
    have hpos : 0 < g' (c - φ p) := by
      refine apply_sub_pos_of_mem_interior h.convex hz hcC hg'.hasFDerivWithinAt ?_ ?_ hg'0
      · show f (φ.symm (φ p)) = 0
        rw [φ.left_inv hpD.1, hf.apply_eq]
      · have h1 : Tendsto φ.symm (𝓝[C] (φ p)) (𝓝[N] p) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · have h2 := φ.continuousAt_symm (φ.map_source hpD.1)
            rw [ContinuousAt, φ.left_inv hpD.1] at h2
            exact h2.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
              (φ.open_target.mem_nhds (φ.map_source hpD.1))] with y hy hyt
            rwa [← h.isImage (φ.map_target hyt), φ.right_inv hyt]
        exact h1.eventually hf.nonneg
    have hcurve : HasDerivAt (fun τ : ℝ => φ p + (τ * χ p) • (c - φ p)) (χ p • (c - φ p)) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => τ * χ p) (χ p) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).mul_const (χ p)
      exact (h1.smul_const (c - φ p)).const_add (φ p)
    have h0 : φ p + ((0 : ℝ) * χ p) • (c - φ p) = φ p := by rw [zero_mul, zero_smul, add_zero]
    have h3 := HasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (f := fun τ : ℝ => φ p + (τ * χ p) • (c - φ p)) (l := fun y => f (φ.symm y))
      (by rw [h0]; exact hg') hcurve
    have h4 : (fun τ : ℝ => f (convexPush φ D c χ (τ, p))) =
        (fun y => f (φ.symm y)) ∘ fun τ : ℝ => φ p + (τ * χ p) • (c - φ p) := by
      funext τ
      exact congrArg f (if_pos hpD)
    rw [h4, h3.hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one 0 (left_mem_Icc.2 zero_le_one)), map_smul, smul_eq_mul]
    exact mul_pos hχp hpos

/-- **Regions which look like convex sets can be pushed inwards** near every compact part whose
points have convex charts. -/
theorem isPushable_of_convexChart (hK : IsCompact K) (hKN : K ⊆ N)
    (h : ∀ p ∈ K, ∃ (φ : OpenPartialHomeomorph W V) (C : Set V), IsConvexChart I N φ C ∧
      p ∈ φ.source) : IsPushable I N K := by
  refine ⟨?_, fun {k n m ξ b a} hξ hp ha => ha.velocity_ne hp.2.2.1
    (fun j q hq => (hp.2.2.2.2.2.2.1 j q hq).1) fun j q hq hq1 => ?_⟩
  · have key : ∃ P : ℝ × W → W, IsInwardPush I N (K ∩ N) P := by
      refine hK.induction_on (p := fun K => ∃ P : ℝ × W → W, IsInwardPush I N (K ∩ N) P) ?_ ?_ ?_ ?_
      · exact ⟨fun q => q.2, contMDiff_snd.contMDiffOn, fun _ => rfl, fun _ _ _ hx => hx,
          fun _ _ _ _ hx => hx, fun p hp => absurd hp.1 (notMem_empty p)⟩
      · exact fun s t hst ⟨P, hP⟩ => ⟨P, hP.mono (inter_subset_inter_left _ hst)⟩
      · rintro s t ⟨P, hP⟩ ⟨Q, hQ⟩
        exact ⟨_, union_inter_distrib_right s t N ▸
          hP.comp hQ inter_subset_right inter_subset_right⟩
      · intro x hx
        obtain ⟨φ, C, hφ, hxs⟩ := h x hx
        exact (hφ.exists_isInwardPush_nhds hxs (hKN hx)).imp fun U hU =>
          ⟨mem_nhdsWithin_of_mem_nhds hU.1, hU.2⟩
    exact key.imp fun P hP => hP.mono fun x hx => ⟨hx, hKN hx⟩
  · have hmem : a j q ∈ K := by
      obtain ⟨i, i', hi⟩ := hp.2.2.2.2.2.2.2.1 j
      obtain ⟨s, t⟩ := q
      rcases hq1 with h1 | h1 <;> simp only at h1 <;> subst h1
      · rw [(hi t hq.2).1]
        exact hξ i _ ⟨neg_le_neg hq.2.2, neg_le.1 hq.2.1⟩
      · rw [(hi t hq.2).2]
        exact hξ i' _ hq.2
    obtain ⟨φ, C, hφ, hxs⟩ := h _ hmem
    exact hφ.detectsBoundaryAt hxs (hKN hmem)

end FurtherNotions.TransverseEnds
