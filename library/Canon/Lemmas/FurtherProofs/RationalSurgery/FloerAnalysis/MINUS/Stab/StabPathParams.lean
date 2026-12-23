/-
The cut-offs and constants of the path of a long neck.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Stab.StabPath

/-!
# The cut-offs and constants of the path of a long neck

Cut-offs of the neck exist for every radius with one bound.  About finitely many tuples with one
point at the centre there is an open set with a cut-off of the other points that vanishes off a
compact set of tuples of distinct points far from the centre and off given points.  The sizes of a
metric are bounded on the fixed disc.  So, for short parameters, the twist of a long neck is small
against the sizes and its zone misses the marked points of the model.

## Main results

* `FloerAnalysis.Stab.exists_neckCutoff`: cut-offs of the neck.
* `FloerAnalysis.Stab.exists_othersCutoff`: the open set and the cut-off of the others.
* `FloerAnalysis.Stab.eventually_isNeckZone`: short parameters give a zone with a small twist.
* `FloerAnalysis.Stab.IsNeckZone.metricSize_mem`: the sizes on the core.
* `FloerAnalysis.Stab.IsNeckZone.le_metricSize`: the sizes on the neck.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Stab

open _root_.FloerAnalysis _root_.FloerAnalysis.Stab
open FurtherProofs.RationalSurgery
open PairBlend

/-- Cut-offs of the neck with one bound for every radius. -/
theorem exists_neckCutoff :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ β : ℂ → ℝ, IsNeckCutoff β B r := by
  let f : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hf : ContDiff ℝ ∞ f := f.contDiff
  have hc : Continuous fun w => ‖fderiv ℝ (f : ℂ → ℝ) w‖ * ‖w‖ :=
    (hf.continuous_fderiv (by simp)).norm.mul continuous_norm
  have hs : HasCompactSupport fun w => ‖fderiv ℝ (f : ℂ → ℝ) w‖ * ‖w‖ :=
    ((f.hasCompactSupport.fderiv ℝ).norm).mul_right
  obtain ⟨B, hB⟩ := hc.bounded_above_of_compact_support hs
  refine ⟨max B 0, le_max_right _ _, fun r hr hr1 =>
    ⟨fun ζ => f (r⁻¹ • ζ), hr, hr1, le_max_right _ _, hf.comp (contDiff_const_smul _),
      fun ζ => ⟨f.nonneg, f.le_one⟩, fun ζ hζ => f.one_of_mem_closedBall ?_,
      fun ζ hζ => f.zero_of_le_dist ?_, fun ζ => ?_⟩⟩
  · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
      inv_mul_le_iff₀ hr]
    simpa [f] using hζ
  · rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, le_inv_mul_iff₀ hr]
    simpa [f, mul_comm] using hζ
  · rw [fderiv_comp_smul]
    have h := (Real.le_norm_self _).trans (hB (r⁻¹ • ζ))
    refine le_trans (le_of_eq ?_) (h.trans (le_max_left B 0))
    rw [norm_smul, norm_smul]
    ring

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
  {c c₀ : BoundaryCoordinates X 1}

omit [RiemannSurface X] in
/-- A point off the disc of the coordinate is on the far side. -/
theorem mem_farSide_of_notMem [T2Space X] (ht : (c₀.coord 0).target = ball 0 4) {a : X}
    (ha : a ∉ (c₀.coord 0).source) : a ∈ farSide c₀ := by
  rw [farSide, (isClosed_disc ht (by norm_num : (3 : ℝ) < 4)).isOpen_compl.interior_eq]
  exact notMem_disc ht (by norm_num) ha

/-- The sizes of a metric on the fixed disc lie between positive bounds, which surround one. -/
theorem exists_neckSize (ht : (c₀.coord 0).target = ball 0 4)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) :
    ∃ μ M : ℝ, 0 < μ ∧ (1 : ℝ) ∈ Icc μ M ∧ ∀ ζ ∈ closedBall (0 : ℂ) 2,
      g.inner ((c₀.coord 0).symm ζ) (Stab.planeDeriv (c₀.coord 0).symm ζ 1)
        (Stab.planeDeriv (c₀.coord 0).symm ζ 1) ∈ Icc μ M := by
  set e := c₀.coord 0
  have hsub : closedBall (0 : ℂ) 2 ⊆ e.target := ht ▸ closedBall_subset_ball (by norm_num)
  have he := contMDiffOn_symm_of_mem_maximalAtlas (c₀.coord_mem 0)
  have he' := contMDiffOn_of_mem_maximalAtlas (c₀.coord_mem 0)
  have hmd : ∀ ζ ∈ closedBall (0 : ℂ) 2, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) e.symm ζ := fun ζ hζ =>
    (he.contMDiffAt (e.open_target.mem_nhds (hsub hζ))).mdifferentiableAt (by simp)
  have hcont := (continuousOn_areaJacobian hg e.open_target (contMDiffOn_real he)).mono hsub
  have hpos : ∀ ζ ∈ closedBall (0 : ℂ) 2, 0 < areaJacobian g e.symm ζ := fun ζ hζ =>
    areaJacobian_pos hg (hmd ζ hζ) (derivAt_ne_zero e.symm he he' (hsub hζ))
  obtain ⟨μ, hμ, hle⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_forall_le' hcont hpos
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 2).bddAbove_image hcont
  refine ⟨min μ 1, max M 1, lt_min hμ one_pos, ⟨min_le_right _ _, le_max_right _ _⟩,
    fun ζ hζ => ?_⟩
  have h : g.inner (e.symm ζ) (Stab.planeDeriv e.symm ζ 1) (Stab.planeDeriv e.symm ζ 1) =
      areaJacobian g e.symm ζ := (areaJacobian_eq_inner_self hg (hmd ζ hζ)).symm
  rw [h]
  exact ⟨(min_le_left _ _).trans (hle ζ hζ),
    (hM (mem_image_of_mem _ hζ)).trans (le_max_left _ _)⟩

omit [RiemannSurface X] in
/-- For short parameters finitely many points miss the annulus of the cut-off. -/
theorem eventually_notMem_annulus {Mk : Set X} (hMk : Mk.Finite) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ a ∈ Mk,
      ¬ (t ^ 5 ≤ ‖c₀.coord 0 a‖ ∧ ‖c₀.coord 0 a‖ ≤ 2 * t ^ 5) := by
  refine hMk.eventually_all.2 fun a _ => ?_
  rcases (norm_nonneg (c₀.coord 0 a)).eq_or_lt with h | h
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rintro ⟨h1, -⟩
    linarith [pow_pos ht 5]
  · have hT : Tendsto (fun t : ℝ => 2 * t ^ 5) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds ((by fun_prop : Continuous fun t : ℝ => 2 * t ^ 5).tendsto'
        0 0 (by norm_num))
    filter_upwards [hT.eventually (Iio_mem_nhds h)] with t ht
    rintro ⟨-, h2⟩
    linarith

variable [Nonempty X] {m : ℕ}

/-- **The open set and the cut-off of the others.**  About finitely many tuples of distinct points
with one point at the centre and the others outside the disc and off a closed set there is an open
set; its tuples have one point inside `‖ζ‖ < 1` and others at which the cut-off is one. -/
theorem exists_othersCutoff [CompactSpace X] (ht : (c₀.coord 0).target = ball 0 4)
    {Mk : Set X} (hMk : IsClosed Mk) {Ξ : Set (SymmetricProductSpace X (m + 1))} (hΞ : Ξ.Finite)
    (hcentre : ∀ ξ ∈ Ξ, c₀.point 0 ∈ points ξ ∧ (points ξ).Nodup ∧
      ∀ a ∈ points ξ, a ∈ (c₀.coord 0).source → a = c₀.point 0)
    (hMkΞ : ∀ ξ ∈ Ξ, ∀ a ∈ points ξ, a ≠ c₀.point 0 → a ∉ Mk) :
    ∃ (χ₃ : SymmetricProductSpace X m → ℝ) (K₃ : Set (SymmetricProductSpace X m))
      (O : Set (SymmetricProductSpace X (m + 1))),
      ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℝ) ∞ χ₃ ∧ (∀ x, χ₃ x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x ∉ K₃, χ₃ x = 0) ∧ IsCompact K₃ ∧ (∀ x ∈ K₃, (points x).Nodup) ∧
      (∀ x ∈ K₃, ∀ a ∈ points x, a ∈ farSide c₀ ∧ a ∉ Mk) ∧ IsOpen O ∧ Ξ ⊆ O ∧
      ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m), points x = b ::ₘ points x₃ ∧
        (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧ χ₃ x₃ = 1 ∧
        ∀ a ∈ points x₃, a ∈ farSide c₀ := by
  classical
  have : Nonempty (SymmetricProductSpace X m) := ⟨SymmetricProductSpace.mk fun _ => c₀.point 0⟩
  have : CompactSpace (SymmetricProductSpace X m) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set G : Set (SymmetricProductSpace X m) :=
    {x | (points x).Nodup} ∩ {x | ∀ a ∈ points x, a ∈ farSide c₀ ∩ Mkᶜ} with hG
  have hGo : IsOpen G :=
    isOpen_setOf_nodup.inter (isOpen_setOf_forall_mem (isOpen_interior.inter hMk.isOpen_compl))
  -- the others of the given tuples
  have hothers : ∀ ξ ∈ Ξ, ∃ x₃ ∈ G, points ξ = c₀.point 0 ::ₘ points x₃ := by
    intro ξ hξ
    obtain ⟨hc, hn, honly⟩ := hcentre ξ hξ
    obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hc
    have hcard : Multiset.card R = m := by
      have := card_points ξ
      rw [hR, Multiset.card_cons] at this
      omega
    obtain ⟨hcR, hRn⟩ := Multiset.nodup_cons.1 (hR ▸ hn)
    obtain ⟨x₃, hx₃⟩ : ∃ x₃ : SymmetricProductSpace X m, points x₃ = R := ⟨⟨R, hcard⟩, rfl⟩
    refine ⟨x₃, ⟨show (points x₃).Nodup from hx₃.symm ▸ hRn, fun a ha => ?_⟩, hx₃.symm ▸ hR⟩
    have haξ : a ∈ points ξ := by
      rw [hR]
      exact Multiset.mem_cons_of_mem (hx₃ ▸ ha)
    have hne : a ≠ c₀.point 0 := fun he => hcR (he ▸ hx₃ ▸ ha)
    exact ⟨mem_farSide_of_notMem ht fun hs => hne (honly a haξ hs), hMkΞ ξ hξ a haξ hne⟩
  choose! F hFG hFξ using hothers
  obtain ⟨K₃, hK₃, hFK, hK₃G⟩ := exists_compact_between (hΞ.image F).isCompact hGo
    (image_subset_iff.2 hFG)
  obtain ⟨χ, h0, h1, hI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (I := 𝓘(ℝ, Fin m → ℂ)) (n := ⊤) (isOpen_interior (s := K₃)).isClosed_compl
    (hΞ.image F).isClosed (disjoint_compl_left.mono_right hFK)
  set U : Set (SymmetricProductSpace X m) := interior {x | χ x = 1} ∩ interior K₃ with hU
  have hFU : F '' Ξ ⊆ U :=
    subset_inter (subset_interior_iff_mem_nhdsSet.2 h1) hFK
  set W : Set X := (c₀.coord 0).source ∩ c₀.coord 0 ⁻¹' ball 0 1 with hW
  have hWo : IsOpen W := (c₀.coord 0).isOpen_inter_preimage isOpen_ball
  have hdisj : Disjoint (OpenPartialHomeomorph.ofSet (farSide c₀) isOpen_interior).target W :=
    disjoint_left.2 fun x hx ⟨hx₀, hx1⟩ => by
      linarith [norm_coord_of_mem_farSide hx hx₀, mem_ball_zero_iff.1 hx1]
  set Z := splitChart (d := m) (OpenPartialHomeomorph.ofSet (farSide c₀) isOpen_interior) hWo hdisj
  refine ⟨χ, K₃, Z '' (Z.source ∩ U ×ˢ univ), χ.contMDiff, hI,
    fun x hx => h0.self_of_nhdsSet x fun h => hx (interior_subset h), hK₃,
    fun x hx => (hK₃G hx).1, fun x hx a ha => (hK₃G hx).2 a ha,
    Z.isOpen_image_of_subset_source
      (Z.open_source.inter ((isOpen_interior.inter isOpen_interior).prod isOpen_univ))
      inter_subset_left, fun ξ hξ => ?_, ?_⟩
  · have hs : (F ξ, c₀.point 0) ∈ Z.source := (mem_splitChart_source _ _ _).2
      ⟨fun a ha => ((hFG ξ hξ).2 a ha).1, c₀.point_mem 0, by
        rw [mem_preimage, c₀.coord_point 0, mem_ball_zero_iff, norm_zero]
        exact one_pos⟩
    refine ⟨(F ξ, c₀.point 0), ⟨hs, hFU (mem_image_of_mem F hξ), mem_univ _⟩,
      SymmetricProductSpace.ext ?_⟩
    rw [coe_splitChart, points_gluePoint, hFξ ξ hξ]
    exact congrArg (_ ::ₘ ·) (Multiset.map_id _)
  · rintro _ ⟨⟨x₃, b⟩, ⟨hs, hx₃, -⟩, rfl⟩
    obtain ⟨hfar, hb⟩ := (mem_splitChart_source _ _ _).1 hs
    refine ⟨b, x₃, ?_, ⟨hb.1, mem_ball_zero_iff.1 hb.2⟩, interior_subset (s := {x | χ x = 1}) hx₃.1,
      fun a ha => hfar a ha⟩
    rw [coe_splitChart, points_gluePoint]
    exact congrArg (_ ::ₘ ·) (Multiset.map_id _)

/-- **Short parameters** give a zone with a twist of the order of `t ^ 10`. -/
theorem eventually_isNeckZone {B : ℝ} (hB : 0 ≤ B) {χ₃ : SymmetricProductSpace X m → ℝ}
    {K₃ : Set (SymmetricProductSpace X m)} (hχ : ContMDiff 𝓘(ℝ, Fin m → ℂ) 𝓘(ℝ, ℝ) ∞ χ₃)
    (hχI : ∀ x, χ₃ x ∈ Icc (0 : ℝ) 1) (hχ0 : ∀ x ∉ K₃, χ₃ x = 0) (hK : IsCompact K₃)
    (hnd : ∀ x ∈ K₃, (points x).Nodup) (hfar : ∀ x ∈ K₃, ∀ a ∈ points x, a ∈ farSide c₀)
    {κ : AngleTorus → ℝ} (hκ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ κ) (hκI : ∀ e, κ e ∈ Icc (0 : ℝ) 1)
    (hκ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' closedBall 0 (5 / 2), κ e = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (c : BoundaryCoordinates X 1) (β : ℂ → ℝ),
      IsShrunkCoordinate c c₀ (t ^ 20) → IsNeckCutoff β B (t ^ 5) →
      IsNeckZone c c₀ (t ^ 5) B (t ^ 20) β χ₃ κ K₃ ∧
        ∀ q ∈ zoneCore (t ^ 5) K₃, ‖neckTwist χ₃ κ (t ^ 20) β q‖ ≤ C * t ^ 10 := by
  obtain ⟨ε, hε, C, hC, hbound⟩ := exists_blendTwist_bound (δ := 1 / 2) (by norm_num) hB
  have hT : ∀ (a : ℝ) (n : ℕ) (b : ℝ), n ≠ 0 → 0 < b → ∀ᶠ t : ℝ in 𝓝[>] 0, a * t ^ n < b :=
    fun a n b hn hb => (tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => a * t ^ n).tendsto' 0 0
        (by simp [hn]))).eventually (Iio_mem_nhds hb)
  refine ⟨C, hC, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hT 8 15 1 (by norm_num) one_pos,
    hT 3 5 1 (by norm_num) one_pos, hT 1 15 (2 * ε) (by norm_num) (by linarith),
    hT C 10 (1 / 2) (by norm_num) (by norm_num)] with t (ht : 0 < t) h8 h3 hεt hhalf
  intro c β hc hβ
  have hr : (0 : ℝ) < t ^ 5 := by positivity
  have hl : 8 * t ^ 20 ≤ t ^ 5 := by nlinarith
  have htw : ∀ q : ℂ × AngleTorus, t ^ 5 / 2 < ‖q.1‖ → ‖q.1‖ < 3 * t ^ 5 →
      centredLift q.2 ∈ offLattice torusPeriods (1 / 2) → _ := fun q hq1 hq2 hq3 =>
    hbound (t ^ 20 / 4) (t ^ 5) β (by positivity) hβ q (norm_pos_iff.1 (by linarith))
      (by nlinarith) (by linarith) hq3
  have hle : ∀ q : ℂ × AngleTorus, t ^ 5 / 2 < ‖q.1‖ →
      C * (t ^ 20 / 4 / ‖q.1‖ ^ 2) ≤ C * t ^ 10 := fun q hq => by
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq.le 2)
      (pow_nonneg ht.le 10)]
  have hzone : IsNeckZone c c₀ (t ^ 5) B (t ^ 20) β χ₃ κ K₃ :=
    ⟨hc, hβ, hl, h3.le, hχ, hχI, hχ0, hK, hnd, hfar, hκ, hκI, hκ0, fun q h1 h2 h3' => by
      obtain ⟨hd, hn, rest⟩ := htw q h1 h2 h3'
      exact ⟨hd, hn.trans ((hle q h1).trans hhalf.le), rest⟩⟩
  refine ⟨hzone, fun q hq => ?_⟩
  have hqs := hzone.zoneCore_subset hq
  obtain ⟨-, ⟨h1, h2⟩, he⟩ := (hzone.mem_source_iff).1 hqs
  obtain ⟨-, hn, -⟩ := htw q.2 h1 h2 (centredLift_mem_offLattice_half he)
  exact (hzone.norm_neckTwist_le hqs).2.trans (hn.trans (hle q.2 h1))

namespace IsNeckZone

variable {r B l : ℝ} {β : ℂ → ℝ} {χ₃ : SymmetricProductSpace X m → ℝ} {κ : AngleTorus → ℝ}
  {K₃ : Set (SymmetricProductSpace X m)} (h : IsNeckZone c c₀ r B l β χ₃ κ K₃)

include h

/-- **The sizes on the core** of a metric equal to that of the surface and the flat one off the
discs of radius two. -/
theorem metricSize_mem
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
    (hold : ∀ x ∉ (c.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
      g'.inner (oldMap c x) (Stab.planeDeriv (oldMap c) x v) (Stab.planeDeriv (oldMap c) x w) =
        g.inner x v w)
    (hnew : ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
      g'.inner (newMap c e) (Stab.planeDeriv (newMap c) e v) (Stab.planeDeriv (newMap c) e w) =
        AngleTorus.flatMetric.inner e v w)
    {μ M : ℝ} (h1 : (1 : ℝ) ∈ Icc μ M) (hμM : ∀ ζ ∈ closedBall (0 : ℂ) 2,
      g.inner ((c₀.coord 0).symm ζ) (Stab.planeDeriv (c₀.coord 0).symm ζ 1)
        (Stab.planeDeriv (c₀.coord 0).symm ζ 1) ∈ Icc μ M)
    {q : SymmetricProductSpace X m × (ℂ × AngleTorus)} (hq : q ∈ zoneCore r K₃) :
    g'.inner (oldPiece c ((neckAnnulus c₀ r).symm q.2.1))
        (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm q.2.1)
          (Stab.planeDeriv (neckAnnulus c₀ r).symm q.2.1 1))
        (Stab.planeDeriv (oldPiece c) ((neckAnnulus c₀ r).symm q.2.1)
          (Stab.planeDeriv (neckAnnulus c₀ r).symm q.2.1 1)) ∈ Icc μ M ∧
      g'.inner (puncturedPiece c q.2.2) (Stab.planeDeriv (puncturedPiece c) q.2.2 1)
        (Stab.planeDeriv (puncturedPiece c) q.2.2 1) ∈ Icc μ M := by
  obtain ⟨-, ⟨hr1, hr2⟩, he⟩ := hq
  have hζt : q.2.1 ∈ (c₀.coord 0).target := by
    rw [h.shrunk.target₀, mem_ball_zero_iff]
    linarith [h.radius, h.cutoff.pos]
  have hx : (c₀.coord 0).symm q.2.1 ∉ (c.coord 0).symm '' ball 0 2 := by
    rintro ⟨w, hw, hwx⟩
    have hwt : w ∈ (c.coord 0).target := by
      rw [h.shrunk.target]
      exact ball_subset_ball (by norm_num) hw
    have hv := h.shrunk.coord_eq _ ((c.coord 0).map_target hwt)
    rw [(c.coord 0).right_inv hwt, hwx, (c₀.coord 0).right_inv hζt] at hv
    rw [hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg h.shrunk.pos.le] at hr1
    nlinarith [mem_ball_zero_iff.1 hw, h.shrunk.pos, h.long]
  constructor
  · refine (Eq.symm (hold _ hx (Stab.planeDeriv (c₀.coord 0).symm q.2.1 1)
      (Stab.planeDeriv (c₀.coord 0).symm q.2.1 1))) ▸ hμM q.2.1 ?_
    exact mem_closedBall_zero_iff.2 (by linarith [h.radius])
  · have he2 : q.2.2 ∉ (torusCoordinates.coord 0).symm '' ball 0 2 :=
      fun hh => he (image_mono (ball_subset_ball (by norm_num)) hh)
    refine (Eq.symm (hnew _ he2 1 1)) ▸ ?_
    rw [AngleTorus.flatMetric_inner]
    simpa using h1

/-- **The sizes on the neck**: a metric equal to that of the surface and the flat one off the
discs of radius two is bounded below by the coordinate on the annulus of the cut-off and by the
plane off the puncture. -/
theorem le_metricSize
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g)
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
    (hold : ∀ x ∉ (c.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
      g'.inner (oldMap c x) (Stab.planeDeriv (oldMap c) x v) (Stab.planeDeriv (oldMap c) x w) =
        g.inner x v w)
    (hnew : ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
      g'.inner (newMap c e) (Stab.planeDeriv (newMap c) e v) (Stab.planeDeriv (newMap c) e w) =
        AngleTorus.flatMetric.inner e v w)
    {μ M : ℝ} (h1 : (1 : ℝ) ∈ Icc μ M) (hμM : ∀ ζ ∈ closedBall (0 : ℂ) 2,
      g.inner ((c₀.coord 0).symm ζ) (Stab.planeDeriv (c₀.coord 0).symm ζ 1)
        (Stab.planeDeriv (c₀.coord 0).symm ζ 1) ∈ Icc μ M) :
    (∀ x ∈ (oldMap c).source, x ∈ (c₀.coord 0).source → r ≤ ‖c₀.coord 0 x‖ →
      ‖c₀.coord 0 x‖ ≤ 2 * r → ∀ v : ℂ, μ * ‖Stab.planeDeriv (c₀.coord 0) x v‖ ^ 2 ≤
        g'.inner (oldMap c x) (Stab.planeDeriv (oldMap c) x v) (Stab.planeDeriv (oldMap c) x v)) ∧
      ∀ e ∉ (torusCoordinates.coord 0).symm '' closedBall 0 2, ∀ v : ℂ,
        μ * ‖v‖ ^ 2 ≤
          g'.inner (newMap c e) (Stab.planeDeriv (newMap c) e v) (Stab.planeDeriv (newMap c) e
              v) := by
  refine ⟨fun x _ hx₀ hrx hxr v => ?_, fun e he v => ?_⟩
  · have hx : x ∉ (c.coord 0).symm '' ball 0 2 := by
      rintro ⟨w, hw, rfl⟩
      have hwt : w ∈ (c.coord 0).target :=
        h.shrunk.target ▸ ball_subset_ball (by norm_num) hw
      rw [h.shrunk.coord_eq _ ((c.coord 0).map_target hwt), (c.coord 0).right_inv hwt, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg h.shrunk.pos.le] at hrx
      nlinarith [mem_ball_zero_iff.1 hw, h.shrunk.pos, h.long]
    obtain ⟨hζt, hle⟩ : c₀.coord 0 x ∈ (c₀.coord 0).target ∧ ‖c₀.coord 0 x‖ ≤ 2 :=
      ⟨(c₀.coord 0).map_source hx₀, by linarith [h.radius]⟩
    obtain ⟨hmem, hD, hinv⟩ := biholomorphism_derivative (c₀.coord 0)
      (contMDiffOn_of_mem_maximalAtlas (c₀.coord_mem 0))
      (contMDiffOn_symm_of_mem_maximalAtlas (c₀.coord_mem 0))
    set a := Stab.planeDeriv (c₀.coord 0) x v
    set D := Stab.planeDeriv (c₀.coord 0).symm (c₀.coord 0 x)
    have hD11 := (hμM _ (mem_closedBall_zero_iff.2 hle)).1
    rw [(c₀.coord 0).left_inv hx₀] at hD11
    rw [hold x hx, show v = D a from (hinv x hx₀ v).symm]
    let G : ℂ →L[ℝ] ℂ →L[ℝ] ℝ := g.inner x
    have hval := invariantForm_apply (B := G.bilinearComp D D) (fun a b => g.symm _ _ _)
      (fun a b => (congrArg₂ (fun z z' => G z z') ((hD _ hζt).2 a) ((hD _ hζt).2 b)).trans
        (hg _ _ _)) a a
    rw [real_inner_self_eq_norm_sq] at hval
    exact (mul_le_mul_of_nonneg_right hD11 (sq_nonneg _)).trans_eq hval.symm
  · rw [hnew e (fun hh => he (image_mono ball_subset_closedBall hh)), AngleTorus.flatMetric_inner,
      ← Complex.normSq_apply, ← Complex.normSq_eq_norm_sq]
    exact mul_le_of_le_one_left (Complex.normSq_nonneg _) h1.1

/-- **The zone misses the marked points of the model.** -/
theorem notMem_modelMarked {Mk : Set X} (hMk₃ : ∀ x ∈ K₃, ∀ a ∈ points x, a ∉ Mk)
    (hann : ∀ a ∈ Mk, ¬ (r ≤ ‖c₀.coord 0 a‖ ∧ ‖c₀.coord 0 a‖ ≤ 2 * r))
    {q : SymmetricProductSpace X m × (ℂ × AngleTorus)} (hq : q ∈ zoneCore r K₃)
    {z : ModelSurface c} (hz : z ∈ points (neckZoneChart c c₀ r q)) :
    z ∉ modelMarked c Mk := by
  have hqs := h.zoneCore_subset hq
  obtain ⟨hfar, -, -⟩ := (h.mem_source_iff).1 hqs
  obtain ⟨hxq, ⟨hr1, hr2⟩, he⟩ := hq
  obtain ⟨a, has, ha₀, hval, hpts, hnew, hold⟩ := h.points_zone hqs
  obtain ⟨⟨hns, hnc⟩, hnv⟩ := neck_coord c h.shrunk.target
  obtain ⟨hn₀, hn4⟩ := (h.shrunk.mem_source _).1 hnc
  have hes : q.2.2 ∈ (newMap c).source :=
    ((mem_zoneChart_source _ _ _ _ _ _ _).1 hqs).2.2.2.1.1
  rintro (rfl | ⟨b, ⟨hbM, hbc⟩, rfl⟩)
  · rw [hpts, Multiset.mem_cons, Multiset.mem_cons] at hz
    rcases hz with hz | hz | hz
    · obtain ⟨-, -, hys, hyv⟩ := coord_of_oldMap_eq_newMap c hns hes hz
      refine he ⟨torusCoordinates.coord 0 q.2.2, mem_ball_zero_iff.2 ?_,
        (torusCoordinates.coord 0).left_inv hys⟩
      rw [hyv, hnv, norm_inv]
      norm_num
    · obtain rfl := (oldMap c).injOn hns has hz
      rw [hval] at hn4
      linarith [h.long, h.shrunk.pos]
    · obtain ⟨x, hx, hxe⟩ := Multiset.mem_map.1 hz
      obtain rfl := (oldMap c).injOn (hold x hx).1 hns hxe
      linarith [norm_coord_of_mem_farSide (hfar _ hx) hn₀, h.long, h.radius, h.shrunk.pos]
  · have hbs : b ∈ (oldMap c).source := by
      rw [oldMap_source]
      exact notMem_small_disc c hbc
    rw [hpts, Multiset.mem_cons, Multiset.mem_cons] at hz
    rcases hz with hz | hz | hz
    · exact hbc (coord_of_oldMap_eq_newMap c hbs hes hz).1
    · obtain rfl := (oldMap c).injOn hbs has hz
      exact hann b hbM ⟨hval.symm ▸ hr1, hval.symm ▸ hr2⟩
    · obtain ⟨x, hx, hxe⟩ := Multiset.mem_map.1 hz
      obtain rfl := (oldMap c).injOn (hold x hx).1 hbs hxe
      exact hMk₃ _ hxq _ hx hbM

end IsNeckZone

end FurtherProofs.RationalSurgery.FloerAnalysis.Stab

end
