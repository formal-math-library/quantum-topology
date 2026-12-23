/-
Existence of finitely many positively oriented coordinate systems with boxes.
-/
import Canon.Lemmas.Gauge.CylinderDecay.Bridge.Charts
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.SmoothDomain
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Existence of coordinate systems with boxes

Every open cover of a closed oriented three-manifold is refined by the coordinate systems, boxes
and partition of unity of a `Gauge.CylinderDecay.Charts`.

The outer boxes come from a finite cover by large cubes.  The middle part of each large cube is
divided into small cubes, small against the distance, in every chart, between the middle part of
one large cube and the complement of the whole cube; these are the inner boxes.

## Main results

* `Gauge.CylinderDecay.exists_isPositiveSystem`: small positive systems around every point.
* `Gauge.CylinderDecay.exists_charts`: the systems with boxes and partition exist.
-/

open Set Filter Module Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.CylinderDecay

universe u v

/-- The standard orientation of coordinate space. -/
def coordOrientation : Manifold.Orientation 𝓘(ℝ, Coord) Coord :=
  Manifold.Orientation.ofModel 𝓘(ℝ, Coord)
    ((Pi.basisFun ℝ (Fin 3)).reindex (finCongr (Module.finrank_fin_fun ℝ).symm)).orientation

/-- An open box around a point with equal sides is a ball. -/
theorem openBox_sub_add (a : Coord) {r : ℝ} (hr : 0 < r) :
    openBox (fun i => a i - r) (fun i => a i + r) = ball a r := by
  rw [ball_pi a hr]
  simp only [openBox, Real.ball_eq_Ioo]

/-- A closed box around a point with equal sides is a closed ball. -/
theorem Icc_sub_add (a : Coord) {r : ℝ} (hr : 0 ≤ r) :
    Icc (fun i => a i - r) (fun i => a i + r) = closedBall a r := by
  rw [closedBall_pi a hr, ← pi_univ_Icc]
  simp only [Real.closedBall_eq_Icc]

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

/-- A system whose inverse preserves the standard orientation of coordinate space is positive. -/
theorem isPositiveSystem_of_preservesAt {e : OpenPartialHomeomorph M Coord}
    (he : ∀ y ∈ e.target, coordOrientation.PreservesAt o e.symm y) : IsPositiveSystem o e := by
  intro y hy
  obtain ⟨A, hA, hAo⟩ := he y hy
  let A' : Coord ≃ₗ[ℝ] TangentSpace (𝓡 3) (e.symm y) := A
  let b := (Pi.basisFun ℝ (Fin 3)).reindex (finCongr (Module.finrank_fin_fun ℝ).symm)
  have h : _root_.Orientation.reindex ℝ (TangentSpace (𝓡 3) (e.symm y))
      (finCongr A'.finrank_eq)
      (_root_.Orientation.map (Fin (finrank ℝ Coord)) A' b.orientation) = o.toFun (e.symm y) := hAo
  rw [← Basis.orientation_map, ← Basis.orientation_reindex] at h
  refine ⟨(Pi.basisFun ℝ (Fin 3)).map A', fun i => ?_, Eq.trans ?_ h⟩
  · rw [Basis.map_apply, Pi.basisFun_apply]
    exact hA _
  congr 1
  ext i
  refine ((Basis.reindex_apply _ _ _).trans (Basis.map_apply _ _ _)).trans
    (Eq.trans (congrArg A' ?_) ((Basis.reindex_apply (b.map A') _ i).trans
      (Basis.map_apply b A' _)).symm)
  refine Eq.trans ?_ (Basis.reindex_apply (Pi.basisFun ℝ (Fin 3))
    (finCongr (Module.finrank_fin_fun ℝ).symm) _).symm
  exact congrArg (Pi.basisFun ℝ (Fin 3)) (Fin.ext rfl)

variable {κ : Type v}

/-- Around every point there is a smooth positive system inside a member of an open cover. -/
theorem exists_isPositiveSystem (o : Manifold.Orientation (𝓡 3) M) {S : κ → Set M}
    (hS : ∀ a, IsOpen (S a)) {p : M} {k : κ} (hp : p ∈ S k) :
    ∃ e : OpenPartialHomeomorph M Coord,
      IsSmoothSystem e ∧ IsPositiveSystem o e ∧ p ∈ e.source ∧ e.source ⊆ S k := by
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] Coord := EuclideanSpace.equiv (Fin 3) ℝ
  let R : Coord ≃L[ℝ] Coord := ContinuousLinearEquiv.neg ℝ
  -- A smooth system at `p`, positive at `p` after a reflection.
  suffices h : ∃ e : OpenPartialHomeomorph M Coord,
      ContMDiffOn (𝓡 3) 𝓘(ℝ, Coord) ∞ e e.source ∧
        ContMDiffOn 𝓘(ℝ, Coord) (𝓡 3) ∞ e.symm e.target ∧ p ∈ e.source ∧
          coordOrientation.PreservesAt o e.symm (e p) by
    obtain ⟨e, h1, h2, hpe, hpos⟩ := h
    have hev := hpos.eventually
      ((h2.contMDiffAt (e.open_target.mem_nhds (e.map_source hpe))).of_le (by norm_cast))
    obtain ⟨U, hU, hUo, hpU⟩ := _root_.eventually_nhds_iff.1 hev
    have hV : IsOpen (e.source ∩ e ⁻¹' U ∩ S k) :=
      (e.isOpen_inter_preimage hUo).inter (hS k)
    refine ⟨e.restrOpen _ hV, ⟨h1.mono inter_subset_left, h2.mono inter_subset_left⟩,
      isPositiveSystem_of_preservesAt ?_, ⟨hpe, ⟨hpe, hpU⟩, hp⟩, fun q hq => hq.2.2⟩
    intro y hy
    exact hU y (by simpa [e.right_inv hy.1] using hy.2.1.2)
  let e : OpenPartialHomeomorph M Coord :=
    (chartAt (EuclideanSpace ℝ (Fin 3)) p).transHomeomorph L.toHomeomorph
  have h1 : ContMDiffOn (𝓡 3) 𝓘(ℝ, Coord) ∞ e e.source :=
    L.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_chart
  have h2 : ContMDiffOn 𝓘(ℝ, Coord) (𝓡 3) ∞ e.symm e.target :=
    contMDiffOn_chart_symm.comp L.symm.contDiff.contMDiff.contMDiffOn fun _ hy => hy
  have hpe : p ∈ e.source := mem_chart_source _ p
  have hd : e.MDifferentiable (𝓡 3) 𝓘(ℝ, Coord) :=
    ⟨h1.mdifferentiableOn (by simp), h2.mdifferentiableOn (by simp)⟩
  rcases coordOrientation.preservesAt_or_neg o
    (hd.symm.mfderiv_bijective (e.map_source hpe)) with hpos | hneg
  · exact ⟨e, h1, h2, hpe, hpos⟩
  refine ⟨e.transHomeomorph R.toHomeomorph, R.contDiff.contMDiff.comp_contMDiffOn h1,
    h2.comp R.symm.contDiff.contMDiff.contMDiffOn fun _ hy => hy, hpe, ?_⟩
  -- The reflection turns a negative system into a positive one.
  have hpt : R.symm (R (e p)) = e p := R.symm_apply_apply _
  have hRd : MDifferentiableAt 𝓘(ℝ, Coord) 𝓘(ℝ, Coord) R.symm (R (e p)) :=
    R.symm.differentiableAt.mdifferentiableAt
  have hR : coordOrientation.PreservesAt (-coordOrientation) R.symm (R (e p)) := by
    let A : Coord ≃ₗ[ℝ] Coord := R.symm.toLinearEquiv
    refine ⟨A, fun v => ?_, ?_⟩
    · rw [mfderiv_eq_fderiv, R.symm.fderiv]
      rfl
    · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
      refine (_root_.Orientation.map_eq_neg_iff_det_neg _ A (Fintype.card_fin _)).2 ?_
      have hA : (A : Coord →ₗ[ℝ] Coord) = (-1 : ℝ) • LinearMap.id := by
        ext v i
        simp [A, R]
      rw [hA, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]
      norm_num
  have hback : (-coordOrientation).PreservesAt o e.symm (R.symm (R (e p))) := by
    rw [hpt]
    obtain ⟨A, hA, hAo⟩ := hneg
    refine ⟨A, hA, ?_⟩
    rw [Manifold.Orientation.neg_toFun, _root_.Orientation.map_neg]
    exact ((_root_.Orientation.reindex_neg _ _).trans (congrArg Neg.neg hAo)).trans
      (_root_.Orientation.neg_neg_eq _)
  exact hback.comp hR (hpt.symm ▸ hd.mdifferentiableAt_symm (e.map_source hpe)) hRd

/-- Every open cover of a closed oriented three-manifold is refined by finitely many positive
coordinate systems with boxes and a partition of unity. -/
theorem exists_charts [CompactSpace M] [T2Space M] (o : Manifold.Orientation (𝓡 3) M)
    {S : κ → Set M} (hS : ∀ a, IsOpen (S a)) (hcov : ∀ q, ∃ a, q ∈ S a) :
    ∃ n : ℕ, Nonempty (Charts o S (Fin n)) := by
  classical
  choose k hk using hcov
  choose e hsm hpos hpe heS using fun p => exists_isPositiveSystem o hS (hk p)
  -- Large cubes.
  have hr : ∀ p, ∃ r : ℝ, 0 < r ∧ closedBall (e p p) (3 * r) ⊆ (e p).target := by
    intro p
    obtain ⟨R, hR, hRs⟩ := nhds_basis_closedBall.mem_iff.1
      ((e p).open_target.mem_nhds ((e p).map_source (hpe p)))
    exact ⟨R / 3, by positivity, by rwa [mul_div_cancel₀ R (three_ne_zero' ℝ)]⟩
  choose r hr0 hrt using hr
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun p => (e p).source ∩ e p ⁻¹' ball (e p p) (r p))
    (fun p => (e p).isOpen_inter_preimage isOpen_ball)
    fun p _ => mem_iUnion.2 ⟨p, hpe p, mem_ball_self (hr0 p)⟩
  -- How small the small cubes must be.
  have h2 : ∀ p, closedBall (e p p) (2 * r p) ⊆ (e p).target := fun p =>
    (closedBall_subset_closedBall (by linarith [hr0 p])).trans (hrt p)
  let K : M → Set M := fun p => (e p).symm '' closedBall (e p p) (2 * r p)
  have hthick : ∀ c d : T, ∃ η > 0, thickening η (closedBall (e d d) (2 * r d) ∩
      (e d).symm ⁻¹' K c) ⊆ (e d).target ∩ (e d).symm ⁻¹'
        ((e c).source ∩ e c ⁻¹' ball (e c c) (3 * r c)) := by
    intro c d
    have hK : IsClosed (K c) := ((isCompact_closedBall _ _).image_of_continuousOn
      ((e c).continuousOn_symm.mono (h2 c))).isClosed
    refine ((isCompact_closedBall _ _).of_isClosed_subset
      (((e d).continuousOn_symm.mono (h2 d)).preimage_isClosed_of_isClosed isClosed_closedBall hK)
      inter_subset_left).exists_thickening_subset_open
      ((e d).isOpen_inter_preimage_symm ((e c).isOpen_inter_preimage isOpen_ball)) ?_
    rintro y ⟨hy, w, hw, hwy⟩
    refine ⟨h2 d hy, ?_⟩
    rw [mem_preimage, ← hwy]
    refine ⟨(e c).map_target (h2 c hw), ?_⟩
    rw [mem_preimage, (e c).right_inv (h2 c hw)]
    exact closedBall_subset_ball (by linarith [hr0 c]) hw
  choose η hη0 hη using hthick
  obtain ⟨ρ, hρη, hρr, hρ0⟩ : ∃ ρ : ℝ, (∀ c d, ρ * 2 < η c d) ∧ (∀ c : T, ρ < r c) ∧ 0 < ρ := by
    have h : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), (∀ c d, ρ * 2 < η c d) ∧ ∀ c : T, ρ < r c :=
      nhdsWithin_le_nhds ((eventually_all.2 fun c => eventually_all.2 fun d =>
        (by fun_prop : Continuous fun ρ : ℝ => ρ * 2).continuousAt.eventually_lt_const
          (by simpa using hη0 c d)).and (eventually_all.2 fun c => eventually_lt_nhds (hr0 c)))
    obtain ⟨ρ, ⟨h1, h2⟩, h3⟩ := (h.and self_mem_nhdsWithin).exists
    exact ⟨ρ, h1, h2, h3⟩
  -- The small cubes.
  choose t htsub htfin htcov using fun c : T =>
    finite_cover_balls_of_compact (isCompact_closedBall (e c c) (r c)) hρ0
  have : ∀ c, Fintype (t c) := fun c => (htfin c).fintype
  let m : Fin (Fintype.card (Σ c : T, t c)) ≃ Σ c : T, t c := (Fintype.equivFin _).symm
  let ch : Fin (Fintype.card (Σ c : T, t c)) → OpenPartialHomeomorph M Coord :=
    fun γ => e (m γ).1
  let ctr : Fin (Fintype.card (Σ c : T, t c)) → Coord := fun γ => ((m γ).2 : Coord)
  have hctr : ∀ γ, dist (ctr γ) (ch γ (m γ).1) ≤ r (m γ).1 := fun γ => htsub _ (m γ).2.2
  -- The partition of unity.
  obtain ⟨f, hf⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := 𝓡 3)
    (s := (univ : Set M)) isClosed_univ
    (fun γ => (ch γ).source ∩ ch γ ⁻¹' ball (ctr γ) ρ)
    (fun γ => (ch γ).isOpen_inter_preimage isOpen_ball)
    (fun q _ => by
      obtain ⟨p, hpT, hq1, hq2⟩ := mem_iUnion₂.1 (hT (mem_univ q))
      obtain ⟨b, hb, hqb⟩ := mem_iUnion₂.1 (htcov ⟨p, hpT⟩ (ball_subset_closedBall hq2))
      have h : ∀ j : Σ c : T, t c, j = ⟨⟨p, hpT⟩, ⟨b, hb⟩⟩ →
          q ∈ (e j.1).source ∩ e j.1 ⁻¹' ball (j.2 : Coord) ρ := by
        rintro _ rfl
        exact ⟨hq1, hqb⟩
      exact mem_iUnion.2 ⟨m.symm ⟨⟨p, hpT⟩, ⟨b, hb⟩⟩, h _ (m.apply_symm_apply _)⟩)
  refine ⟨_, ⟨
    { ψ := ch
      index := fun γ => k (m γ).1
      lo := fun γ i => ctr γ i - ρ
      hi := fun γ i => ctr γ i + ρ
      lo' := fun γ i => ch γ (m γ).1 i - 3 * r (m γ).1
      hi' := fun γ i => ch γ (m γ).1 i + 3 * r (m γ).1
      ρ := fun γ => f γ
      source_subset := fun γ => heS _
      smooth := fun γ => hsm _
      positive := fun γ => hpos _
      lo'_lt := fun γ i => ?_
      lo_lt_hi := fun γ i => by linarith
      hi_lt := fun γ i => ?_
      outer_subset := fun γ => ?_
      near := fun γ δ hmeet => ?_
      ρ_smooth := fun γ => (f γ).contMDiff
      ρ_nonneg := fun γ q => f.nonneg γ q
      ρ_support := fun γ => ?_
      ρ_sum := fun q =>
        (finsum_eq_sum_of_fintype _).symm.trans (f.sum_eq_one (mem_univ q)) }⟩⟩
  · have h := abs_le.1 ((dist_le_pi_dist _ _ i).trans (hctr γ))
    linarith [h.1, hρr (m γ).1, hr0 (m γ).1]
  · have h := abs_le.1 ((dist_le_pi_dist _ _ i).trans (hctr γ))
    linarith [h.2, hρr (m γ).1, hr0 (m γ).1]
  · rw [Icc_sub_add _ (by linarith [hr0 (m γ).1])]
    exact hrt _
  · obtain ⟨x, hxγ, hx, hxδ⟩ := hmeet
    rw [openBox_sub_add _ hρ0] at hxγ hxδ
    rw [Icc_sub_add _ hρ0.le, openBox_sub_add _ (by linarith [hr0 (m γ).1])]
    have hmid : ∀ a w, dist w (ctr a) < ρ → w ∈ closedBall (ch a (m a).1) (2 * r (m a).1) :=
      fun a w hw => (dist_triangle w (ctr a) _).trans
        (by linarith [hctr a, hρr (m a).1])
    have hy : chartChange (ch γ) (ch δ) x ∈ closedBall (ch δ (m δ).1) (2 * r (m δ).1) ∩
        (ch δ).symm ⁻¹' K (m γ).1 :=
      ⟨hmid δ _ hxδ, x, hmid γ _ hxγ, ((ch δ).left_inv hx.2).symm⟩
    have hz : ∀ z ∈ closedBall (ctr δ) ρ, z ∈ (ch δ).target ∩ (ch δ).symm ⁻¹'
        ((ch γ).source ∩ ch γ ⁻¹' ball (ch γ (m γ).1) (3 * r (m γ).1)) := fun z hz =>
      hη _ _ (mem_thickening_iff.2 ⟨_, hy,
        by linarith [dist_triangle_right z (chartChange (ch γ) (ch δ) x) (ctr δ),
          mem_closedBall.1 hz, mem_ball.1 hxδ, hρη (m γ).1 (m δ).1]⟩)
    exact ⟨fun z hzz => ⟨(hz z hzz).1, (hz z hzz).2.1⟩, fun z hzz => (hz z hzz).2.2⟩
  · rw [openBox_sub_add _ hρ0]
    exact hf γ

end Gauge.CylinderDecay

end
