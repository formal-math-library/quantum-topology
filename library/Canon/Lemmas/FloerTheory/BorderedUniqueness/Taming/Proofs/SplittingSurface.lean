/-
The punctured surface of the diagram goes onto the surface where the pieces of the splitting meet.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.Proofs.SplittingBoundary

/-!
# The surface of the splitting

The pieces meet in the surface outside the top of the tube and in the wall of the tube.  Collapsing
the wall radially onto the top sends the rim of the marked disc to the crossing and is otherwise a
homeomorphism; its inverse puts the punctured surface into the interior.

## Main results

* `FloerTheory.BorderedUniqueness.SplittingSetup.isEmbedding_endMap`,
  `FloerTheory.BorderedUniqueness.SplittingSetup.image_endMap`: the punctured surface.
* `FloerTheory.BorderedUniqueness.SplittingSetup.continuousOn_endMap_polar`: its end.
* `FloerTheory.BorderedUniqueness.SplittingSetup.exists_homeomorph_inter`: the surface of the
  splitting is the surface of the diagram less a disc.
-/

open scoped Manifold ContDiff Topology Real
open Set Metric Function Topology BorderedFloer BorderedFloer.PointedMatchedCircle
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness.SplittingSetup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {φ : ℝ × ℝ → M} {g : ℕ} {C U : Set M} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} (d : SplittingSetup φ C U a b l)

open Classical in
/-- The top of the tube without the crossing is spread over the wall, the rest is fixed. -/
def endMap (x : M) : M :=
  if x ∈ d.openTube then
    d.point ((tubeRadius d.σ (‖invFunOn (fun z => d.point z 1) (ball 0 d.σ) x‖ / d.σ) /
        ‖invFunOn (fun z => d.point z 1) (ball 0 d.σ) x‖) •
      invFunOn (fun z => d.point z 1) (ball 0 d.σ) x)
      (‖invFunOn (fun z => d.point z 1) (ball 0 d.σ) x‖ / d.σ)
  else x

open Classical in
/-- The wall goes onto the part of the top of the tube outside the radius `k σ`. -/
def collapse (k : ℝ) (x : M) : M :=
  if x ∈ d.wall then
    d.point ((d.σ * (k + (1 - k) * (invFunOn (fun q : ℂ × ℝ => d.point q.1 q.2) d.wallSet x).2) /
        tubeRadius d.σ (invFunOn (fun q : ℂ × ℝ => d.point q.1 q.2) d.wallSet x).2) •
      (invFunOn (fun q : ℂ × ℝ => d.point q.1 q.2) d.wallSet x).1) 1
  else x

theorem norm_lt_one_of_mem {q : ℂ × ℝ} (hq : q ∈ d.wallSet) : ‖q.1‖ < 1 :=
  (hq.2.trans_le (tubeRadius_mem (by linarith [d.σ_lt]) hq.1).2).trans_lt (by norm_num)

theorem injOn_point_wallSet : InjOn (fun q : ℂ × ℝ => d.point q.1 q.2) d.wallSet :=
  fun _ hp _ hq e =>
    (d.eq_of_point_eq hp.1 hq.1 (d.norm_lt_one_of_mem hp) (d.norm_lt_one_of_mem hq).le e).elim
      fun h h' => Prod.ext h h' 

theorem endMap_point {z : ℂ} (hz : ‖z‖ < d.σ) :
    d.endMap (d.point z 1) = d.point ((tubeRadius d.σ (‖z‖ / d.σ) / ‖z‖) • z) (‖z‖ / d.σ) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hinj : InjOn (fun z => d.point z 1) (ball 0 d.σ) := fun p hp q hq e =>
    (d.eq_of_point_eq h1 h1 ((mem_ball_zero_iff.1 hp).trans (by linarith [d.σ_lt]))
      ((mem_ball_zero_iff.1 hq).le.trans (by linarith [d.σ_lt])) e).1
  have hT : d.point z 1 ∈ d.openTube := by
    rw [d.mem_openTube_iff h1 (by linarith [d.σ_lt]), tubeRadius_one]
    exact hz
  rw [endMap, if_pos hT, show invFunOn (fun z => d.point z 1) (ball 0 d.σ) (d.point z 1) = z from
    hinj.leftInvOn_invFunOn (mem_ball_zero_iff.2 hz)]

theorem endMap_of_notMem {x : M} (hx : x ∉ d.openTube) : d.endMap x = x := if_neg hx

theorem collapse_point (k : ℝ) {q : ℂ × ℝ} (hq : q ∈ d.wallSet) :
    d.collapse k (d.point q.1 q.2) =
      d.point ((d.σ * (k + (1 - k) * q.2) / tubeRadius d.σ q.2) • q.1) 1 := by
  rw [collapse, if_pos ⟨q, hq, rfl⟩,
    show invFunOn (fun q : ℂ × ℝ => d.point q.1 q.2) d.wallSet (d.point q.1 q.2) = q from
      d.injOn_point_wallSet.leftInvOn_invFunOn hq]

/-- On the surface outside the tube the wall is the top rim, which is fixed. -/
theorem collapse_of_outside (k : ℝ) {x : M} (hx : x ∈ (C ∩ U) \ d.openTube) :
    d.collapse k x = x := by
  by_cases h : x ∈ d.wall
  · obtain ⟨⟨z, r⟩, hq, rfl⟩ := h
    obtain rfl : r = 1 := hq.1.2.antisymm (not_lt.1 fun h => d.prod_notMem ⟨hq.1.1, h⟩ hx.1.2)
    rw [d.collapse_point k hq]
    simp only [mul_one, add_sub_cancel, tubeRadius_one, div_self d.σ_pos.ne', one_smul]
  · exact if_neg h

/-- A point of the surface in the open tube is on its top. -/
theorem exists_of_mem_openTube {x : M} (hx : x ∈ C ∩ U) (hT : x ∈ d.openTube) :
    ∃ z : ℂ, ‖z‖ < d.σ ∧ x = d.point z 1 := by
  obtain ⟨⟨z, r⟩, ⟨hr, hz⟩, rfl⟩ := hT
  obtain rfl : r = 1 := hr.2.antisymm (not_lt.1 fun h => d.prod_notMem ⟨hr.1, h⟩ hx.2)
  exact ⟨z, by simpa using hz, rfl⟩

/-- The radius on the top for a point of the wall. -/
theorem collapse_radius {k : ℝ} (hk : k ∈ Ico (0 : ℝ) 1) {q : ℂ × ℝ} (hq : q ∈ d.wallSet) :
    ‖(d.σ * (k + (1 - k) * q.2) / tubeRadius d.σ q.2) • q.1‖ = d.σ * (k + (1 - k) * q.2) ∧
      d.σ * k ≤ d.σ * (k + (1 - k) * q.2) ∧ d.σ * (k + (1 - k) * q.2) ≤ d.σ := by
  have hν := d.σ_pos.trans_le (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hq.1).1
  have h0 : 0 ≤ (1 - k) * q.2 := mul_nonneg (by linarith [hk.2]) hq.1.1
  have h1 : (1 - k) * q.2 ≤ 1 - k := mul_le_of_le_one_right (by linarith [hk.2]) hq.1.2
  refine ⟨?_, mul_le_mul_of_nonneg_left (by linarith) d.σ_pos.le,
    mul_le_of_le_one_right d.σ_pos.le (by linarith)⟩
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg (mul_nonneg d.σ_pos.le
    (by linarith [hk.1])) hν.le), hq.2, div_mul_cancel₀ _ hν.ne']

/-- The collapse maps the surface of the splitting into the surface outside the radius `k σ`. -/
theorem collapse_mem {k : ℝ} (hk : k ∈ Ico (0 : ℝ) 1) {x : M}
    (hx : x ∈ d.lowerPiece ∩ d.upperPiece) :
    d.collapse k x ∈ (C ∩ U) \ (fun z => d.point z 1) '' ball 0 (d.σ * k) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hσk : d.σ * k ≤ d.σ := mul_le_of_le_one_right d.σ_pos.le hk.2.le
  rw [d.inter_pieces] at hx
  rcases hx with hx | ⟨q, hq, rfl⟩
  · rw [d.collapse_of_outside k hx]
    refine ⟨hx.1, ?_⟩
    rintro ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff] at hz
    refine hx.2 ((d.mem_openTube_iff h1 (by linarith [d.σ_lt])).2 ?_)
    rw [tubeRadius_one]
    linarith
  · obtain ⟨hn, hlo, hhi⟩ := d.collapse_radius hk hq
    rw [d.collapse_point k hq]
    refine ⟨d.point_one_mem (by rw [hn]; linarith [d.σ_pos]), ?_⟩
    rintro ⟨z, hz, e⟩
    rw [mem_ball_zero_iff] at hz
    have := (d.eq_of_point_eq h1 h1 (by linarith [d.σ_lt]) (by rw [hn]; linarith [d.σ_lt]) e).1
    rw [this, hn] at hz
    linarith

/-- Off the crossing the end of the surface is on the wall off the boundary. -/
theorem endMap_mem_wallSet {z : ℂ} (hz : ‖z‖ < d.σ) (h0 : z ≠ 0) :
    ((tubeRadius d.σ (‖z‖ / d.σ) / ‖z‖) • z, ‖z‖ / d.σ) ∈ d.wallSet ∧ 0 < ‖z‖ / d.σ ∧
      ‖z‖ / d.σ < 1 := by
  have hn := norm_pos_iff.2 h0
  have h1 : 0 < ‖z‖ / d.σ := div_pos hn d.σ_pos
  have h2 : ‖z‖ / d.σ < 1 := (div_lt_one d.σ_pos).2 hz
  have hν := d.σ_pos.trans_le
    (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) ⟨h1.le, h2.le⟩).1
  refine ⟨⟨⟨h1.le, h2.le⟩, ?_⟩, h1, h2⟩
  simp only [norm_smul, Real.norm_of_nonneg (div_nonneg hν.le hn.le), div_mul_cancel₀ _ hn.ne']

/-- The rim of the marked disc. -/
def discRim : Set M := (fun z => d.point z 0) '' sphere 0 (1 / 2)

theorem discRim_subset : d.discRim ⊆ d.lowerPiece ∩ d.upperPiece := by
  rintro _ ⟨z, hz, rfl⟩
  rw [d.inter_pieces]
  exact .inr ⟨(z, 0), ⟨⟨le_rfl, zero_le_one⟩, by simpa using hz⟩, rfl⟩

/-- The end map is undone by the collapse. -/
theorem endMap_mem_and_collapse {x : M} (hx : x ∈ C ∩ U) (h0 : x ≠ d.point 0 1) :
    d.endMap x ∈ (d.lowerPiece ∩ d.upperPiece) \ d.discRim ∧ d.collapse 0 (d.endMap x) = x := by
  have hne : ∀ q : ℂ × ℝ, q ∈ d.wallSet → 0 < q.2 → d.point q.1 q.2 ∉ d.discRim := by
    rintro q hq hr ⟨w, hw, e⟩
    rw [mem_sphere_zero_iff_norm] at hw
    exact hr.ne (d.eq_of_point_eq ⟨le_rfl, zero_le_one⟩ hq.1 (by linarith)
      (d.norm_lt_one_of_mem hq).le e).2
  by_cases hT : x ∈ d.openTube
  · obtain ⟨z, hz, rfl⟩ := d.exists_of_mem_openTube hx hT
    have hz0 : z ≠ 0 := fun h => h0 (h ▸ rfl)
    obtain ⟨hq, hr, -⟩ := d.endMap_mem_wallSet hz hz0
    rw [d.endMap_point hz]
    have hne' := hne _ hq hr
    refine ⟨⟨?_, hne'⟩, ?_⟩
    · rw [d.inter_pieces]
      exact .inr ⟨_, hq, rfl⟩
    rw [d.collapse_point 0 hq]
    congr 1
    have hν := d.σ_pos.trans_le
      (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hq.1).1
    simp only at hν ⊢
    have hn := norm_pos_iff.2 hz0
    rw [smul_smul, zero_add, sub_zero, one_mul, mul_div_cancel₀ _ d.σ_pos.ne',
      div_mul_div_cancel₀ hν.ne', div_self hn.ne', one_smul]
  · rw [d.endMap_of_notMem hT]
    refine ⟨⟨?_, ?_⟩, d.collapse_of_outside 0 ⟨hx, hT⟩⟩
    · rw [d.inter_pieces]
      exact .inl ⟨hx, hT⟩
    rintro ⟨w, -, rfl⟩
    exact d.prod_notMem ⟨le_rfl, zero_lt_one⟩ hx.2

/-- The collapse is undone by the end map, the rim aside. -/
theorem collapse_ne_and_endMap {x : M} (hx : x ∈ d.lowerPiece ∩ d.upperPiece)
    (hr : x ∉ d.discRim) :
    d.collapse 0 x ≠ d.point 0 1 ∧ d.endMap (d.collapse 0 x) = x := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [d.inter_pieces] at hx
  rcases hx with hx | ⟨⟨z, r⟩, hq, rfl⟩
  · rw [d.collapse_of_outside 0 hx]
    refine ⟨fun h => hx.2 ?_, d.endMap_of_notMem hx.2⟩
    rw [h, d.mem_openTube_iff h1 (by simp), tubeRadius_one, norm_zero]
    exact d.σ_pos
  · obtain ⟨hn, -, hhi⟩ := d.collapse_radius ⟨le_rfl, zero_lt_one⟩ hq
    have hr0 : 0 < r := hq.1.1.lt_of_ne fun h => hr
      ⟨z, mem_sphere_zero_iff_norm.2 (hq.2.trans (by simp only at h; subst h; simp)),
        by simp only at h; subst h; rfl⟩
    have hν := d.σ_pos.trans_le (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hq.1).1
    rw [d.collapse_point 0 hq]
    simp only [zero_add, sub_zero, one_mul] at hn hν ⊢
    refine ⟨fun h => (mul_pos d.σ_pos hr0).ne' ?_, ?_⟩
    · rw [← hn, (d.eq_of_point_eq h1 h1 (by rw [hn]; nlinarith [d.σ_lt, hq.1.2])
        (by simp) h).1, norm_zero]
    · rcases hq.1.2.eq_or_lt with h | h
      · simp only at h
        subst h
        simp only [mul_one, tubeRadius_one, div_self d.σ_pos.ne', one_smul]
        refine d.endMap_of_notMem ?_
        rw [d.mem_openTube_iff h1 (d.norm_lt_one_of_mem hq).le, hq.2]
        exact lt_irrefl _
      · have hlt : d.σ * r < d.σ := mul_lt_of_lt_one_right d.σ_pos h
        rw [d.endMap_point (hn.trans_lt hlt), hn, mul_div_cancel_left₀ _ d.σ_pos.ne', smul_smul,
          div_mul_div_cancel₀ (mul_pos d.σ_pos hr0).ne', div_self hν.ne', one_smul]

theorem collapse_discRim {x : M} (hx : x ∈ d.discRim) : d.collapse 0 x = d.point 0 1 := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [d.collapse_point 0 (q := (z, 0)) ⟨⟨le_rfl, zero_le_one⟩, by simpa using hz⟩]
  simp

section Hausdorff

variable [T2Space M]

omit [T2Space M] in
theorem isClosed_sdiff_openTube : IsClosed ((C ∩ U) \ d.openTube) := by
  set O := d.column '' (ball 0 1 ×ˢ Ioo (-1 : ℝ) 1)
  have hsub : ball (0 : ℂ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ ball (0 : ℂ) 2 ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (ball_subset_ball (by norm_num)) Ioo_subset_Icc_self
  suffices (C ∩ U) \ d.openTube = (C ∩ U) \ O from this ▸
    (d.isTameDiagram.isClosed.1.inter d.isTameDiagram.isClosed.2).sdiff
      (d.isOpen_image_column (isOpen_ball.prod isOpen_Ioo) hsub)
  ext x
  refine ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, fun hT => h.2 ?_⟩⟩
  · rintro ⟨q, hq, rfl⟩
    exact h.2 ((d.column_mem_openTube_iff (hsub hq)).2
      ⟨(d.column_mem_iff (hsub hq)).1.1 h.1.1, mem_ball_zero_iff.1 hq.1⟩)
  · obtain ⟨z, hz, rfl⟩ := d.exists_of_mem_openTube h.1 hT
    refine ⟨(d.σ⁻¹ • z, 0), ⟨mem_ball_zero_iff.2 ?_, by norm_num⟩, ?_⟩
    · rwa [norm_smul, norm_inv, Real.norm_of_nonneg d.σ_pos.le, inv_mul_lt_one₀ d.σ_pos]
    · rw [d.column_of_nonneg le_rfl]
      simp only [sub_zero, tubeRadius_one, smul_inv_smul₀ d.σ_pos.ne']

omit [T2Space M] in
theorem isCompact_wallSet : IsCompact d.wallSet :=
  ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ).of_isClosed_subset ((isClosed_Icc.preimage continuous_snd).inter
    (isClosed_eq continuous_fst.norm ((continuous_tubeRadius d.σ).comp continuous_snd)))
    fun _ hq => ⟨mem_closedBall_zero_iff.2 (d.norm_lt_one_of_mem hq).le, hq.1⟩

omit [T2Space M] in
theorem continuousOn_point_wallSet :
    ContinuousOn (fun q : ℂ × ℝ => d.point q.1 q.2) d.wallSet :=
  d.continuousOn_point.mono fun _ hq => ⟨mem_univ _, hq.1⟩

omit [T2Space M] in
theorem isCompact_inter : IsCompact (d.lowerPiece ∩ d.upperPiece) := by
  have := d.compactSpace
  rw [d.inter_pieces]
  exact d.isClosed_sdiff_openTube.isCompact.union
    (d.isCompact_wallSet.image_of_continuousOn d.continuousOn_point_wallSet)

theorem continuousOn_collapse (k : ℝ) :
    ContinuousOn (d.collapse k) (d.lowerPiece ∩ d.upperPiece) := by
  rw [d.inter_pieces]
  refine (continuousOn_id.congr fun x hx => d.collapse_of_outside k hx).union_of_isClosed ?_
    d.isClosed_sdiff_openTube
    (d.isCompact_wallSet.image_of_continuousOn d.continuousOn_point_wallSet).isClosed
  set inv := invFunOn (fun q : ℂ × ℝ => d.point q.1 q.2) d.wallSet
  have hinv : ContinuousOn inv d.wall := Jordan.continuousOn_invFunOn d.isCompact_wallSet
    d.continuousOn_point_wallSet d.injOn_point_wallSet
  have hmaps : MapsTo inv d.wall d.wallSet := fun _ hx => invFunOn_mem hx
  let F : ℂ × ℝ → ℂ × ℝ :=
    fun q => ((d.σ * (k + (1 - k) * q.2) / tubeRadius d.σ q.2) • q.1, 1)
  have hF : ContinuousOn F d.wallSet := by
    refine ContinuousOn.prodMk (ContinuousOn.smul
      (f := fun q : ℂ × ℝ => d.σ * (k + (1 - k) * q.2) / tubeRadius d.σ q.2) ?_ continuousOn_fst)
      continuousOn_const
    exact ContinuousOn.div (by fun_prop) ((continuous_tubeRadius d.σ).comp_continuousOn
      continuousOn_snd) fun q hq => (d.σ_pos.trans_le
        (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hq.1).1).ne'
  refine (d.continuousOn_point.comp (hF.comp hinv hmaps)
    fun _ _ => ⟨mem_univ _, zero_le_one, le_rfl⟩).congr fun x hx => ?_
  exact if_pos hx

/-- **The punctured surface is embedded.** -/
theorem isEmbedding_endMap :
    IsEmbedding fun x : {x : ↥(C ∩ U) // (x : M) ≠ d.point 0 1} => d.endMap x := by
  have := d.compactSpace
  set N := d.lowerPiece ∩ d.upperPiece
  have : CompactSpace N := isCompact_iff_compactSpace.1 d.isCompact_inter
  let f : N → ↥(C ∩ U) := fun x => ⟨d.collapse 0 x, (d.collapse_mem ⟨le_rfl, zero_lt_one⟩ x.2).1⟩
  have hf : Continuous f :=
    ((d.continuousOn_collapse 0).comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _
  set T : Set ↥(C ∩ U) := {x | (x : M) ≠ d.point 0 1}
  have hbij : Bijective (T.restrictPreimage f) := by
    refine ⟨fun x y e => Subtype.ext (Subtype.ext ?_), fun y => ?_⟩
    · have hx : (x.1 : M) ∉ d.discRim := fun h => x.2 (d.collapse_discRim h)
      have hy : (y.1 : M) ∉ d.discRim := fun h => y.2 (d.collapse_discRim h)
      rw [← (d.collapse_ne_and_endMap x.1.2 hx).2, ← (d.collapse_ne_and_endMap y.1.2 hy).2]
      exact congrArg (fun z : T => d.endMap z.1) e
    · obtain ⟨h1, h2⟩ := d.endMap_mem_and_collapse y.1.2 y.2
      exact ⟨⟨⟨d.endMap y.1, h1.1⟩, show d.collapse 0 _ ≠ _ by rw [h2]; exact y.2⟩,
        Subtype.ext (Subtype.ext h2)⟩
  let H := (Equiv.ofBijective _ hbij).toHomeomorphOfContinuousClosed hf.restrictPreimage
    (hf.isClosedMap.restrictPreimage T)
  have : (fun x : T => d.endMap x) = fun x => ((H.symm x).1 : M) := by
    funext x
    obtain ⟨y, rfl⟩ := H.surjective x
    rw [H.symm_apply_apply]
    exact (d.collapse_ne_and_endMap y.1.2 fun h => y.2 (d.collapse_discRim h)).2
  show IsEmbedding fun x : T => d.endMap x
  rw [this]
  exact IsEmbedding.subtypeVal.comp (IsEmbedding.subtypeVal.comp H.symm.isEmbedding)

/-- **The surface of the splitting is the surface of the diagram less a disc.** -/
theorem exists_homeomorph_inter :
    ∃ H : ↥(d.lowerPiece ∩ d.upperPiece) ≃ₜ
      ↥((C ∩ U) \ (fun z => d.point z 1) '' ball 0 (d.σ / 2)),
      ∀ x : ↥(d.lowerPiece ∩ d.upperPiece), (H x : M) = d.collapse (1 / 2) x := by
  have hk : (1 / 2 : ℝ) ∈ Ico (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have : CompactSpace ↥(d.lowerPiece ∩ d.upperPiece) :=
    isCompact_iff_compactSpace.1 d.isCompact_inter
  let f : ↥(d.lowerPiece ∩ d.upperPiece) →
      ↥((C ∩ U) \ (fun z => d.point z 1) '' ball 0 (d.σ / 2)) :=
    fun x => ⟨d.collapse (1 / 2) x, by
      have := d.collapse_mem hk x.2
      rwa [mul_one_div] at this⟩
  have hinj : Injective f := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    replace e : d.collapse (1 / 2) x = d.collapse (1 / 2) y := congrArg Subtype.val e
    refine Subtype.ext ?_
    have key : ∀ u ∈ (C ∩ U) \ d.openTube, ∀ q ∈ d.wallSet,
        d.collapse (1 / 2) u = d.collapse (1 / 2) (d.point q.1 q.2) → u = d.point q.1 q.2 := by
      rintro u hu ⟨z, r⟩ hq e
      obtain ⟨hn, -, hhi⟩ := d.collapse_radius hk hq
      rw [d.collapse_of_outside _ hu, d.collapse_point _ hq] at e
      have : ¬ ‖(d.σ * (1 / 2 + (1 - 1 / 2) * r) / tubeRadius d.σ r) • z‖ < d.σ := fun h =>
        hu.2 (e ▸ (d.mem_openTube_iff h1 (by linarith [d.σ_lt])).2 (by rwa [tubeRadius_one]))
      obtain rfl : r = 1 := hq.1.2.antisymm (not_lt.1 fun h => this (hn.trans_lt
        (by simp only; nlinarith [d.σ_pos])))
      rw [e]
      simp only
      norm_num [d.σ_pos.ne']
    rw [d.inter_pieces] at hx hy
    rcases hx with hx | ⟨p, hp, rfl⟩ <;> rcases hy with hy | ⟨q, hq, rfl⟩
    · rwa [d.collapse_of_outside _ hx, d.collapse_of_outside _ hy] at e
    · exact key x hx q hq e
    · exact (key y hy p hp e.symm).symm
    · obtain ⟨hnp, hlo, hhi⟩ := d.collapse_radius hk hp
      obtain ⟨hnq, hlo', hhi'⟩ := d.collapse_radius hk hq
      rw [d.collapse_point _ hp, d.collapse_point _ hq] at e
      have he := (d.eq_of_point_eq h1 h1 (by linarith [d.σ_lt]) (by linarith [d.σ_lt]) e).1
      have hr : p.2 = q.2 := by
        have := congrArg norm he
        rw [hnp, hnq] at this
        linarith [mul_left_cancel₀ d.σ_pos.ne' this]
      rw [← hr] at he
      have hν := d.σ_pos.trans_le (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hp.1).1
      have hc : d.σ * (1 / 2 + (1 - 1 / 2) * p.2) / tubeRadius d.σ p.2 ≠ 0 :=
        (div_pos (mul_pos d.σ_pos (by linarith [hp.1.1])) hν).ne'
      show d.point p.1 p.2 = d.point q.1 q.2
      rw [smul_right_injective ℂ hc he, hr]
  have hsurj : Surjective f := by
    rintro ⟨y, hy⟩
    by_cases hT : y ∈ d.openTube
    · obtain ⟨z, hz, rfl⟩ := d.exists_of_mem_openTube hy.1 hT
      have hlo : d.σ / 2 ≤ ‖z‖ := not_lt.1 fun h => hy.2 ⟨z, mem_ball_zero_iff.2 h, rfl⟩
      set r := 2 * ‖z‖ / d.σ - 1
      have hr : r ∈ Icc (0 : ℝ) 1 := by
        constructor
        · rw [sub_nonneg, le_div_iff₀ d.σ_pos]; linarith
        · rw [sub_le_iff_le_add, div_le_iff₀ d.σ_pos]; linarith
      have hn : 0 < ‖z‖ := lt_of_lt_of_le (by linarith [d.σ_pos]) hlo
      have hν := d.σ_pos.trans_le (tubeRadius_mem (by linarith [d.σ_lt] : d.σ ≤ 1 / 2) hr).1
      have hq : ((tubeRadius d.σ r / ‖z‖) • z, r) ∈ d.wallSet := ⟨hr, by
        simp only [norm_smul, Real.norm_of_nonneg (div_nonneg hν.le hn.le),
          div_mul_cancel₀ _ hn.ne']⟩
      have hm : d.point ((tubeRadius d.σ r / ‖z‖) • z) r ∈ d.lowerPiece ∩ d.upperPiece := by
        rw [d.inter_pieces]
        exact .inr ⟨_, hq, rfl⟩
      refine ⟨⟨_, hm⟩, Subtype.ext ?_⟩
      show d.collapse (1 / 2) (d.point _ r) = d.point z 1
      rw [d.collapse_point _ hq]
      simp only
      rw [show d.σ * (1 / 2 + (1 - 1 / 2) * r) = ‖z‖ by
          simp only [r]; field_simp [d.σ_pos.ne']; ring,
        smul_smul, div_mul_div_cancel₀ hν.ne', div_self hn.ne', one_smul]
    · have hm : y ∈ d.lowerPiece ∩ d.upperPiece := by
        rw [d.inter_pieces]
        exact .inl ⟨hy.1, hT⟩
      exact ⟨⟨y, hm⟩,
        Subtype.ext (d.collapse_of_outside _ ⟨hy.1, hT⟩)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩)
    (((d.continuousOn_collapse _).comp_continuous continuous_subtype_val
      fun x => x.2).subtype_mk _),
    fun _ => rfl⟩

end Hausdorff

/-- **Its image is the surface of the splitting without the rim of the disc.** -/
theorem image_endMap :
    d.endMap '' ((C ∩ U) \ {d.point 0 1}) = (d.lowerPiece ∩ d.upperPiece) \ d.discRim := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx => (d.endMap_mem_and_collapse hx.1 hx.2).1)
    fun x hx => ⟨d.collapse 0 x, ⟨(d.collapse_mem ⟨le_rfl, zero_lt_one⟩ hx.1).1, ?_⟩,
      (d.collapse_ne_and_endMap hx.1 hx.2).2⟩
  exact (d.collapse_ne_and_endMap hx.1 hx.2).1

/-- The punctured surface misses the boundary. -/
theorem endMap_notMem_boundary {x : M} (hx : x ∈ C ∩ U) (h0 : x ≠ d.point 0 1) :
    d.endMap x ∉ range φ := by
  intro h
  obtain ⟨⟨h1, h2⟩, hr⟩ := (d.endMap_mem_and_collapse hx h0).1
  have hc := d.lowerPiece_inter_boundary.le ⟨h1, h⟩
  have hd := d.upperPiece_inter_boundary.le ⟨h2, h⟩
  rw [d.markedComplement_eq] at hc
  rw [d.markedDisc_eq] at hd
  obtain ⟨z, hz, e⟩ := hc
  obtain ⟨w, hw, e'⟩ := hd
  rw [mem_closedBall_zero_iff] at hw
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain rfl := (d.eq_of_point_eq h00 h00 (by linarith) hz.2 (e'.trans e.symm)).1
  exact hr ⟨w, mem_sphere_zero_iff_norm.2 (hw.antisymm hz.1), e'⟩

/-- **At the crossing the surface ends in the rim of the marked disc.** -/
theorem continuousOn_endMap_polar (hT : d.chart.target = ball 0 1) :
    ContinuousOn (fun v : ℝ × ℝ => if v.2 = 0 then
        torusParametrisation φ (Surface.markedCircle torusCircle v.1)
      else d.endMap (d.chart.symm
        ((v.2 : ℂ) * Complex.exp (((π / 4 - 2 * π * v.1 : ℝ) : ℂ) * Complex.I))))
      (Icc 0 1 ×ˢ Ico 0 1) := by
  have hcov : Icc (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1 =
      (Icc 0 1 ×ˢ Icc 0 d.σ) ∪ Icc 0 1 ×ˢ Ico d.σ 1 := by
    rw [← Set.prod_union, Icc_union_Ico_eq_Ico d.σ_pos.le (by linarith [d.σ_lt])]
  have hu : Continuous fun v : ℝ × ℝ =>
      Complex.exp (((π / 4 - 2 * π * v.1 : ℝ) : ℂ) * Complex.I) := by fun_prop
  have hnorm : ∀ v : ℝ × ℝ, 0 ≤ v.2 →
      ‖(v.2 : ℂ) * Complex.exp (((π / 4 - 2 * π * v.1 : ℝ) : ℂ) * Complex.I)‖ = v.2 :=
    fun v hv => norm_ofReal_mul_exp hv _
  have hout : ∀ v : ℝ × ℝ, v.2 ∈ Ico d.σ 1 →
      (d.chart.symm ((v.2 : ℂ) * Complex.exp (((π / 4 - 2 * π * v.1 : ℝ) : ℂ) * Complex.I)) : M)
        ∉ d.openTube := by
    intro v hv hmem
    set z := (v.2 : ℂ) * Complex.exp (((π / 4 - 2 * π * v.1 : ℝ) : ℂ) * Complex.I)
    have hzn : ‖z‖ = v.2 := hnorm v (d.σ_pos.le.trans hv.1)
    obtain ⟨w, hw, e⟩ := d.exists_of_mem_openTube (d.chart.symm z).2 hmem
    rw [d.point_one (by linarith [d.σ_pos]), Subtype.coe_inj] at e
    have := d.chart.symm.injOn (show z ∈ d.chart.target by
      rw [hT, mem_ball_zero_iff, hzn]; exact hv.2)
      (d.chart_target (mem_ball_zero_iff.2 (by linarith [d.σ_pos]))) e
    rw [← this, hzn] at hw
    linarith [hv.1]
  have h1 : ContinuousOn (fun v : ℝ × ℝ => d.point ((tubeRadius d.σ (v.2 / d.σ) : ℂ) *
      Complex.exp (((π / 4 - 2 * π * v.1 : ℝ) : ℂ) * Complex.I)) (v.2 / d.σ))
      (Icc 0 1 ×ˢ Icc 0 d.σ) := by
    refine d.continuousOn_point.comp (f := fun v : ℝ × ℝ =>
      ((tubeRadius d.σ (v.2 / d.σ) : ℂ) *
        Complex.exp (((π / 4 - 2 * π * v.1 : ℝ) : ℂ) * Complex.I), v.2 / d.σ)) ?_ ?_
    · exact ((Complex.continuous_ofReal.comp ((continuous_tubeRadius d.σ).comp
        (continuous_snd.div_const _))).mul hu).prodMk (continuous_snd.div_const _) |>.continuousOn
    · exact fun v hv => ⟨mem_univ _, div_nonneg hv.2.1 d.σ_pos.le,
        (div_le_one d.σ_pos).2 hv.2.2⟩
  have h2 : ContinuousOn (fun v : ℝ × ℝ => (d.chart.symm
      ((v.2 : ℂ) * Complex.exp (((π / 4 - 2 * π * v.1 : ℝ) : ℂ) * Complex.I)) : M))
      (Icc 0 1 ×ˢ Ico d.σ 1) := by
    refine continuous_subtype_val.comp_continuousOn (d.chart.continuousOn_symm.comp
      ((Complex.continuous_ofReal.comp continuous_snd).mul hu).continuousOn fun v hv => ?_)
    rw [hT, mem_ball_zero_iff, hnorm v (d.σ_pos.le.trans hv.2.1)]
    exact hv.2.2
  refine (ContinuousOn.if (p := fun v : ℝ × ℝ => v.2 ≤ d.σ) ?_ (h1.mono ?_) (h2.mono ?_)).congr
    fun v hv => ?_
  · rintro v ⟨hv, hf⟩
    have hσ : v.2 = d.σ := frontier_le_subset_eq continuous_snd continuous_const hf
    simp only [hσ, div_self d.σ_pos.ne', tubeRadius_one]
    rw [d.point_one ((norm_ofReal_mul_exp d.σ_pos.le _).trans_lt (by linarith [d.σ_pos]))]
  · rintro v ⟨hv, hc⟩
    rw [(isClosed_le continuous_snd continuous_const).closure_eq] at hc
    exact ⟨hv.1, hv.2.1, hc⟩
  · rintro v ⟨hv, hc⟩
    have : v ∈ {w : ℝ × ℝ | d.σ ≤ w.2} := closure_minimal (fun w hw => (not_le.1 hw).le)
      (isClosed_le continuous_const continuous_snd) hc
    exact ⟨hv.1, this, hv.2.2⟩
  · rcases hv.2.1.eq_or_lt with h0 | hpos
    · simp only [if_pos h0.symm, if_pos (show v.2 ≤ d.σ from h0 ▸ d.σ_pos.le)]
      rw [← h0, zero_div, tubeRadius_zero,
        Surface.markedCircle, d.torusParametrisation_polar ⟨by norm_num, by norm_num⟩]
    simp only [if_neg hpos.ne']
    have hn := hnorm v hpos.le
    split_ifs with hle
    · rcases hle.eq_or_lt with h | h
      · rw [d.endMap_of_notMem (hout v ⟨h.ge, hv.2.2⟩),
          ← d.point_one (hn.trans_lt (by linarith [d.σ_pos])), h, div_self d.σ_pos.ne',
          tubeRadius_one]
      · rw [← d.point_one (hn.trans_lt (by linarith [d.σ_pos])), d.endMap_point (hn.trans_lt h),
          hn]
        congr 1
        rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, div_mul_cancel₀ _ hpos.ne']
    · exact d.endMap_of_notMem (hout v ⟨(not_le.1 hle).le, hv.2.2⟩)

end FloerTheory.BorderedUniqueness.SplittingSetup

end
