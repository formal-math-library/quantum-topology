/-
Where the handle of a trace of a two-handle meets the ends and the cylinder.
-/
import Canon.Bordism.Ends
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Manifold.SurgeryTrace

/-!
# The handle of the trace of a two-handle

In the trace of a surgery along a framed circle of a three-manifold, seen as a bordism, the open
handle `int D² × D²` is the complement of the cylinder, the part `D² × S¹` of its boundary lies
in the outgoing end, its points with both coordinates of norm less than one are interior points,
and the top of the cylinder over the exterior of the circle is in the outgoing end.

## Main results

* `FloerTheory.NegativeDefinite.TraceSquare.isOpenEmbedding_handle`: the open handle.
* `FloerTheory.NegativeDefinite.TraceSquare.exists_beltChart`: the outgoing end on the handle.
* `FloerTheory.NegativeDefinite.TraceSquare.isInteriorPoint_handle`: interior points.
* `FloerTheory.NegativeDefinite.TraceSquare.exists_exteriorMap`: the exterior in the outgoing end.
-/

open Set Metric Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.NegativeDefinite.TraceSquare

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The handle without the part of its boundary that is glued to the cylinder. -/
abbrev openHandle : Set (Plane × Plane) := ball 0 1 ×ˢ closedBall 0 1

/-- The handle. -/
abbrev fullHandle : Set (Plane × Plane) := closedBall 0 1 ×ˢ closedBall 0 1

theorem openHandle_subset : openHandle ⊆ fullHandle :=
  prod_mono ball_subset_closedBall subset_rfl

variable {M N : BordismB.ClosedOrientedManifold 3} {W : BordismB M N}
  {S : Manifold.FramedSphere.Embedding M.orientation 1 2}
  {c : M.carrier × unitInterval → W.carrier} {h : Plane × Plane → W.carrier}

/-- The exterior of a framed circle. -/
def sphereExterior (S : Manifold.FramedSphere.Embedding M.orientation 1 2) : Set M.carrier :=
  (S.toFun '' {p | ‖(p.2 : Plane)‖ < 1})ᶜ

/-- The framed circle on pairs of a unit vector and a vector of norm at most one. -/
theorem apply_attach (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) (u : sphere (0 : Plane) 1) (w : closedBall (0 : Plane) 1) :
    h (u, w) = c (S.toFun (u, w), 1) :=
  hS.2.2.2.2.1 (u, w)

theorem isClosed_range_outEnd : IsClosed (range W.outEnd) :=
  W.isClosedEmbedding_outCollar_zero.isClosed_range

/-- A point of the open handle is not in the cylinder. -/
theorem handle_notMem_range (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) {q : Plane × Plane} (hq : q ∈ openHandle) :
    h q ∉ range c := by
  rintro ⟨z, hz⟩
  exact (mem_ball_zero_iff.1 hq.1).ne (hS.2.2.2.2.2.1 z q (openHandle_subset hq) hz)

/-- The open handle is the complement of the cylinder. -/
theorem image_openHandle (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) : h '' openHandle = (range c)ᶜ := by
  refine Subset.antisymm (image_subset_iff.2 fun q hq => handle_notMem_range hS hq) fun w hw => ?_
  obtain ⟨q, hq, rfl⟩ := (hS.2.2.2.1.symm ▸ mem_univ w : w ∈ range c ∪ h '' fullHandle).resolve_left hw
  refine ⟨q, ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hq.1) fun h1 => hw ?_),
    hq.2⟩, rfl⟩
  exact ⟨_, (apply_attach hS ⟨q.1, mem_sphere_zero_iff_norm.2 h1⟩ ⟨q.2, hq.2⟩).symm⟩

/-- The open handle as a map. -/
def handleMap (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) : C(↥openHandle, W.carrier) :=
  ⟨fun q => h q, (hS.2.1.mono openHandle_subset).domRestrict⟩

/-- The open handle is open in the trace. -/
theorem isOpenEmbedding_handle (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) : IsOpenEmbedding (handleMap hS) := by
  have : CompactSpace ↥fullHandle := isCompact_iff_compactSpace.1
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have he : IsEmbedding fun q : ↥fullHandle => h q :=
    (hS.2.1.domRestrict.isClosedEmbedding hS.2.2.1.injective).isEmbedding
  refine ⟨he.comp (IsEmbedding.inclusion openHandle_subset), ?_⟩
  rw [show range (handleMap hS) = (range c)ᶜ by
    rw [← image_openHandle hS, show h '' openHandle = range (fun q : ↥openHandle => h q) from
      image_eq_range _ _]
    rfl]
  exact hS.1.isClosed_range.isOpen_compl

/-- **The belt chart.**  On `int D² × S¹` the handle is the outgoing end, read through a map with
bijective differentials, which is carried by the identification to the framed circle. -/
theorem exists_beltChart (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) :
    ∃ (g : Plane × sphere (0 : Plane) 1 → N.carrier) (i : N.carrier → M.carrier) (B : Set N.carrier),
      (∀ z ∈ ball (0 : Plane) 1, ∀ v : sphere (0 : Plane) 1,
        W.outEnd (g (z, v)) = h (z, v) ∧
        ContMDiffAt ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ g (z, v) ∧
        Function.Bijective (mfderiv ((𝓡 2).prod (𝓡 1)) (𝓡 3) g (z, v))) ∧
      (∀ (u v : sphere (0 : Plane) 1) (w : closedBall (0 : Plane) 1) (θ : ℝ), θ ∈ Ioo (0 : ℝ) 1 →
        (w : Plane) = θ • (v : Plane) →
          g (θ • (u : Plane), v) ∉ B ∧ i (g (θ • (u : Plane), v)) = S.toFun (u, w)) ∧
      IsOpen Bᶜ ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ i Bᶜ ∧
      (∀ y ∈ Bᶜ, N.orientation.PreservesAt M.orientation i y) ∧
      (∀ y ∈ B, ∃ v : sphere (0 : Plane) 1, y = g (0, v)) ∧
      (∀ y ∈ Bᶜ, i y ∉ S.core) ∧ (∀ x ∉ S.core, ∃ y ∈ Bᶜ, i y = x) ∧
      (∀ y ∈ Bᶜ, i y ∉ range S.toFun → W.outEnd y = c (i y, 1)) ∧
      ∀ y ∈ Bᶜ, ∀ p : sphere (0 : Plane) 1 × closedBall (0 : Plane) 1, S.toFun p = i y →
        W.outEnd y = h (‖(p.2 : Plane)‖ • (p.1 : Plane), ‖(p.2 : Plane)‖⁻¹ • (p.2 : Plane)) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, i, B, ⟨g, hgi, hgs, hgb, rfl, hgS⟩, his, -, hio, hir,
    hout, houtS⟩ := id hS
  -- the belt sphere is closed
  have hB : IsClosed (g '' ({0} ×ˢ (univ : Set (sphere (0 : Plane) 1)))) :=
    ((isCompact_singleton.prod isCompact_univ).image_of_continuousOn
      (hgs.continuousOn.mono (prod_mono (singleton_subset_iff.2 (mem_ball_self one_pos))
        subset_rfl))).isClosed
  have hmem : ∀ (u v : sphere (0 : Plane) 1) (w : closedBall (0 : Plane) 1) (θ : ℝ),
      θ ∈ Ioo (0 : ℝ) 1 → (w : Plane) = θ • (v : Plane) →
        g (θ • (u : Plane), v) ∉ g '' ({0} ×ˢ (univ : Set (sphere (0 : Plane) 1))) ∧
          i (g (θ • (u : Plane), v)) = S.toFun (u, w) := fun u v w θ hθ hw => by
    refine ⟨?_, hgS u v w θ ⟨hθ.1, hθ.2.le⟩ hw⟩
    rintro ⟨⟨a, b⟩, ⟨ha, -⟩, hab⟩
    have h1 := congrArg Prod.fst (hgi ⟨(mem_singleton_iff.1 ha).symm ▸ mem_closedBall_self zero_le_one,
      mem_univ _⟩ ⟨?_, mem_univ _⟩ hab)
    · rw [mem_singleton_iff.1 ha] at h1
      exact ne_zero_of_mem_unit_sphere u ((smul_eq_zero.1 h1.symm).resolve_left hθ.1.ne')
    · rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg hθ.1.le]
      exact hθ.2.le
  have hformula : ∀ z ∈ ball (0 : Plane) 1, z ≠ 0 → ∀ v : sphere (0 : Plane) 1,
      W.outEnd (g (z, v)) = h (z, v) := fun z hz hz0 v => by
    have hθ : ‖z‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.2 hz0, mem_ball_zero_iff.1 hz⟩
    let u : sphere (0 : Plane) 1 := ⟨‖z‖⁻¹ • z, mem_sphere_zero_iff_norm.2 (by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hθ.1.ne'])⟩
    let w : closedBall (0 : Plane) 1 := ⟨‖z‖ • (v : Plane), mem_closedBall_zero_iff.2 (by
      rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]; exact hθ.2.le)⟩
    have hu : ‖z‖ • (u : Plane) = z := by
      show ‖z‖ • ‖z‖⁻¹ • z = z
      rw [smul_inv_smul₀ hθ.1.ne']
    obtain ⟨hnot, hval⟩ := hmem u v w ‖z‖ hθ rfl
    rw [hu] at hnot hval
    have hwn : ‖(w : Plane)‖ = ‖z‖ := by
      show ‖‖z‖ • (v : Plane)‖ = ‖z‖
      rw [norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
    refine (houtS _ hnot (u, w) hval.symm).trans ?_
    rw [hwn, hu, inv_smul_smul₀ hθ.1.ne']
  refine ⟨g, i, _, fun z hz v => ⟨?_, ?_, hgb _ ⟨hz, mem_univ _⟩⟩, hmem, hB.isOpen_compl, his, hio,
    ?_, ?_, ?_, hout, houtS⟩
  · -- the formula extends to the middle of the handle
    rcases eq_or_ne z 0 with rfl | hz0
    swap
    · exact hformula z hz hz0 v
    have h1 : Tendsto (fun x : Plane => W.outEnd (g (x, v))) (𝓝[≠] 0) (𝓝 (W.outEnd (g (0, v)))) := by
      refine (W.outEnd.continuous.continuousAt.comp ?_).tendsto.mono_left nhdsWithin_le_nhds
      exact ((hgs.continuousOn.continuousAt ((isOpen_ball.prod isOpen_univ).mem_nhds
        ⟨mem_ball_self one_pos, mem_univ v⟩)).comp (f := fun x : Plane => (x, v))
          (continuous_id.prodMk continuous_const).continuousAt)
    have h2 : Tendsto (fun x : Plane => h (x, v)) (𝓝[ball 0 1] 0) (𝓝 (h (0, v))) := by
      refine ((hS.2.1 (0, v) ⟨mem_closedBall_self zero_le_one, sphere_subset_closedBall v.2⟩).tendsto).comp
        (tendsto_nhdsWithin_iff.2 ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left
          nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun x hx =>
            ⟨ball_subset_closedBall hx, sphere_subset_closedBall v.2⟩⟩)
    have hne : (𝓝[≠] (0 : Plane)).NeBot := inferInstance
    refine tendsto_nhds_unique (h1.congr' ?_) (h2.mono_left ?_)
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 one_pos)]
        with x hx hx'
      exact hformula x hx' hx v
    · rw [nhdsWithin_eq_nhds.2 (ball_mem_nhds 0 one_pos)]
      exact nhdsWithin_le_nhds
  · exact (hgs (z, v) ⟨hz, mem_univ _⟩).contMDiffAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩)
  · rintro y ⟨⟨a, b⟩, ⟨ha, -⟩, rfl⟩
    obtain rfl : a = 0 := ha
    exact ⟨b, rfl⟩
  · exact fun y hy => (hir ▸ mem_image_of_mem i hy : i y ∈ S.coreᶜ)
  · intro x hx
    have hx' : x ∈ S.coreᶜ := hx
    rw [← hir] at hx'
    exact hx'

/-- The part `D² × S¹` of the boundary of the handle lies in the outgoing end. -/
theorem handle_mem_range_outEnd (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) {z v : Plane} (hz : z ∈ closedBall (0 : Plane) 1)
    (hv : v ∈ sphere (0 : Plane) 1) : h (z, v) ∈ range W.outEnd := by
  obtain ⟨g, i, B, hg, -⟩ := exists_beltChart hS
  have hcl : z ∈ closure (ball (0 : Plane) 1) := by rwa [closure_ball 0 one_ne_zero]
  have hc : ContinuousWithinAt (fun x => h (x, v)) (ball (0 : Plane) 1) z :=
    ContinuousWithinAt.comp (f := fun x : Plane => (x, v))
      (hS.2.1 (z, v) ⟨hz, sphere_subset_closedBall hv⟩)
      (continuous_id.prodMk continuous_const).continuousWithinAt fun x hx =>
        ⟨ball_subset_closedBall hx, sphere_subset_closedBall hv⟩
  refine isClosed_range_outEnd.closure_subset (hc.mem_closure hcl fun x hx => ?_)
  exact ⟨g (x, ⟨v, hv⟩), (hg x hx ⟨v, hv⟩).1⟩

/-- The incoming end is in the cylinder. -/
theorem inEnd_eq (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) (x : M.carrier) : W.inEnd x = c (x, 0) :=
  hS.2.2.2.2.2.2.2.2.1 x

/-- The points of the handle with both coordinates of norm less than one are interior. -/
theorem isInteriorPoint_handle (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) {q : Plane × Plane}
    (hq : q ∈ ball (0 : Plane) 1 ×ˢ ball (0 : Plane) 1) : (𝓡∂ 4).IsInteriorPoint (h q) := by
  obtain ⟨g, i, B, hg, -, -, -, -, hB, hcore, -, hout, houtS⟩ := exists_beltChart hS
  have hq' : q ∈ openHandle := ⟨hq.1, ball_subset_closedBall hq.2⟩
  refine ((𝓡∂ 4).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun hb => ?_
  have hqn : ∀ z v : Plane, z ∈ closedBall (0 : Plane) 1 → ‖v‖ = 1 → h q ≠ h (z, v) :=
    fun z v hz hv heq => by
      have := congrArg Prod.snd (hS.2.2.1 (openHandle_subset hq')
        (show (z, v) ∈ fullHandle from ⟨hz, mem_closedBall_zero_iff.2 hv.le⟩) heq)
      exact (mem_ball_zero_iff.1 hq.2).ne (this ▸ hv)
  obtain ⟨x | y, hxy⟩ : h q ∈ range (Sum.elim W.inEnd W.outEnd) := by
    rw [W.range_sumElim_ends]; exact hb
  · exact handle_notMem_range hS hq' ⟨(x, 0), (inEnd_eq hS x).symm.trans hxy⟩
  · by_cases hy : y ∈ B
    · obtain ⟨v, rfl⟩ := hB y hy
      exact hqn 0 v (mem_closedBall_self zero_le_one) (norm_eq_of_mem_sphere v)
        (hxy.symm.trans (hg 0 (mem_ball_self one_pos) v).1)
    · by_cases hS' : i y ∈ range S.toFun
      · obtain ⟨⟨u, w⟩, hp⟩ := hS'
        have hw : (w : Plane) ≠ 0 := fun h0 => hcore y hy
          ⟨u, (congrArg (fun w => S.toFun (u, w)) (Subtype.ext h0.symm)).trans hp⟩
        refine hqn _ _ ?_ ?_ (hxy.symm.trans (houtS y hy _ hp))
        · rw [mem_closedBall_zero_iff, norm_smul, norm_norm, norm_eq_of_mem_sphere, mul_one]
          exact mem_closedBall_zero_iff.1 w.2
        · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hw)]
      · exact handle_notMem_range hS hq' ⟨_, (hout y hy hS').symm.trans hxy⟩

/-- **The exterior in the outgoing end**, at the top of the cylinder. -/
theorem exists_exteriorMap (hS : S.IsTraceWith N.orientation W.orientation
    (Sum.elim W.inEnd W.outEnd) c h) :
    ∃ f : C(↥(sphereExterior S), N.carrier), ∀ x, W.outEnd (f x) = c ((x : M.carrier), 1) := by
  obtain ⟨g, i, B, -, -, -, -, -, -, -, hsurj, hout, houtS⟩ := exists_beltChart hS
  have key : ∀ x : ↥(sphereExterior S), ∃ y, W.outEnd y = c ((x : M.carrier), 1) := by
    rintro ⟨x, hx⟩
    have hxc : x ∉ S.core := by
      rintro ⟨u, rfl⟩
      exact hx ⟨_, by simp, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hsurj x hxc
    by_cases hS' : i y ∈ range S.toFun
    · obtain ⟨⟨u, w⟩, hp⟩ := hS'
      have hw : ‖(w : Plane)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 w.2)
        (not_lt.1 fun hlt => hx ⟨(u, w), hlt, hp⟩)
      refine ⟨y, (houtS y hy _ hp).trans ?_⟩
      rw [hw, one_smul, inv_one, one_smul, apply_attach hS u w, hp]
    · exact ⟨y, hout y hy hS'⟩
  choose f hf using key
  have hc : Continuous fun x : ↥(sphereExterior S) => W.outEnd (f x) := by
    simp only [hf]
    exact hS.1.continuous.comp (continuous_subtype_val.prodMk continuous_const)
  exact ⟨⟨f, W.isClosedEmbedding_outCollar_zero.isEmbedding.isInducing.continuous_iff.2 hc⟩, hf⟩

end FloerTheory.NegativeDefinite.TraceSquare

end
