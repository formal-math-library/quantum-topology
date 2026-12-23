/-
Isomorphisms of a ring with a part of a surface extend to the boundary.
-/
import Canon.Lemmas.ComplementaryLemmas.OpenGluing.Assemble
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Collar
import Canon.Lemmas.FurtherNotions.SurfaceStrata.Setting

/-!
# Rings in surfaces with holes

If the interior of a piece of a surface with holes is isomorphic to the ring `1 < |z| < 2`, the
isomorphism extends to the boundary.  In the coordinate of a hole it leaves every compact part of
the ring, and so it has boundary values there.

## Main results

* `FurtherNotions.SurfaceStrata.exists_extension`: the extension.
-/

open ComplementaryLemmas.GluingStage Filter Function Set Topology
open scoped Manifold

noncomputable section

namespace FurtherNotions.SurfaceStrata

/-! ### Rings in the plane -/

/-- Rings are connected. -/
theorem isPreconnected_setOf_norm_mem {s : Set ℝ} (hs : IsPreconnected s) (h0 : s ⊆ Ici 0) :
    IsPreconnected {w : ℂ | ‖w‖ ∈ s} := by
  convert (hs.prod isPreconnected_univ).image
    (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) (by fun_prop) using 1
  ext w
  constructor
  · exact fun hw => ⟨(‖w‖, w.arg), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
  · rintro ⟨⟨r, t⟩, ⟨hr, -⟩, rfl⟩
    change ‖_‖ ∈ s
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (h0 hr)]

/-- A compact set outside the unit disc has a distance from it. -/
theorem exists_lt_norm {K : Set ℂ} (hK : IsCompact K) (h1 : ∀ w ∈ K, 1 < ‖w‖) :
    ∃ δ > 1, ∀ w, ‖w‖ ∈ Ioo 1 δ → w ∉ K := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨2, one_lt_two, fun _ _ => notMem_empty _⟩
  · obtain ⟨w₀, hw₀, h⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
    exact ⟨‖w₀‖, h1 w₀ hw₀, fun w hw hwK => (h hwK).not_gt hw.2⟩

/-- A function from a ring to a ring that leaves every compact set at the inner circle has limits
there. -/
theorem exists_tendsto_of_ring {R : ℝ} (hR : 1 < R) {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g {w | ‖w‖ ∈ Ioo 1 R}) (hg : ∀ w, ‖w‖ ∈ Ioo 1 R → ‖g w‖ ∈ Ioo 1 2)
    (hK : ∀ K : Set ℂ, IsCompact K → (∀ w ∈ K, ‖w‖ ∈ Ioo 1 2) →
      ∃ δ > 1, ∀ w, ‖w‖ ∈ Ioo 1 δ → g w ∉ K) {x : ℂ} (hx : ‖x‖ = 1) :
    ∃ y, Tendsto g (𝓝[{w | ‖w‖ ∈ Ioo 1 R}] x) (𝓝 y) := by
  have hcomp (a b : ℝ) : IsCompact {w : ℂ | ‖w‖ ∈ Icc a b} :=
    (isCompact_closedBall (0 : ℂ) b).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
      fun w hw => mem_closedBall_zero_iff.2 hw.2
  obtain ⟨δ, hδ, h⟩ := hK _ (hcomp (3 / 2) (3 / 2)) fun w hw => ⟨by linarith [hw.1], by
    linarith [hw.2]⟩
  let r := min R δ
  have hr : 1 < r := lt_min hR hδ
  have hmem {w : ℂ} (hw : ‖w‖ ∈ Ioo 1 r) : ‖w‖ ∈ Ioo 1 R := ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
  have hdr : DifferentiableOn ℂ g {w | ‖w‖ ∈ Ioo 1 r} := hd.mono fun w hw => hmem hw
  have hne (w : ℂ) (hw : ‖w‖ ∈ Ioo 1 r) : ‖g w‖ ≠ 3 / 2 := fun h' =>
    h w ⟨hw.1, hw.2.trans_le (min_le_right _ _)⟩ ⟨h'.ge, h'.le⟩
  -- a limit of the function on the smaller ring is enough
  suffices ∃ f : ℂ → ℂ, ContinuousOn f {w | ‖w‖ ∈ Ico 1 r} ∧ EqOn f g {w | ‖w‖ ∈ Ioo 1 r} by
    obtain ⟨f, hf, hfg⟩ := this
    refine ⟨f x, ((hf x ⟨hx.ge, hx.trans_lt hr⟩).mono_of_mem_nhdsWithin ?_).tendsto.congr' ?_⟩
    all_goals
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_norm continuous_const).mem_nhds (hx.trans_lt hr))] with w hw hw'
    · exact ⟨hw.1.le, hw'⟩
    · exact hfg ⟨hw.1, hw'⟩
  have hside := (isPreconnected_setOf_norm_mem (isPreconnected_Ioo (a := 1) (b := r))
    fun t ht => (one_pos.trans ht.1).le).image _ hdr.continuousOn.norm
  by_cases hlow : ∃ w, ‖w‖ ∈ Ioo 1 r ∧ ‖g w‖ < 3 / 2
  · obtain ⟨w₀, hw₀, h₀⟩ := hlow
    have hlow (w : ℂ) (hw : ‖w‖ ∈ Ioo 1 r) : ‖g w‖ < 3 / 2 := by
      by_contra! h'
      obtain ⟨v, hv, hv'⟩ := hside.ordConnected.out (mem_image_of_mem _ hw₀)
        (mem_image_of_mem _ hw) ⟨h₀.le, h'⟩
      exact hne v hv hv'
    refine exists_continuousOn_collar hr hdr (fun w hw => hg w (hmem hw)) fun ε hε => ?_
    obtain ⟨δ', hδ', h'⟩ := hK _ (hcomp (1 + ε) (3 / 2)) fun w hw => ⟨by linarith [hw.1], by
      linarith [hw.2]⟩
    refine ⟨min r δ', lt_min hr hδ', fun w hw => not_le.1 fun hle => ?_⟩
    exact h' w ⟨hw.1, hw.2.trans_le (min_le_right _ _)⟩
      ⟨hle, (hlow w ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩).le⟩
  · push Not at hlow
    have h0 (w : ℂ) (hw : ‖w‖ ∈ Ioo 1 r) : g w ≠ 0 := fun h' => by
      have := hlow w hw
      rw [h', norm_zero] at this
      linarith
    obtain ⟨f, hf, hfg⟩ := exists_continuousOn_collar (M := 2) hr (g := fun w => 2 / g w)
      ((differentiableOn_const 2).div hdr h0) (fun w hw => by
        have := hg w (hmem hw)
        rw [norm_div, Complex.norm_ofNat]
        exact ⟨(one_lt_div (one_pos.trans this.1)).2 this.2,
          div_lt_self two_pos this.1⟩) fun ε hε => by
        obtain ⟨δ', hδ', h'⟩ := hK _ (hcomp (3 / 2) (2 / (1 + ε))) fun w hw => ⟨by
          linarith [hw.1], hw.2.trans_lt (div_lt_self two_pos (by linarith))⟩
        refine ⟨min r δ', lt_min hr hδ', fun w hw => ?_⟩
        have hwr : ‖w‖ ∈ Ioo 1 r := ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
        have h1 := one_pos.trans (hg w (hmem hwr)).1
        rw [norm_div, Complex.norm_ofNat, div_lt_comm₀ h1 (by linarith)]
        exact not_le.1 fun hle => h' w ⟨hw.1, hw.2.trans_le (min_le_right _ _)⟩
          ⟨hlow w hwr, hle⟩
    have hf0 : ∀ w ∈ {w : ℂ | ‖w‖ ∈ Ico 1 r}, f w ≠ 0 := fun w hw h' => by
      have hmaps : MapsTo f {w | ‖w‖ ∈ Ioo 1 r} {z | 1 ≤ ‖z‖} := fun v hv => by
        have := hg v (hmem hv)
        change 1 ≤ ‖f v‖
        rw [hfg hv, norm_div, Complex.norm_ofNat]
        exact ((one_lt_div (one_pos.trans this.1)).2 this.2).le
      have := ((hf w hw).mono fun v hv => ⟨hv.1.le, hv.2⟩).mem_closure
        (subset_closure_setOf_norm_mem hw) hmaps
      rw [(isClosed_le continuous_const continuous_norm).closure_eq, h'] at this
      have : (1 : ℝ) ≤ ‖(0 : ℂ)‖ := this
      rw [norm_zero] at this
      linarith
    refine ⟨fun w => 2 / f w, continuousOn_const.div hf hf0, fun w hw => ?_⟩
    change 2 / f w = g w
    rw [hfg hw, div_div_cancel₀ two_ne_zero]

/-- The inversions of a ring. -/
theorem pieceMap_div {s : Set ℝ} (hs : ∀ t ∈ s, 0 < t ∧ 2 / t ∈ s) {a : ℂ} (ha : ‖a‖ = 2) :
    PieceMap True {z : ℂ | ‖z‖ ∈ s} {z | ‖z‖ ∈ s} (fun z => a / z) fun z => a / z := by
  have ha0 : a ≠ 0 := norm_pos_iff.1 (ha ▸ two_pos)
  have hm : MapsTo (fun z => a / z) {z : ℂ | ‖z‖ ∈ s} {z | ‖z‖ ∈ s} := fun z hz => by
    change ‖a / z‖ ∈ s
    rw [norm_div, ha]
    exact (hs _ hz).2
  have hi : LeftInvOn (fun z => a / z) (fun z => a / z) {z : ℂ | ‖z‖ ∈ s} := fun z _ =>
    div_div_cancel₀ ha0
  have hd : DifferentiableOn ℂ (fun z => a / z) {z : ℂ | ‖z‖ ∈ s} :=
    (differentiableOn_const a).div differentiableOn_id fun z hz => norm_pos_iff.1 (hs _ hz).1
  exact ⟨InvOn.bijOn ⟨hi, hi⟩ hm hm, ⟨hi, hi⟩, hd.continuousOn, hd.continuousOn,
    fun _ => mdifferentiableOn_iff_differentiableOn.2 (hd.mono interior_subset)⟩

theorem two_div_mem_Ioo {t : ℝ} (ht : t ∈ Ioo 1 2) : 0 < t ∧ 2 / t ∈ Ioo 1 2 :=
  have h0 := one_pos.trans ht.1
  ⟨h0, (one_lt_div h0).2 ht.2, div_lt_self two_pos ht.1⟩

theorem interior_ring : interior ring = {z : ℂ | ‖z‖ ∈ Ioo 1 2} := by
  have h : ring = Metric.closedBall 0 2 ∩ (Metric.ball 0 1)ᶜ := by
    ext z
    simp [ring, and_comm]
  rw [h, interior_inter, interior_closedBall _ two_ne_zero, interior_compl,
    closure_ball _ one_ne_zero]
  ext z
  simp [and_comm]

theorem ring_subset_closure : ring ⊆ closure {z : ℂ | ‖z‖ ∈ Ioo 1 2} := fun z hz => by
  rcases hz.2.lt_or_eq with h | h
  · exact subset_closure_setOf_norm_mem ⟨hz.1, h⟩
  · have hz0 : z ≠ 0 := norm_pos_iff.1 (h ▸ two_pos)
    have h1 : ‖2 / z‖ = 1 := by
      rw [norm_div, h, Complex.norm_ofNat, div_self two_ne_zero]
    have := ContinuousWithinAt.mem_closure (f := fun w : ℂ => 2 / w)
      ((continuousAt_const.div continuousAt_id (norm_pos_iff.1 (h1 ▸ one_pos))).continuousWithinAt)
      (subset_closure_setOf_norm_mem (R := 2) ⟨h1.ge, h1.trans_lt one_lt_two⟩)
      (pieceMap_div (fun _ => two_div_mem_Ioo) (Complex.norm_ofNat 2)).bijOn.mapsTo
    rwa [div_div_cancel₀ two_ne_zero] at this

/-! ### Collars of the holes -/

section Pieces

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [T2Space X] {n : ℕ}
  (c : BoundaryCoordinates X n) (i : Fin n)

/-- The holes of a surface have disjoint collars. -/
theorem exists_disjoint_collars : ∃ R : Fin n → ℝ,
    (∀ j, 1 < R j ∧ Metric.closedBall 0 (R j) ⊆ (c.coord j).target) ∧
      Pairwise fun j k => Disjoint ((c.coord j).symm '' Metric.closedBall 0 (R j))
        ((c.coord k).symm '' Metric.closedBall 0 (R k)) := by
  have hd : Pairwise (Disjoint on fun j => 𝓝ˢ (disc c j)) := fun j k hjk =>
    (SeparatedNhds.of_isCompact_isCompact (isCompact_disc c j) (isCompact_disc c k)
      (c.pairwise_disjoint hjk)).disjoint_nhdsSet
  obtain ⟨s, hs, hsd⟩ := hd.exists_mem_filter_of_disjoint
  have h (j : Fin n) : ∃ R : ℝ, (1 < R ∧ Metric.closedBall 0 R ⊆ (c.coord j).target) ∧
      (c.coord j).symm '' Metric.closedBall 0 R ⊆ s j := by
    have hopen := (c.coord j).symm.isOpen_inter_preimage (isOpen_interior (s := s j))
    obtain ⟨δ, hδ, h⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open hopen
      fun w hw => ⟨c.closedBall_subset j hw,
        subset_interior_iff_mem_nhdsSet.2 (hs j) (mem_image_of_mem _ hw)⟩
    rw [cthickening_closedBall hδ.le zero_le_one] at h
    exact ⟨δ + 1, ⟨by linarith, fun w hw => (h hw).1⟩,
      image_subset_iff.2 fun w hw =>
      (interior_subset : interior (s j) ⊆ s j) (h hw).2⟩
  choose R hR hRs using h
  exact ⟨R, hR, fun j k hjk => (hsd hjk).mono (hRs j) (hRs k)⟩

/-- The interior of a piece consists of the points that lie on no closed disc of a hole. -/
theorem mem_interior_piece {x : X} : x ∈ interior (piece c i) ↔
    x ∈ connectedComponent (c.point i) ∧ ∀ j, x ∉ disc c j := by
  have := ChartedSpace.locallyConnectedSpace ℂ X
  rw [piece, interior_inter, isOpen_connectedComponent.interior_eq]
  refine and_congr_right fun _ => ⟨fun h j hj => ?_, mem_interior_surface c⟩
  obtain ⟨ζ, rfl⟩ := exists_boundaryParam_eq c j hj (interior_subset h)
  exact boundaryParam_notMem_interior c j ζ h

variable {c i}

/-- The collars of the holes of a piece lie inside. -/
theorem symm_mem_interior_piece {R : Fin n → ℝ}
    (hR : ∀ j, 1 < R j ∧ Metric.closedBall 0 (R j) ⊆ (c.coord j).target)
    (hd : Pairwise fun j k => Disjoint ((c.coord j).symm '' Metric.closedBall 0 (R j))
      ((c.coord k).symm '' Metric.closedBall 0 (R k))) {j : Fin n}
    (hj : c.point j ∈ connectedComponent (c.point i)) {w : ℂ} (hw : ‖w‖ ∈ Ioc 1 (R j)) :
    (c.coord j).symm w ∈ interior (piece c i) := by
  have hwR : w ∈ Metric.closedBall (0 : ℂ) (R j) := mem_closedBall_zero_iff.2 hw.2
  have hsub (k : Fin n) : Metric.closedBall (0 : ℂ) 1 ⊆ Metric.closedBall 0 (R k) :=
    Metric.closedBall_subset_closedBall (hR k).1.le
  refine (mem_interior_piece c i).2 ⟨?_, fun k hk => ?_⟩
  · rw [connectedComponent_eq hj]
    refine ((convex_closedBall (0 : ℂ) (R j)).isPreconnected.image _
      ((c.coord j).continuousOn_symm.mono (hR j).2)).subset_connectedComponent
        (image_mono (hsub j) (point_mem_disc c j)) (mem_image_of_mem _ hwR)
  · by_cases hjk : j = k
    · subst hjk
      obtain ⟨v, hv, hvw⟩ := hk
      rw [(c.coord j).symm.injOn ((hR j).2 (hsub j hv)) ((hR j).2 hwR) hvw] at hv
      exact (mem_closedBall_zero_iff.1 hv).not_gt hw.1
    · exact disjoint_left.1 (hd hjk) (mem_image_of_mem _ hwR) (image_mono (hsub k) hk)

/-- The boundary circles of the holes of a piece belong to its boundary. -/
theorem boundaryParam_mem_diff {j : Fin n} (hj : c.point j ∈ connectedComponent (c.point i))
    (ζ : Circle) : c.boundaryParam j ζ ∈ piece c i \ interior (piece c i) :=
  have h := boundaryParam_mem_disc c j ζ
  ⟨⟨connectedComponent_eq hj ▸ disc_subset_connectedComponent c j h,
    boundaryParam_mem_surface c j ζ⟩, fun h' => ((mem_interior_piece c i).1 h').2 j h⟩

/-- The other points of a piece lie on the boundary circles of its holes. -/
theorem exists_boundaryParam_of_notMem_interior {x : X} (hx : x ∈ piece c i)
    (hU : x ∉ interior (piece c i)) :
    ∃ j ζ, c.point j ∈ connectedComponent (c.point i) ∧ c.boundaryParam j ζ = x := by
  obtain ⟨j, hj⟩ : ∃ j, x ∈ disc c j := by
    by_contra! h
    exact hU ((mem_interior_piece c i).2 ⟨hx.1, h⟩)
  obtain ⟨ζ, hζ⟩ := exists_boundaryParam_eq c j hj hx.2
  refine ⟨j, ζ, ?_, hζ⟩
  rw [connectedComponent_eq hx.1, ← connectedComponent_eq (disc_subset_connectedComponent c j hj)]
  exact mem_connectedComponent

/-- A piece is the closure of its interior. -/
theorem piece_subset_closure : piece c i ⊆ closure (interior (piece c i)) := fun x hx => by
  by_cases hU : x ∈ interior (piece c i)
  · exact subset_closure hU
  obtain ⟨j, ζ, hjC, rfl⟩ := exists_boundaryParam_of_notMem_interior hx hU
  obtain ⟨R, hR, hd⟩ := exists_disjoint_collars c
  have h1 : ‖(ζ : ℂ)⁻¹‖ = 1 := by rw [norm_inv, Circle.norm_coe, inv_one]
  exact ((c.coord j).continuousAt_symm
    (c.closedBall_subset j (inv_mem_closedBall ζ))).continuousWithinAt.mem_closure
      (subset_closure_setOf_norm_mem (R := R j) ⟨h1.ge, h1.trans_lt (hR j).1⟩)
        fun w hw => symm_mem_interior_piece hR hd hjC (Ioo_subset_Ioc_self hw)

end Pieces

/-! ### Isomorphisms with a ring extend to the boundary -/

section Extension

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {n : ℕ}
  {c : BoundaryCoordinates X n} {i : Fin n} {F : X → ℂ} {G : ℂ → X}

/-- An isomorphism of the interior of a piece with a ring has limits at the boundary. -/
theorem exists_tendsto_boundary
    (m : PieceMap True {w : ℂ | ‖w‖ ∈ Ioo 1 2} (interior (piece c i)) G F) {x : X}
    (hx : x ∈ piece c i) : ∃ y, Tendsto F (𝓝[interior (piece c i)] x) (𝓝 y) := by
  by_cases hU : x ∈ interior (piece c i)
  · exact ⟨F x, m.continuousOn_symm x hU⟩
  obtain ⟨j, ζ, hjC, rfl⟩ := exists_boundaryParam_of_notMem_interior hx hU
  obtain ⟨R, hR, hd⟩ := exists_disjoint_collars c
  have hw₀ : ‖(ζ : ℂ)⁻¹‖ = 1 := by rw [norm_inv, Circle.norm_coe, inv_one]
  have htar : (ζ : ℂ)⁻¹ ∈ (c.coord j).target := c.closedBall_subset j (inv_mem_closedBall ζ)
  have hmem : MapsTo (c.coord j).symm {w | ‖w‖ ∈ Ioo 1 (R j)} (interior (piece c i)) :=
    fun w hw => symm_mem_interior_piece hR hd hjC (Ioo_subset_Ioc_self hw)
  have hballR {w : ℂ} (hw : ‖w‖ ∈ Ioo 1 (R j)) : w ∈ Metric.closedBall (0 : ℂ) (R j) :=
    mem_closedBall_zero_iff.2 hw.2.le
  obtain ⟨y, hy⟩ := exists_tendsto_of_ring (hR j).1 (g := F ∘ (c.coord j).symm)
    (mdifferentiableOn_iff_differentiableOn.1 ((by
      simpa only [interior_interior] using m.symm.mdifferentiableOn trivial :
        MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) F (interior (piece c i))).comp
        (((contMDiffOn_symm_of_mem_maximalAtlas (c.coord_mem j)).mdifferentiableOn (by simp)).mono
          fun w hw => (hR j).2 (hballR hw)) hmem))
    (fun w hw => m.bijOn_symm.mapsTo (hmem hw)) (fun K hK hKA => by
      have hcl : IsClosed (G '' K) := (hK.image_of_continuousOn (m.continuousOn.mono hKA)).isClosed
      obtain ⟨δ, hδ, h⟩ := exists_lt_norm ((isCompact_closedBall (0 : ℂ) (R j)).of_isClosed_subset
        (((c.coord j).continuousOn_symm.mono (hR j).2).preimage_isClosed_of_isClosed
          Metric.isClosed_closedBall hcl) inter_subset_left) fun w hw => by
            obtain ⟨z, hz, hzw⟩ := hw.2
            by_contra! h1
            exact ((mem_interior_piece c i).1 (m.bijOn.mapsTo (hKA z hz))).2 j
              (hzw ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 h1))
      refine ⟨min δ (R j), lt_min hδ (hR j).1, fun w hw hwK => ?_⟩
      have hwR : ‖w‖ ∈ Ioo 1 (R j) := ⟨hw.1, hw.2.trans_le (min_le_right _ _)⟩
      exact h w ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
        ⟨hballR hwR, _, hwK, m.invOn.2 (hmem hwR)⟩) hw₀
  have hsource : c.boundaryParam j ζ ∈ (c.coord j).source := (c.coord j).map_target htar
  have hval : c.coord j (c.boundaryParam j ζ) = (ζ : ℂ)⁻¹ := (c.coord j).right_inv htar
  have hcont := (c.coord j).continuousAt hsource
  refine ⟨y, (hy.comp (tendsto_nhdsWithin_iff.2
    ⟨hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)).congr' ?_⟩
  · filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((c.coord j).open_source.mem_nhds hsource),
      mem_nhdsWithin_of_mem_nhds (hcont.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds
        (show ‖c.coord j (c.boundaryParam j ζ)‖ < R j by rw [hval, hw₀]; exact (hR j).1)))]
      with v hv hvs hvR
    refine ⟨not_le.1 fun h1 => ((mem_interior_piece c i).1 hv).2 j ?_, hvR⟩
    exact ⟨_, mem_closedBall_zero_iff.2 h1, (c.coord j).left_inv hvs⟩
  · filter_upwards [mem_nhdsWithin_of_mem_nhds ((c.coord j).open_source.mem_nhds hsource)] with v hv
    exact congrArg F ((c.coord j).left_inv hv)

/-- The inverse has limits at the inner circle. -/
theorem exists_tendsto_inner [CompactSpace X]
    (m : PieceMap True {w : ℂ | ‖w‖ ∈ Ioo 1 2} (interior (piece c i)) G F) {z₀ : ℂ}
    (hz₀ : ‖z₀‖ = 1) : ∃ x, Tendsto G (𝓝[{w | ‖w‖ ∈ Ioo 1 2}] z₀) (𝓝 x) := by
  obtain ⟨R, hR, hd⟩ := exists_disjoint_collars c
  let N (j : Fin n) : Set X := (c.coord j).symm '' Metric.ball 0 (R j)
  have hNd (j k : Fin n) (hjk : j ≠ k) : Disjoint (N j) (N k) :=
    (hd hjk).mono (image_mono Metric.ball_subset_closedBall)
      (image_mono Metric.ball_subset_closedBall)
  have hNo (j : Fin n) : IsOpen (N j) := (c.coord j).symm.isOpen_image_of_subset_source
    Metric.isOpen_ball (Metric.ball_subset_closedBall.trans (hR j).2)
  have hcomp {K : Set X} (hK : IsCompact K) (hKU : K ⊆ interior (piece c i)) :
      ∃ δ > 1, ∀ z : ℂ, ‖z‖ ∈ Ioo 1 δ → ‖z‖ < 2 → G z ∉ K := by
    obtain ⟨δ, hδ, h⟩ := exists_lt_norm (hK.image_of_continuousOn (m.continuousOn_symm.mono hKU))
      (by
        rintro _ ⟨x, hx, rfl⟩
        exact (m.bijOn_symm.mapsTo (hKU hx)).1)
    exact ⟨δ, hδ, fun z hz hz2 hzK => h z hz ⟨_, hzK, m.invOn.1 ⟨hz.1, hz2⟩⟩⟩
  -- near the inner circle the values lie in the collars
  obtain ⟨δ, hδ, hN⟩ : ∃ δ > 1, ∀ z : ℂ, ‖z‖ ∈ Ioo 1 δ → ‖z‖ < 2 → G z ∈ ⋃ j, N j := by
    obtain ⟨δ, hδ, h⟩ := hcomp (K := piece c i \ ⋃ j, N j)
      (((isClosed_connectedComponent.inter (isClosed_surface c)).sdiff
        (isOpen_iUnion hNo)).isCompact) fun x hx => (mem_interior_piece c i).2
          ⟨hx.1.1, fun j hj => hx.2 (mem_iUnion.2 ⟨j, image_mono
            (Metric.closedBall_subset_ball (hR j).1) hj⟩)⟩
    exact ⟨δ, hδ, fun z hz hz2 => by_contra fun h' =>
      h z hz hz2 ⟨interior_subset (m.bijOn.mapsTo ⟨hz.1, hz2⟩), h'⟩⟩
  let r := min δ 2
  have hr : 1 < r := lt_min hδ one_lt_two
  have hmem {z : ℂ} (hz : ‖z‖ ∈ Ioo 1 r) : ‖z‖ ∈ Ioo 1 2 := ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩
  have hGc : ContinuousOn G {z | ‖z‖ ∈ Ioo 1 r} := m.continuousOn.mono fun z hz => hmem hz
  have h1 : ‖(((1 + r) / 2 : ℝ) : ℂ)‖ ∈ Ioo 1 r := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    constructor <;> linarith
  -- they lie in the collar of one hole
  obtain ⟨j, hj⟩ : ∃ j, ∀ z : ℂ, ‖z‖ ∈ Ioo 1 r → G z ∈ N j := by
    have hNr (z : ℂ) (hz : ‖z‖ ∈ Ioo 1 r) : G z ∈ ⋃ j, N j :=
      hN z ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩ (hmem hz).2
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hNr _ h1)
    have hpre : IsPreconnected (G '' {z | ‖z‖ ∈ Ioo 1 r}) :=
      (isPreconnected_setOf_norm_mem isPreconnected_Ioo
        fun t ht => (one_pos.trans ht.1).le).image G hGc
    have hsub := hpre.subset_left_of_subset_union (hNo j)
      (isOpen_biUnion fun k (_ : k ≠ j) => hNo k)
      (disjoint_iUnion₂_right.2 fun k hk => hNd j k (Ne.symm hk)) (by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨k, hk⟩ := mem_iUnion.1 (hNr z hz)
        by_cases hkj : k = j
        · exact .inl (hkj ▸ hk)
        · exact .inr (mem_biUnion (x := k) hkj hk)) ⟨_, mem_image_of_mem G h1, hj⟩
    exact ⟨j, fun z hz => hsub (mem_image_of_mem G hz)⟩
  have hjC : c.point j ∈ connectedComponent (c.point i) := by
    have h2 := ((mem_interior_piece c i).1 (m.bijOn.mapsTo (hmem h1))).1
    have h3 : G (((1 + r) / 2 : ℝ) : ℂ) ∈ connectedComponent (c.point j) := by
      refine ((convex_closedBall (0 : ℂ) (R j)).isPreconnected.image _
        ((c.coord j).continuousOn_symm.mono (hR j).2)).subset_connectedComponent
          (image_mono (Metric.closedBall_subset_closedBall (hR j).1.le) (point_mem_disc c j))
            (image_mono Metric.ball_subset_closedBall (hj _ h1))
    rw [connectedComponent_eq h2, ← connectedComponent_eq h3]
    exact mem_connectedComponent
  have hχ {z : ℂ} (hz : ‖z‖ ∈ Ioo 1 r) : G z ∈ (c.coord j).source ∧
      ‖c.coord j (G z)‖ ∈ Ioo 1 (R j) ∧ (c.coord j).symm (c.coord j (G z)) = G z := by
    obtain ⟨w, hw, hwz⟩ := hj z hz
    have hwt : w ∈ (c.coord j).target := (hR j).2 (Metric.ball_subset_closedBall hw)
    rw [← hwz, (c.coord j).right_inv hwt]
    refine ⟨(c.coord j).map_target hwt, ⟨not_le.1 fun h1 => ?_, mem_ball_zero_iff.1 hw⟩, rfl⟩
    exact ((mem_interior_piece c i).1 (m.bijOn.mapsTo (hmem hz))).2 j
      (hwz ▸ mem_image_of_mem _ (mem_closedBall_zero_iff.2 h1))
  obtain ⟨f, hf, hfg⟩ := exists_continuousOn_collar hr (g := fun z => c.coord j (G z)) (by
      refine mdifferentiableOn_iff_differentiableOn.1
        (((contMDiffOn_of_mem_maximalAtlas (c.coord_mem j)).mdifferentiableOn (by simp)).comp
          ((m.mdifferentiableOn trivial).mono fun z hz => ?_) fun z hz => (hχ hz).1)
      exact interior_maximal (fun z hz => hmem hz) (isOpen_Ioo.preimage continuous_norm) hz)
    (fun z hz => (hχ hz).2.1) fun ε hε => by
      have hann : IsCompact {w : ℂ | ‖w‖ ∈ Icc (1 + ε) (R j)} :=
        (isCompact_closedBall (0 : ℂ) (R j)).of_isClosed_subset
          (isClosed_Icc.preimage continuous_norm) fun w hw => mem_closedBall_zero_iff.2 hw.2
      obtain ⟨δ', hδ', h⟩ := hcomp (hann.image_of_continuousOn ((c.coord j).continuousOn_symm.mono
        fun w hw => (hR j).2 (mem_closedBall_zero_iff.2 hw.2))) (by
          rintro _ ⟨w, hw, rfl⟩
          exact symm_mem_interior_piece hR hd hjC ⟨by linarith [hw.1], hw.2⟩)
      refine ⟨min δ' r, lt_min hδ' hr, fun z hz => not_le.1 fun hle => ?_⟩
      have hzr : ‖z‖ ∈ Ioo 1 r := ⟨hz.1, hz.2.trans_le (min_le_right _ _)⟩
      exact h z ⟨hz.1, hz.2.trans_le (min_le_left _ _)⟩ (hmem hzr).2
        ⟨_, ⟨hle, (hχ hzr).2.1.2.le⟩, (hχ hzr).2.2⟩
  have hfz := hf z₀ ⟨hz₀.ge, hz₀.trans_lt hr⟩
  have hnear : {z : ℂ | ‖z‖ ∈ Ioo 1 r} ∈ 𝓝[{z | ‖z‖ ∈ Ioo 1 2}] z₀ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_norm continuous_const).mem_nhds (hz₀.trans_lt hr))] with z hz hz'
    exact ⟨hz.1, hz'⟩
  have hlim : Tendsto f (𝓝[{z | ‖z‖ ∈ Ioo 1 2}] z₀) (𝓝 (f z₀)) :=
    hfz.mono_of_mem_nhdsWithin (mem_of_superset hnear fun z hz => ⟨hz.1.le, hz.2⟩)
  have hball : f z₀ ∈ closure (Metric.closedBall (0 : ℂ) (R j)) :=
    (hfz.mono fun z hz => ⟨hz.1.le, hz.2⟩).mem_closure
      (subset_closure_setOf_norm_mem ⟨hz₀.ge, hz₀.trans_lt hr⟩) fun z hz => by
        rw [hfg hz]
        exact mem_closedBall_zero_iff.2 (hχ hz).2.1.2.le
  rw [Metric.isClosed_closedBall.closure_eq] at hball
  have htar := (hR j).2 hball
  refine ⟨_, (((c.coord j).continuousAt_symm htar).tendsto.comp hlim).congr' ?_⟩
  filter_upwards [hnear] with z hz
  exact (congrArg _ (hfg hz)).trans (hχ hz).2.2

/-- The inverse has limits everywhere on the closed ring. -/
theorem exists_tendsto_ring [CompactSpace X]
    (m : PieceMap True {w : ℂ | ‖w‖ ∈ Ioo 1 2} (interior (piece c i)) G F) {z₀ : ℂ}
    (hz₀ : z₀ ∈ ring) : ∃ x, Tendsto G (𝓝[{w | ‖w‖ ∈ Ioo 1 2}] z₀) (𝓝 x) := by
  rcases hz₀.1.eq_or_lt with h1 | h1
  · exact exists_tendsto_inner m h1.symm
  rcases hz₀.2.lt_or_eq with h2 | h2
  · exact ⟨G z₀, m.continuousOn z₀ ⟨h1, h2⟩⟩
  have hinv := pieceMap_div (fun _ => two_div_mem_Ioo) (Complex.norm_ofNat 2)
  obtain ⟨x, hx⟩ := exists_tendsto_inner (m.comp hinv) (z₀ := 2 / z₀) (by
    rw [norm_div, h2, Complex.norm_ofNat, div_self two_ne_zero])
  have h0 : z₀ ≠ 0 := norm_pos_iff.1 (h2 ▸ two_pos)
  refine ⟨x, (hx.comp (tendsto_nhdsWithin_iff.2 ⟨(continuousAt_const.div continuousAt_id
    h0).tendsto.mono_left nhdsWithin_le_nhds, ?_⟩)).congr fun z => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with z hz using hinv.bijOn.mapsTo hz
  · exact congrArg G (div_div_cancel₀ two_ne_zero)

/-- A map that has limits everywhere extends. -/
theorem extendFrom_spec {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] [T3Space Z]
    {A B : Set Y} {V : Set Z} {g : Y → Z} (hg : ContinuousOn g A) (hV : IsClosed V)
    (hm : MapsTo g A V) (hAB : A ⊆ B) (hB : B ⊆ closure A)
    (h : ∀ y ∈ B, ∃ z, Tendsto g (𝓝[A] y) (𝓝 z)) :
    ContinuousOn (extendFrom A g) B ∧ EqOn (extendFrom A g) g A ∧ MapsTo (extendFrom A g) B V := by
  have hc := continuousOn_extendFrom hB h
  have he : EqOn (extendFrom A g) g A := extendFrom_extends hg
  refine ⟨hc, he, fun y hy => ?_⟩
  rw [← hV.closure_eq]
  exact ((hc y hy).mono hAB).mem_closure (hB hy) (hm.congr he.symm)

/-- **An isomorphism with a ring extends to the boundary.** -/
theorem exists_extension [CompactSpace X]
    (m : PieceMap True {w : ℂ | ‖w‖ ∈ Ioo 1 2} (interior (piece c i)) G F) :
    ∃ Φ Ψ, PieceMap True ring (piece c i) Φ Ψ := by
  have hA : {w : ℂ | ‖w‖ ∈ Ioo 1 2} ⊆ ring := fun w hw => Ioo_subset_Icc_self hw
  have hV : IsClosed (piece c i) := isClosed_connectedComponent.inter (isClosed_surface c)
  have hR : IsClosed ring := isClosed_Icc.preimage continuous_norm
  obtain ⟨hc, he, hm⟩ := extendFrom_spec m.continuousOn hV
    (m.bijOn.mapsTo.mono_right interior_subset) hA ring_subset_closure
    fun z hz => exists_tendsto_ring m hz
  obtain ⟨hc', he', hm'⟩ := extendFrom_spec m.continuousOn_symm hR
    (m.bijOn_symm.mapsTo.mono_right hA) interior_subset piece_subset_closure
    fun x hx => exists_tendsto_boundary m hx
  have hi : InvOn (extendFrom (interior (piece c i)) F) (extendFrom {w : ℂ | ‖w‖ ∈ Ioo 1 2} G) ring
      (piece c i) := by
    constructor
    · refine EqOn.of_subset_closure (fun z hz => ?_) (hc'.comp hc hm) continuousOn_id hA
        ring_subset_closure
      exact (congrArg _ (he hz)).trans ((he' (m.bijOn.mapsTo hz)).trans (m.invOn.1 hz))
    · refine EqOn.of_subset_closure (fun x hx => ?_) (hc.comp hc' hm') continuousOn_id
        interior_subset piece_subset_closure
      exact (congrArg _ (he' hx)).trans ((he (m.bijOn_symm.mapsTo hx)).trans (m.invOn.2 hx))
  refine ⟨_, _, hi.bijOn hm hm', hi, hc, hc', fun _ => ?_⟩
  rw [interior_ring]
  refine (m.mdifferentiableOn trivial).mono ?_ |>.congr he
  exact interior_maximal subset_rfl (isOpen_Ioo.preimage continuous_norm)

end Extension

end FurtherNotions.SurfaceStrata
