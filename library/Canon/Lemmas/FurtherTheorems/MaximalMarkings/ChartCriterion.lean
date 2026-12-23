/-
A criterion for maps of discs with holes to be charts of pieces of a surface.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ImageMarking
import Canon.Lemmas.BordismPresentation.Markings.PiecePush
import Canon.Lemmas.BordismPresentation.Markings.PieceType.PlaneImage
import Canon.Lemmas.BordismPresentation.Markings.PieceType.Sides

/-!
# Maps which are charts of pieces

A continuous map from a disc with holes to a surface, injective on the interior, is a chart of a
piece as soon as it preserves orientation at one point and the boundary circles go to curves or to
boundary circles of the surface.

## Main result

* `FurtherTheorems.MaximalMarkings.isPieceChart_of_circles`: the criterion.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar BordismPresentation BordismPresentation.Markings

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-! ### Discs with holes -/

variable {R : ℝ} {a : Finset ℂ} {z : ℂ}

/-- Membership in a disc with holes. -/
theorem mem_holedDisc_iff : z ∈ holedDisc R a ↔ ‖z‖ ≤ R ∧ ∀ w ∈ a, 1 / 2 ≤ ‖z - w‖ := by
  simp [holedDisc, dist_eq_norm]

/-- Membership in an open disc with holes. -/
theorem mem_openHoledDisc_iff : z ∈ openHoledDisc R a ↔ ‖z‖ < R ∧ ∀ w ∈ a, 1 / 2 < ‖z - w‖ := by
  simp [openHoledDisc, dist_eq_norm]

/-- The boundary circles lie in the closed disc with holes, outside the open one, and in the
closure of the open one. -/
theorem circle_spec (hR : 0 < R) (ha : ∀ w ∈ a, ‖w‖ + 1 / 2 < R)
    (hd : (a : Set ℂ).Pairwise fun z w => 1 < dist z w) {K : Set ℂ} (hK : K ∈ circles R a)
    (hz : z ∈ K) :
    z ∈ holedDisc R a ∧ z ∉ openHoledDisc R a ∧ z ∈ closure (openHoledDisc R a) := by
  have hcl : ∀ b : Finset ℂ, IsClosed (⋃ w ∈ b, closedBall w (1 / 2 : ℝ)) := fun b =>
    isClosed_biUnion_finset fun _ _ => isClosed_closedBall
  rcases hK with rfl | ⟨w, hw, rfl⟩
  · have hz' := mem_sphere_zero_iff_norm.1 hz
    have hout : z ∉ ⋃ w ∈ a, closedBall w (1 / 2) := fun h => by
      obtain ⟨w, hw, h⟩ := mem_iUnion₂.1 h
      have := norm_le_norm_add_norm_sub' z w
      rw [mem_closedBall, dist_eq_norm] at h
      linarith [ha w hw]
    refine ⟨⟨mem_closedBall_zero_iff.2 hz'.le, fun h =>
      hout (iUnion₂_mono (fun w _ => ball_subset_closedBall) h)⟩, fun h =>
      hz'.not_lt (mem_ball_zero_iff.1 h.1), ?_⟩
    rw [openHoledDisc, sdiff_eq, inter_comm]
    refine (hcl a).isOpen_compl.inter_closure ⟨hout, ?_⟩
    rw [closure_ball _ hR.ne']
    exact sphere_subset_closedBall hz
  · have hzR : ‖z‖ < R := by
      have := norm_le_norm_add_norm_sub' z w
      rw [← dist_eq_norm, mem_sphere.1 hz] at this
      linarith [ha w hw]
    have hout : ∀ v ∈ a, v ≠ w → 1 / 2 < dist z v := fun v hv hvw => by
      have := dist_triangle_left v w z
      rw [mem_sphere.1 hz] at this
      linarith [hd hv hw hvw]
    refine ⟨⟨mem_closedBall_zero_iff.2 hzR.le, fun h => ?_⟩, fun h =>
      h.2 (mem_iUnion₂.2 ⟨w, hw, sphere_subset_closedBall hz⟩), ?_⟩
    · obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 h
      rcases eq_or_ne v w with rfl | hvw
      · exact (mem_sphere.1 hz).not_lt h
      · exact (hout v hv hvw).not_gt h
    · have h₁ : z ∈ ball 0 R ∩ (⋃ v ∈ a.erase w, closedBall v (1 / 2))ᶜ :=
        ⟨mem_ball_zero_iff.2 hzR, fun h => by
          obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 h
          exact (hout v (Finset.mem_of_mem_erase hv) (Finset.ne_of_mem_erase hv)).not_ge h⟩
      have h₂ : z ∈ closure (closedBall w (1 / 2))ᶜ := by
        rw [closure_compl, interior_closedBall _ (by norm_num)]
        exact fun h => (mem_sphere.1 hz).not_lt h
      refine closure_mono ?_ ((isOpen_ball.inter (hcl _).isOpen_compl).inter_closure ⟨h₁, h₂⟩)
      rintro v ⟨⟨h0, h1⟩, h2⟩
      refine ⟨h0, fun h => ?_⟩
      obtain ⟨u, hu, h⟩ := mem_iUnion₂.1 h
      rcases eq_or_ne u w with rfl | huw
      · exact h2 h
      · exact h1 (mem_iUnion₂.2 ⟨u, Finset.mem_erase.2 ⟨huw, hu⟩, h⟩)

/-! ### Maps to the surface -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {X : ESurface I S}
  {C D : Set (Set S)} {V : Set S} {F : ℂ → S}

/-- A map into the interior of the surface which is continuous and injective on the open disc with
holes is open on it. -/
theorem isOpen_image_openHoledDisc (X : ESurface I S)
    (hF : ContinuousOn F (holedDisc R a)) (hi : InjOn F (openHoledDisc R a))
    (hb : ∀ z ∈ openHoledDisc R a, F z ∉ I.boundary S) {U : Set ℂ} (hU : IsOpen U) :
    IsOpen (F '' (U ∩ openHoledDisc R a)) := by
  have := X.t2Space
  exact isOpen_image_of_injOn (hU.inter (isOpen_openHoledDisc R a))
    (hF.mono (inter_subset_right.trans (openHoledDisc_subset R a)))
    (hi.mono inter_subset_right) fun z hz => isPlanarAt_of_notMem_boundary X (hb z hz.2)

/-- The image of a boundary point misses the image of the open disc with holes. -/
theorem notMem_image_openHoledDisc (X : ESurface I S)
    (hF : ContinuousOn F (holedDisc R a)) (hi : InjOn F (openHoledDisc R a))
    (hb : ∀ z ∈ openHoledDisc R a, F z ∉ I.boundary S) (hz : z ∈ holedDisc R a)
    (hzo : z ∉ openHoledDisc R a) (hzc : z ∈ closure (openHoledDisc R a)) :
    F z ∉ F '' openHoledDisc R a := by
  rintro ⟨w, hw, hwz⟩
  obtain ⟨A, B, hA, hB, hwA, hzB, hAB⟩ := t2_separation (fun e : w = z => hzo (e ▸ hw))
  have hev := (hF z hz).preimage_mem_nhdsWithin
    ((isOpen_image_openHoledDisc X hF hi hb hA).mem_nhds (hwz ▸ mem_image_of_mem F ⟨hwA, hw⟩))
  obtain ⟨W, hW, hzW, hWsub⟩ := mem_nhdsWithin.1 hev
  obtain ⟨v, ⟨hvW, hvB⟩, hvo⟩ := mem_closure_iff.1 hzc (W ∩ B) (hW.inter hB) ⟨hzW, hzB⟩
  obtain ⟨u, ⟨huA, huo⟩, e⟩ := hWsub ⟨hvW, openHoledDisc_subset R a hvo⟩
  exact disjoint_left.1 hAB (hi huo hvo e ▸ huA) hvB

/-- The open disc with holes is preconnected if its image is. -/
theorem isPreconnected_openHoledDisc (X : ESurface I S)
    (hF : ContinuousOn F (holedDisc R a)) (hi : InjOn F (openHoledDisc R a))
    (hb : ∀ z ∈ openHoledDisc R a, F z ∉ I.boundary S)
    (hconn : IsPreconnected (F '' openHoledDisc R a)) : IsPreconnected (openHoledDisc R a) := by
  have h := hconn.preimage_of_isOpenMap (f := (openHoledDisc R a).domRestrict F)
    (injOn_iff_injective.1 hi) (fun U hU => ?_) (by rw [range_domRestrict])
  · rw [← range_domRestrict, preimage_range] at h
    simpa using h.image _ continuous_subtype_val.continuousOn
  · obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
    convert isOpen_image_openHoledDisc X hF hi hb hW using 1
    ext x
    simp [and_comm]

/-- Each lowest point lies on its circle. -/
theorem exists_circle_of_vertex (hR : 0 < R) (hz : z ∈ vertices R a) :
    ∃ K ∈ circles R a, z ∈ K := by
  rcases hz with rfl | ⟨w, hw, rfl⟩
  · exact ⟨_, mem_insert _ _, by simp [abs_of_pos hR]⟩
  · exact ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ hw), by simp [mem_sphere_iff_norm]⟩

/-- **A criterion for charts of pieces.**  A continuous map of a disc with holes, injective on the
interior, whose boundary circles go to curves of `C` or boundary circles of the surface, is a chart
of a piece cut off by the curves of `C` outside the image. -/
theorem isPieceChart_of_circles [FiniteDimensional ℝ E] (X : ESurface I S) (hR : 0 < R)
    (ha : ∀ w ∈ a, ‖w‖ + 1 / 2 < R) (hd : (a : Set ℂ).Pairwise fun z w => 1 < dist z w)
    (hF : ContinuousOn F (holedDisc R a)) (hi : InjOn F (openHoledDisc R a))
    (hconn : IsPreconnected (F '' openHoledDisc R a)) (hreg : F '' openHoledDisc R a ⊆ region I D)
    (hin : ∀ c ∈ C, c ∉ D → c ⊆ F '' openHoledDisc R a)
    (hz : z ∈ openHoledDisc R a) (ho : PreservesOrientationAt X.orientation F z)
    (hcirc : ∀ K ∈ circles R a, InjOn F K ∧ (F '' K ∈ C ∨ IsBoundaryCircle I (F '' K)))
    (hv : MapsTo F (vertices R a) V) {V' : Set S} (hV : V \ F '' openHoledDisc R a ⊆ V') :
    IsPieceChart X D V' R a F := by
  have := X.t2Space
  have hb : ∀ z ∈ openHoledDisc R a, F z ∉ I.boundary S := fun z hz =>
    (mem_region.1 (hreg (mem_image_of_mem F hz))).1
  have hmiss : ∀ K ∈ circles R a, ∀ w ∈ K, F w ∉ F '' openHoledDisc R a := fun K hK w hw => by
    obtain ⟨h₁, h₂, h₃⟩ := circle_spec hR ha hd hK hw
    exact notMem_image_openHoledDisc X hF hi hb h₁ h₂ h₃
  have hcirc' : ∀ K ∈ circles R a, F '' K ∈ D ∨ IsBoundaryCircle I (F '' K) := fun K hK => by
    refine (hcirc K hK).2.imp_left fun h => by_contra fun hD => ?_
    obtain ⟨w, hw⟩ : K.Nonempty := by
      rcases hK with rfl | ⟨w, -, rfl⟩
      exacts [NormedSpace.sphere_nonempty.2 hR.le, NormedSpace.sphere_nonempty.2 (by norm_num)]
    exact hmiss K hK w hw (hin _ h hD (mem_image_of_mem F hw))
  refine ⟨hF, hi, ⟨F z, hreg (mem_image_of_mem F hz), Subset.antisymm ?_ ?_⟩, fun w hw => ?_,
    fun K hK => ⟨(hcirc K hK).1, hcirc' K hK⟩, fun v hvv => ?_⟩
  · exact hconn.subset_connectedComponentIn (mem_image_of_mem F hz) hreg
  · refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset ?_
      ⟨F z, mem_connectedComponentIn (hreg (mem_image_of_mem F hz)), mem_image_of_mem F hz⟩ ?_
    · simpa using isOpen_image_openHoledDisc X hF hi hb isOpen_univ
    · rintro x ⟨hx, hxr⟩
      obtain ⟨w, hw, rfl⟩ := closure_minimal (image_mono (openHoledDisc_subset R a))
        ((isCompact_holedDisc R a).image_of_continuousOn hF).isClosed hx
      by_contra hwo
      obtain ⟨K, hK, hwK⟩ := (mem_openHoledDisc_or_mem_circle hw).resolve_left fun h =>
        hwo (mem_image_of_mem F h)
      have hr := mem_region.1 (connectedComponentIn_subset _ _ hxr)
      rcases hcirc' K hK with h | ⟨y, -, h⟩
      · exact hr.2 _ h (mem_image_of_mem F hwK)
      · exact hr.1 (connectedComponentIn_subset _ _ (h ▸ mem_image_of_mem F hwK))
  · exact preservesOrientationAt_of_isPreconnected X.finrank_eq_two (isOpen_openHoledDisc R a)
      (hF.mono (openHoledDisc_subset R a)) hi (isPreconnected_openHoledDisc X hF hi hb hconn)
      Subset.rfl hz ho hw
  · obtain ⟨K, hK, hvK⟩ := exists_circle_of_vertex hR hvv
    exact hV ⟨hv hvv, hmiss K hK v hvK⟩

end FurtherTheorems.MaximalMarkings
