/-
Embedded polygons from a disc whose boundary follows two families of curves.
-/
import Canon.Lemmas.FloerAnalysis.NICE.PolygonModel

/-!
# Embedded polygons from their sides

Let two families of curves cross on a Riemann surface, and let a closed disc be embedded with its
boundary on the curves such that inside the disc the curve of every side stays on that side.  Then
the disc is a polygon with convex corners, and its corners are the points where the boundary turns
from one family to the other.

## Main statements

* `Published2.Links.PolygonModels.isPolygonDisc_of_sides`: the disc is an embedded polygon.
* `Published2.Links.PolygonModels.isCornerAt_of_arcs`: a turn of the boundary is a corner.
* `Published2.Links.PolygonModels.isPolygonDomain_of_isPolygonDisc`: the official polygons.
-/

open Filter FloerAnalysis FloerAnalysis.Cells FloerAnalysis.NICE HeegaardFloer Metric Set Topology

noncomputable section

namespace Published2.Links.PolygonModels

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- If a closed set meets a disc near a part `T` only in `T`, then near every point of the image of
`T` it meets the image of the disc only in the image of `T`. -/
theorem eventually_mem_side (C : DiscChart S) {A : Set S} (hA : IsClosed A) {T : Set ℂ}
    (hloc : ∀ ζ ∈ T, ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ, C.param ξ ∈ A → ξ ∈ T) {ζ : ℂ} (hζ : ζ ∈ T)
    (hζ' : ζ ∈ closedBall (0 : ℂ) 1) :
    ∀ᶠ x in 𝓝 (C.param ζ), x ∈ A → x ∈ C.param '' closedBall 0 1 → x ∈ C.param '' T := by
  have hK : IsClosed (C.param '' ((closedBall (0 : ℂ) 1 ∩ C.param ⁻¹' A) \ T)) :=
    ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
      (isClosed_sep_diff C.continuous_param.continuousOn hA hloc) fun _ h => h.1.1).image
      C.continuous_param |>.isClosed
  filter_upwards [hK.isOpen_compl.mem_nhds fun ⟨ξ, hξ, h⟩ => hξ.2 (C.injOn hξ.1.1 hζ' h ▸ hζ)]
    with x hx hxA ⟨ξ, hξ, h⟩
  by_contra hT
  exact hx ⟨ξ, ⟨⟨hξ, (h.symm ▸ hxA : C.param ξ ∈ A)⟩, fun hξT => hT ⟨ξ, hξT, h⟩⟩, h⟩

variable {d : ℕ} {P : CurvePair S d} {f : S → ℤ}

/-- For a function that is one on an embedded open disc and zero off the closed disc, the closed
disc is the closure of the regions of value one. -/
theorem polygonSet_eq (C : DiscChart S) (hf₁ : ∀ q ∈ P.off, q ∈ C.param '' ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ P.off, q ∉ C.param '' closedBall 0 1 → f q = 0) :
    P.polygonSet f = C.param '' closedBall 0 1 := by
  refine Subset.antisymm (closure_minimal (fun q hq => ?_) C.isClosed_image) ?_
  · by_contra h
    exact zero_ne_one ((hf₀ q hq.1 h).symm.trans hq.2)
  · have h : C.param '' ball 0 1 ⊆ P.polygonSet f := fun q hq =>
      closure_mono (fun r hr => (⟨hr.2, hf₁ r hr.2 hr.1⟩ : r ∈ P.off ∧ f r = 1))
        (P.dense_off.open_subset_closure_inter C.isOpen_image hq)
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact (image_closure_subset_closure_image C.continuous_param).trans
      (closure_minimal h isClosed_closure)

/-- **An embedded polygon from its sides.**  An embedded disc is a polygon with convex corners if
its boundary is covered by sides, each on one curve of the families and such that the curve stays on
the side inside the disc. -/
theorem isPolygonDisc_of_sides (C : DiscChart S) (hf : P.IsRegionConstant f)
    (hf₁ : ∀ q ∈ P.off, q ∈ C.param '' ball 0 1 → f q = 1)
    (hf₀ : ∀ q ∈ P.off, q ∉ C.param '' closedBall 0 1 → f q = 0)
    (hs : ∀ ζ ∈ sphere (0 : ℂ) 1, ∃ c i, ∃ T ⊆ sphere (0 : ℂ) 1, ζ ∈ T ∧
      (∀ ξ ∈ T, C.param ξ ∈ P.circles c i) ∧
      ∀ ξ ∈ T, ∀ᶠ η in 𝓝[closedBall 0 1] ξ, C.param η ∈ P.circles c i → η ∈ T) :
    P.IsPolygonDisc f C.param := by
  have hoff : ∀ ζ ∈ sphere (0 : ℂ) 1, C.param ζ ∉ P.off := fun ζ hζ h => by
    obtain ⟨c, i, T, -, hζT, hT, -⟩ := hs ζ hζ
    exact P.mem_off_iff.1 h c (mem_iUnion.2 ⟨i, hT ζ hζT⟩)
  have hK := polygonSet_eq C hf₁ hf₀
  have hint : interior (P.polygonSet f) = C.param '' ball 0 1 := hK ▸ interior_image C
  have hfr : C.param '' sphere 0 1 = frontier (P.polygonSet f) := by
    rw [hK, C.isClosed_image.frontier_eq, interior_image,
      ← C.injOn.image_sdiff_subset ball_subset_closedBall, closedBall_sdiff_ball]
  refine ⟨hf, fun q hq => ?_, ?_, C.continuous_param.continuousOn, C.injOn, hK.symm, hfr⟩
  · by_cases h : q ∈ C.param '' closedBall 0 1
    · obtain ⟨ζ, hζ, rfl⟩ := h
      rcases (mem_closedBall.1 hζ).lt_or_eq with h | h
      · exact Or.inr (hf₁ _ hq ⟨ζ, h, rfl⟩)
      · exact absurd hq (hoff ζ h)
    · exact Or.inl (hf₀ q hq h)
  · rintro p ⟨j, hj, hall⟩
    set F := P.frame p
    have hcl : ∀ k : ZMod 4, (p : S) ∈ closure (P.quarter (p, k)) := fun k => by
      have h := P.axis_mem_closure_quarter p k k (Or.inl rfl) le_rfl one_pos
      rwa [Complex.ofReal_zero, zero_mul, F.symm_zero] at h
    have hp : (p : S) ∈ frontier (P.polygonSet f) := by
      refine ⟨subset_closure (closure_mono (fun r hr => ?_) (hcl (j + 1))),
        P.notMem_interior_of_mem_closure hf (closure_mono (fun r hr => ?_) (hcl j))⟩
      · exact ⟨P.quarter_subset_off _ hr, (P.eq_dartValue_of_mem_quarter hf hr).trans
          (hall _ ((show ∀ a : ZMod 4, a + 1 ≠ a by decide) j))⟩
      · exact ⟨P.quarter_subset_off _ hr, (P.eq_dartValue_of_mem_quarter hf hr).trans_ne hj⟩
    obtain ⟨ζ, hζ, hζp⟩ := hfr.symm ▸ hp
    obtain ⟨c, i, T, hT, hζT, hTi, hloc⟩ := hs ζ hζ
    obtain ⟨k, hk, rfl⟩ := (show ∀ (a : ZMod 4) (c : Bool),
      ∃ k, (k ≠ a ∧ k - 1 ≠ a) ∧ endFamily k = c by decide) j c
    have hi : F.index (endFamily k) = i := by
      by_contra hne
      refine disjoint_left.1 ((P.isCurveFamily (endFamily k)).disjoint hne)
        ⟨_, F.path_angle (endFamily k)⟩ ?_
      rw [← hζp]
      exact hTi ζ hζT
    have hev := eventually_mem_side C
      (isCompact_range ((P.isCurveFamily (endFamily k)).continuous i)).isClosed hloc hζT
      (sphere_subset_closedBall hζ)
    rw [hζp] at hev
    obtain ⟨s, h, hs⟩ := ((((P.tendsto_axis p k).mono_right nhdsWithin_le_nhds).eventually hev).and
      (Ioo_mem_nhdsGT (one_pos : (0 : ℝ) < 1))).exists
    have hin := (P.axis_spec hf p k hs.1 hs.2).1 (hall k hk.1) (hall _ hk.2)
    obtain ⟨ξ, hξ, h⟩ := h (by
      rw [F.symm_dir k s (abs_lt.2 ⟨by linarith [hs.1], hs.2⟩), hi]
      exact mem_range_self _) (hK ▸ interior_subset hin)
    exact (hfr ▸ mem_image_of_mem C.param (hT hξ) : C.param ξ ∈ frontier (P.polygonSet f)).2
      (h ▸ hin)

variable {e : ℂ → S}

/-- **A turn is a corner.**  Where the boundary of an embedded polygon turns from one family to the
other it has a corner. -/
theorem isCornerAt_of_arcs (h : P.IsPolygonDisc f e) {A B D : ℝ} (hAB : A < B) (hBD : B < D)
    {c : Bool} (hl : ∀ ζ ∈ arc A B, e ζ ∈ P.union c) (hr : ∀ ζ ∈ arc B D, e ζ ∈ P.union (!c)) :
    P.IsCornerAt f e B := by
  by_contra hB
  obtain ⟨c', hc'⟩ := h.exists_family hB
  have hu : ∀ᶠ s in 𝓝[≠] B, e (circlePoint s) ∈ P.union c' ∧ e (circlePoint s) ∉ P.crossings := by
    filter_upwards [nhdsWithin_le_nhds ((h.continuous_circle.tendsto B).eventually hc'),
      h.eventually_notMem_crossings B] with s hs hs'
    exact ⟨hs.1 (h.mem_frontier (mem_sphere_zero_iff_norm.2 (norm_circlePoint s))), hs'⟩
  have key : ∀ s, e (circlePoint s) ∈ P.union c → e (circlePoint s) ∈ P.union (!c) →
      e (circlePoint s) ∈ P.crossings := fun s h1 h2 => by
    cases c
    exacts [⟨h1, h2⟩, ⟨h2, h1⟩]
  by_cases hc : c' = c
  · subst hc
    obtain ⟨s, ⟨hs, hs'⟩, hsB⟩ := ((hu.filter_mono
      (nhdsWithin_mono B fun s (hs : s ∈ Ioi B) => ne_of_gt hs)).and (Ioo_mem_nhdsGT hBD)).exists
    exact hs' (key s hs (hr _ ⟨s, Ioo_subset_Icc_self hsB, rfl⟩))
  · obtain rfl : c' = !c := Bool.eq_not.2 hc
    obtain ⟨s, ⟨hs, hs'⟩, hsB⟩ := ((hu.filter_mono
      (nhdsWithin_mono B fun s (hs : s ∈ Iio B) => ne_of_lt hs)).and (Ioo_mem_nhdsLT hAB)).exists
    exact hs' (key s (hl _ ⟨s, Ioo_subset_Icc_self hsB, rfl⟩) hs)

/-- **No corner inside a side.** -/
theorem not_isCornerAt_of_arc (h : P.IsPolygonDisc f e) {A B t : ℝ} (ht : t ∈ Ioo A B) {c : Bool}
    (hs : ∀ ζ ∈ arc A B, e ζ ∈ P.union c) : ¬ P.IsCornerAt f e t := fun hc => by
  have := h.family_ne ht.1 ht.2 hc (c := c) (c' := c)
    (fun ζ ⟨s, hs', hζ⟩ => hs ζ ⟨s, ⟨hs'.1, hs'.2.trans ht.2.le⟩, hζ⟩)
    fun ζ ⟨s, hs', hζ⟩ => hs ζ ⟨s, ⟨ht.1.le.trans hs'.1, hs'.2⟩, hζ⟩
  cases c <;> simp at this

/-- The number of the corners of an embedded polygon is the number of their angles in one turn. -/
theorem ncard_isCorner (h : P.IsPolygonDisc f e) {a : ℝ} {t : Finset ℝ}
    (ht : ∀ s, s ∈ t ↔ s ∈ Ico a (a + 2 * Real.pi) ∧ P.IsCornerAt f e s) :
    {p : P.Crossing | P.IsCorner f p}.ncard = t.card := by
  have hinj : InjOn (fun s => e (circlePoint s)) (t : Set ℝ) := fun s hs s' hs' heq => by
    have hn : ∀ u, circlePoint u ∈ closedBall (0 : ℂ) 1 := fun u =>
      mem_closedBall_zero_iff.2 (norm_circlePoint u).le
    have h1 := ((ht s).1 hs).1
    have h2 := ((ht s').1 hs').1
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact circlePoint_ne hlt (by linarith [h1.1, h2.2]) (h.injOn (hn _) (hn _) heq)
    · exact circlePoint_ne hlt (by linarith [h2.1, h1.2]) (h.injOn (hn _) (hn _) heq).symm
  rw [← ncard_image_of_injective _ Subtype.val_injective, ← ncard_coe_finset t,
    ← hinj.ncard_image]
  congr 1
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨s, hs, hsp⟩ := h.exists_angle_of_isCorner a hp
    exact ⟨s, (ht s).2 ⟨hs, p, hp, hsp⟩, hsp⟩
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨-, p, hp, hsp⟩ := (ht s).1 hs
    exact ⟨p, hp, hsp.symm⟩

/-- The point measure at a crossing of a function with values zero and one counts the quarters of
value one. -/
theorem pointMeasureAt_eq_card (h : P.IsPolygonDisc f e) (p : P.Crossing) :
    pointMeasureAt (P.circles false) (P.circles true) f p =
      ({j | P.dartValue f (p, j) = 1} : Finset (ZMod 4)).card / 4 := by
  rw [P.pointMeasureAt_eq h.const, Finset.card_filter]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h.zero_or_one _ (P.cornerPoint_mem_off (p, j)) with h | h <;> simp [CurvePair.dartValue, h]

/-- **The official polygons.**  An embedded polygon with `2n` corners that is the domain of a class
of Whitney disks from `x` to `y` and has no point of `x` or `y` inside is an official polygon domain
from `x` to `y`. -/
theorem isPolygonDomain_of_isPolygonDisc (h : P.IsPolygonDisc f e) {n : ℕ}
    (hn : {p : P.Crossing | P.IsCorner f p}.ncard = 2 * n) {x y : SymmetricProductSpace S d}
    (hdom : ∃ φ : WhitneyClass (torus (P.circles false)) (torus (P.circles true)) x y,
      IsDomain (P.circles false) (P.circles true) φ f)
    (hempty : ∀ q, q ∈ SymmetricProductSpace.points x ∨ q ∈ SymmetricProductSpace.points y →
      q ∉ interior (P.polygonSet f)) :
    IsPolygonDomain (P.circles false) (P.circles true) n x y f := by
  have hcard : ∀ p : P.Crossing, P.IsCorner f p ↔
      ({j | P.dartValue f (p, j) = 1} : Finset (ZMod 4)).card = 1 := fun p => by
    simp only [CurvePair.IsCorner, Finset.card_eq_one, Finset.eq_singleton_iff_unique_mem,
      Finset.mem_filter, Finset.mem_univ, true_and]
    exact exists_congr fun j => and_congr_right fun _ => forall_congr' fun k => not_imp_not
  refine ⟨hdom, h.zero_or_one, ?_, ?_, fun q hq hq3 => ?_, hempty⟩
  · have hb : BijOn e (closedBall 0 1) (P.polygonSet f) :=
      ⟨fun z hz => h.image_closedBall ▸ mem_image_of_mem e hz, h.injOn, h.image_closedBall.ge⟩
    have hc : Continuous hb.equiv :=
      (continuousOn_iff_continuous_domRestrict.1 h.continuousOn).subtype_mk _
    exact ⟨hc.homeoOfEquivCompactToT2.symm⟩
  · have hset : {q | IsCrossing (P.circles false) (P.circles true) q ∧
        pointMeasureAt (P.circles false) (P.circles true) f q = 1 / 4} =
        Subtype.val '' {p : P.Crossing | P.IsCorner f p} := by
      ext q
      constructor
      · rintro ⟨hq, hm⟩
        refine ⟨⟨q, P.isCrossing_iff.1 hq⟩, (hcard _).2 ?_, rfl⟩
        have := (pointMeasureAt_eq_card h ⟨q, P.isCrossing_iff.1 hq⟩).symm.trans hm
        field_simp at this
        exact_mod_cast this
      · rintro ⟨p, hp, rfl⟩
        exact ⟨P.isCrossing_iff.2 p.2, by rw [pointMeasureAt_eq_card h, (hcard p).1 hp]; simp⟩
    rw [hset, Subtype.val_injective.encard_image, ← (Set.toFinite _).cast_ncard_eq, hn]
  · have h3 := (pointMeasureAt_eq_card h ⟨q, P.isCrossing_iff.1 hq⟩).symm.trans hq3
    field_simp at h3
    have h1 : ({j | P.dartValue f (⟨q, P.isCrossing_iff.1 hq⟩, j) = 1} :
        Finset (ZMod 4))ᶜ.card = 1 := by
      rw [Finset.card_compl, ZMod.card, show Finset.card _ = 3 from by exact_mod_cast h3]
    obtain ⟨j, hj⟩ := Finset.card_eq_one.1 h1
    refine h.no_three ⟨q, P.isCrossing_iff.1 hq⟩ ⟨j, fun h0 => ?_, fun k hk => ?_⟩
    · have := hj.ge (Finset.mem_singleton_self j)
      simp [h0] at this
    · by_contra h0
      have : k ∈ ({j} : Finset (ZMod 4)) := hj ▸ by simpa using h0
      exact hk (Finset.mem_singleton.1 this)

end Published2.Links.PolygonModels

end
