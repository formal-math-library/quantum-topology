import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.FloerAnalysis.NICE.PolygonModel
import Canon.Lemmas.Jordan.Arc
import Canon.Published2.EmbeddedPolygon

/-!
# Embedded polygons with a parametrisation

A polygon disc of a pair of curve families on a Riemann surface is a function with coefficients zero
and one together with an embedding of the closed disc onto the closure of the regions of coefficient
one. The functions that have such an embedding are the official embedded polygons
`Published2.EmbeddedPolygon.IsEmbeddedPolygon`, and their corners are the convex corners. The
condition on the boundary follows from invariance of domain, and the number of corners is even
because the two families alternate.

## Main results

* `Published2.Links.PolygonDisc.isPolygonDisc_iff`
* `Published2.Links.PolygonDisc.isCorner_iff`
-/

open Set Filter Metric Topology FloerAnalysis Published2.EmbeddedPolygon
open FloerAnalysis.NICE (circlePoint arc)
open scoped Real

namespace Published2.Links.PolygonDisc

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- An embedded closed disc in a surface has the image of the circle as its boundary. -/
theorem image_sphere_eq_frontier [T2Space S] {e : ℂ → S} (he : ContinuousOn e (closedBall 0 1))
    (hinj : InjOn e (closedBall 0 1)) : e '' sphere 0 1 = frontier (e '' closedBall 0 1) := by
  have hin : e '' ball 0 1 ⊆ interior (e '' closedBall 0 1) := by
    rintro _ ⟨z, hz, rfl⟩
    set φ := chartAt ℂ (e z)
    have hW : IsOpen (ball 0 1 ∩ e ⁻¹' φ.source) :=
      (he.mono ball_subset_closedBall).isOpen_inter_preimage isOpen_ball φ.open_source
    have hsub : ball 0 1 ∩ e ⁻¹' φ.source ⊆ closedBall 0 1 :=
      inter_subset_left.trans ball_subset_closedBall
    have ho := Brouwer.isOpen_image_of_injOn_of_finrank_eq (E := ℂ) (F := ℂ) rfl hW
      (f := φ ∘ e) (φ.continuousOn.comp (he.mono hsub) inter_subset_right)
      (φ.injOn.comp (hinj.mono hsub) inter_subset_right)
    refine mem_interior.2 ⟨e '' (ball 0 1 ∩ e ⁻¹' φ.source), image_mono hsub, ?_, z,
      ⟨hz, mem_chart_source ℂ (e z)⟩, rfl⟩
    rw [image_comp] at ho
    exact (φ.isOpen_image_iff_of_subset_source (image_subset_iff.2 inter_subset_right)).1 ho
  have hout : ∀ z ∈ sphere (0 : ℂ) 1, e z ∉ interior (e '' closedBall 0 1) := fun z hz hi => by
    set φ := chartAt ℂ (e z)
    set g := Function.invFunOn e (closedBall (0 : ℂ) 1)
    have hK : interior (e '' closedBall 0 1) ⊆ e '' closedBall 0 1 := interior_subset
    have hg := (Jordan.continuousOn_invFunOn (isCompact_closedBall (0 : ℂ) 1) he hinj).mono hK
    have hgi : InjOn g (interior (e '' closedBall 0 1)) := fun x hx y hy hxy => by
      rw [← Function.invFunOn_eq (hK hx), ← Function.invFunOn_eq (hK hy)]
      exact congrArg e hxy
    have hm : MapsTo φ.symm (φ.target ∩ φ.symm ⁻¹' interior (e '' closedBall 0 1))
        (interior (e '' closedBall 0 1)) := fun _ h => h.2
    have ho := Brouwer.isOpen_image_of_injOn_of_finrank_eq (E := ℂ) (F := ℂ) rfl
      (φ.isOpen_inter_preimage_symm isOpen_interior) (f := g ∘ φ.symm)
      (hg.comp (φ.continuousOn_symm.mono inter_subset_left) hm)
      (hgi.comp (φ.symm.injOn.mono inter_subset_left) hm)
    have hz' : z ∈ interior (closedBall (0 : ℂ) 1) := by
      refine mem_interior.2 ⟨_, ?_, ho, φ (e z),
        ⟨mem_chart_target ℂ _, by simpa [φ, mem_chart_source] using hi⟩, ?_⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact Function.invFunOn_mem (hK (hm hw))
      · rw [Function.comp_apply, φ.left_inv (mem_chart_source ℂ _)]
        exact hinj.leftInvOn_invFunOn (sphere_subset_closedBall hz)
    rw [interior_closedBall _ one_ne_zero, mem_ball_zero_iff] at hz'
    exact hz'.ne (mem_sphere_zero_iff_norm.1 hz)
  rw [((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn he).isClosed.frontier_eq]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨mem_image_of_mem e (sphere_subset_closedBall hz), hout z hz⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, hi⟩
    refine mem_image_of_mem e (mem_sphere_zero_iff_norm.2 (le_antisymm (by simpa using hz) ?_))
    exact not_lt.1 fun h => hi (hin (mem_image_of_mem e (mem_ball_zero_iff.2 h)))

/-- One of four places has the value one, or all but one, exactly if the sum of the values is one,
or three. -/
theorem bool_sum (b : ZMod 4 → Bool) :
    ((∃ j, b j = true ∧ ∀ k, k ≠ j → ¬ b k = true) ↔ ∑ j, (if b j = true then 1 else 0) = 1) ∧
      ((∃ j, ¬ b j = true ∧ ∀ k, k ≠ j → b k = true) ↔
        ∑ j, (if b j = true then 1 else 0) = 3) := by
  revert b
  decide

variable [RiemannSurface S] {d : ℕ} {P : Cells.CurvePair S d} {f : S → ℤ}

/-- The mean of the coefficients at a crossing counts the quarters of coefficient one. -/
theorem pointMeasureAt_eq (hf : P.IsRegionConstant f) (h01 : ∀ q ∈ P.off, f q = 0 ∨ f q = 1)
    (p : P.Crossing) : pointMeasureAt (P.circles false) (P.circles true) f p =
      ((∑ j, if decide (P.dartValue f (p, j) = 1) = true then 1 else 0 : ℕ) : ℚ) / 4 := by
  rw [Cells.CurvePair.pointMeasureAt_eq hf]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h01 _ (P.cornerPoint_mem_off (p, j)) with h | h <;> simp [Cells.CurvePair.dartValue, h]

/-- For coefficients zero and one the corners of the proof are the convex corners. -/
theorem isCorner_iff (hf : P.IsRegionConstant f) (h01 : ∀ q ∈ P.off, f q = 0 ∨ f q = 1)
    (p : P.Crossing) :
    P.IsCorner f p ↔ IsConvexCorner (P.circles false) (P.circles true) f p := by
  have h := (bool_sum fun j => decide (P.dartValue f (p, j) = 1)).1
  simp only [decide_eq_true_eq] at h
  rw [IsConvexCorner, and_iff_right (P.isCrossing_iff.2 p.2), pointMeasureAt_eq hf h01,
    div_left_inj' (by norm_num), Nat.cast_eq_one]
  simpa [Cells.CurvePair.IsCorner] using h

/-- For coefficients zero and one the crossings with three quarters of value one are the concave
corners. -/
theorem three_iff (hf : P.IsRegionConstant f) (h01 : ∀ q ∈ P.off, f q = 0 ∨ f q = 1)
    (p : P.Crossing) : (∃ j, P.dartValue f (p, j) ≠ 1 ∧ ∀ k, k ≠ j → P.dartValue f (p, k) = 1) ↔
      pointMeasureAt (P.circles false) (P.circles true) f p = 3 / 4 := by
  have h := (bool_sum fun j => decide (P.dartValue f (p, j) = 1)).2
  simp only [decide_eq_true_eq] at h
  rw [pointMeasureAt_eq hf h01, div_left_inj' (by norm_num), ← Nat.cast_ofNat (R := ℚ),
    Nat.cast_inj]
  simpa using h

/-- A polygon has an even number of corners: the two families of curves alternate. -/
theorem even_ncard_corners {e : ℂ → S} (h : P.IsPolygonDisc f e) :
    Even {p : P.Crossing | P.IsCorner f p}.ncard := by
  obtain ⟨θ, hθ, hrange⟩ := h.exists_angles rfl 0
  generalize {p : P.Crossing | P.IsCorner f p}.ncard = m at θ hθ hrange
  obtain _ | n := m
  · exact Even.zero
  rw [zero_add] at hrange
  have hmem : ∀ k, θ k ∈ Ico (0 : ℝ) (2 * π) ∧ P.IsCornerAt f e (θ k) := fun k =>
    hrange.le (mem_range_self k)
  have hshift : ∀ t, circlePoint (t + 2 * π) = circlePoint t := NICE.circlePoint_add_two_pi
  set φ : ℕ → ℝ := fun k => if hk : k < n + 1 then θ ⟨k, hk⟩ else θ 0 + 2 * π
  have hφ1 : ∀ k (hk : k < n + 1), φ k = θ ⟨k, hk⟩ := fun k hk => dif_pos hk
  have hφ2 : φ (n + 1) = θ 0 + 2 * π := dif_neg (lt_irrefl _)
  have hlt : ∀ k < n + 1, φ k < φ (k + 1) := fun k hk => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
    · rw [hφ1 k hk, hφ1 (k + 1) (by omega)]
      exact hθ (by simp [Fin.lt_def])
    · rw [hφ1 _ hk, hφ2]
      linarith [(hmem ⟨k, hk⟩).1.2, (hmem 0).1.1]
  have hcorner : ∀ k ≤ n + 1, P.IsCornerAt f e (φ k) := fun k hk => by
    rcases Nat.lt_or_eq_of_le hk with hk' | rfl
    · rw [hφ1 k hk']
      exact (hmem _).2
    · rw [hφ2, Cells.CurvePair.IsCornerAt, hshift]
      exact (hmem 0).2
  have hno : ∀ k < n + 1, ∀ t ∈ Ioo (φ k) (φ (k + 1)), ¬ P.IsCornerAt f e t := by
    intro k hk t ht htc
    rw [hφ1 k hk] at ht
    have h0 := (hmem ⟨k, hk⟩).1.1
    rcases lt_or_ge t (2 * π) with h2 | h2
    · obtain ⟨j, rfl⟩ := hrange.ge ⟨⟨h0.trans ht.1.le, h2⟩, htc⟩
      have hj : k + 1 ≤ j := Fin.lt_def.1 (hθ.lt_iff_lt.1 ht.1)
      rw [hφ1 (k + 1) (by omega)] at ht
      exact ht.2.not_ge (hθ.monotone (Fin.le_def.2 hj))
    · have hk' : k + 1 = n + 1 := by
        by_contra hne
        rw [hφ1 (k + 1) (by omega)] at ht
        exact h2.not_gt (ht.2.trans (hmem _).1.2)
      rw [hk', hφ2] at ht
      obtain ⟨j, hj⟩ := hrange.ge ⟨(⟨by linarith, by linarith [ht.2, (hmem 0).1.2]⟩ :
        t - 2 * π ∈ Ico 0 (2 * π)), by
          rwa [Cells.CurvePair.IsCornerAt, ← hshift, sub_add_cancel]⟩
      linarith [ht.2, hθ.monotone (Fin.zero_le j)]
  have hside : ∀ k, k < n + 1 → ∃ c, ∀ ζ ∈ arc (φ k) (φ (k + 1)), e ζ ∈ P.union c := fun k hk => by
    obtain ⟨c, i, hc⟩ := h.exists_side (hlt k hk) (hno k hk)
    exact ⟨c, fun ζ hζ => Cells.CurvePair.IsPolygonDisc.mem_union_of_mem_circles (hc ζ hζ)⟩
  choose! c hc using hside
  have halt : ∀ k < n, c (k + 1) = !c k := fun k hk =>
    h.family_ne (hlt k (by omega)) (hlt (k + 1) (by omega)) (hcorner (k + 1) (by omega))
      (hc k (by omega)) (hc (k + 1) (by omega))
  have hpar : ∀ k ≤ n, c k = (c 0 ^^ decide (¬ Even k)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [halt k (by omega), ih (by omega)]
      by_cases he : Even k <;> simp [he, Nat.even_add_one]
  have hlast : c 0 = !c n := by
    refine h.family_ne (A := φ n) (B := φ (n + 1)) (C := φ 1 + 2 * π) (hlt n (by omega)) ?_
      (hcorner _ le_rfl) (hc n (by omega)) ?_
    · have := hlt 0 (by omega)
      rw [hφ1 0 (by omega)] at this
      rw [hφ2]
      exact add_lt_add_left this _
    · rintro _ ⟨s, hs, rfl⟩
      rw [← sub_add_cancel s (2 * π), hshift]
      refine hc 0 (by omega) _ ⟨s - 2 * π, ⟨?_, by linarith [hs.2]⟩, rfl⟩
      rw [hφ1 0 (by omega)]
      rw [hφ2] at hs
      exact le_sub_iff_add_le.2 hs.1
  rw [hpar n le_rfl] at hlast
  rw [Nat.even_add_one]
  intro he
  simp [he] at hlast

omit [RiemannSurface S] in
/-- A function is constant on the regions in the sense of the proof exactly when it is so in the
official sense. -/
theorem isRegionConstant_iff : P.IsRegionConstant f ↔
    ∀ R ∈ regions (P.circles false) (P.circles true), ∀ p ∈ R, ∀ q ∈ R, f p = f q := by
  constructor
  · rintro h _ ⟨q, hq, rfl⟩ p hp r hr
    exact (h q hq p hp).trans (h q hq r hr).symm
  · exact fun h q hq r hr => h _ ⟨q, hq, rfl⟩ r hr q (mem_connectedComponentIn hq)

/-- **Polygon discs.** The map `e` presents the function `f` as a polygon disc exactly when `f` is
an official embedded polygon and `e` embeds the closed disc onto it. -/
theorem isPolygonDisc_iff {e : ℂ → S} : P.IsPolygonDisc f e ↔
    (∃ n, IsEmbeddedPolygon (P.circles false) (P.circles true) n f) ∧
      ContinuousOn e (closedBall 0 1) ∧ InjOn e (closedBall 0 1) ∧
        e '' closedBall 0 1 = P.polygonSet f := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := even_ncard_corners h
    refine ⟨⟨n, isRegionConstant_iff.1 h.const, h.zero_or_one, ?_, ?_, fun p hp h3 => ?_⟩,
      h.continuousOn, h.injOn, h.image_closedBall⟩
    · have hemb := (continuousOn_iff_continuous_domRestrict.1 h.continuousOn).isClosedEmbedding
        (injOn_iff_injective.1 h.injOn)
      exact ⟨(hemb.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr
        ((range_domRestrict _ _).trans h.image_closedBall))).symm⟩
    · have hset : {p | IsConvexCorner (P.circles false) (P.circles true) f p} =
          Subtype.val '' {p : P.Crossing | P.IsCorner f p} := by
        ext p
        refine ⟨fun hp => ⟨⟨p, P.isCrossing_iff.1 hp.1⟩, ?_, rfl⟩, ?_⟩
        · exact (isCorner_iff h.const h.zero_or_one _).2 hp
        · rintro ⟨p, hp, rfl⟩
          exact (isCorner_iff h.const h.zero_or_one p).1 hp
      rw [hset, Subtype.val_injective.encard_image, ← (toFinite _).cast_ncard_eq, hn, two_mul]
    · exact h.no_three ⟨p, P.isCrossing_iff.1 hp⟩ ((three_iff h.const h.zero_or_one _).2 h3)
  · rintro ⟨⟨n, hc, h01, -, -, h3⟩, he, hinj, himg⟩
    have hc' := isRegionConstant_iff.2 hc
    exact ⟨hc', h01, fun p hp => h3 p (P.isCrossing_iff.2 p.2) ((three_iff hc' h01 p).1 hp), he,
      hinj, himg, himg ▸ image_sphere_eq_frontier he hinj⟩

end Published2.Links.PolygonDisc
