/-
Ways up and down a function about loops on a surface that do not cross a given set.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RibbonPaths
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.SurfaceRibbon

/-!
# Ways up and down on a surface

A function about loops on a surface has no critical points near them off them.  So from a point near
the loops one may go up or down to any small value.  On the way one need not cross a closed set
that the loops cross once each, where it is a line in squares about the middles of the loops.

## Main definitions

* `FurtherProofs.ContactClass.IsCrossing V f B φ r`: the set `B` is a line in the squares.
* `FurtherProofs.ContactClass.lineStrips φ r η`: strips about these lines.

## Main results

* `FurtherProofs.ContactClass.IsSurfaceRibbon.exists_way`: a short way.
* `FurtherProofs.ContactClass.IsCrossing.exists_way_compl`: a way to a given value off strips.
* `FurtherProofs.ContactClass.IsCrossing.exists_way`: one that does not cross the set.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Short

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {κ : Type*} {T : κ → ℝ × ℝ → X} {Γ V : Set X}
  {ε ρ : ℝ} {f : X → ℝ}

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- **Short ways up and down.**  From a point off the loops one may go up (`0 < b`) and down
(`b < 0`), near the point. -/
theorem IsSurfaceRibbon.exists_way (h : IsSurfaceRibbon (E := E) T Γ V ε ρ f) {x : X} (hx : x ∈ V)
    (h0 : 0 < f x) {N : Set X} (hN : N ∈ 𝓝 x) {b : ℝ} (hb : b ≠ 0) :
    ∃ C ⊆ N, IsPreconnected C ∧ x ∈ C ∧ (∀ y ∈ C, 0 ≤ b * (f y - f x)) ∧
      ∃ y ∈ C, 0 < b * (f y - f x) := by
  set c := chartAt E x
  have hs : x ∈ c.source := mem_chart_source E x
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] ℝ, L = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) f x := ⟨_, rfl⟩
  have hd : HasFDerivAt (fun z => f (c.symm z)) L (c x) := by
    have h1 := ((h.contMDiffAt x hx h0).mdifferentiableAt (by simp)).hasMFDerivAt.2
    simp only [writtenInExtChartAt, mfld_simps] at h1
    rw [hL]
    exact hasFDerivWithinAt_univ.1 h1
  obtain ⟨v, hv⟩ : ∃ v, L v ≠ 0 := by
    by_contra! h1
    exact h.mfderiv_ne_zero x hx h0 (hL.symm.trans (ContinuousLinearMap.ext h1))
  let w := (b * L v) • v
  have hg : HasDerivAt (fun t : ℝ => f (c.symm (c x + t • w))) (b * L v * L v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => c x + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add (c x)
    have h3 : HasFDerivAt (fun z => f (c.symm z)) L (c x + (0 : ℝ) • w) := by simpa using hd
    refine (h3.comp_hasDerivAt (0 : ℝ) h1).congr_deriv ?_
    simp [w]
  have hbc : 0 < b * (b * L v * L v) := by
    have := mul_self_pos.2 (mul_ne_zero hb hv)
    linarith
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < b * (f (c.symm (c x + t • w)) - f x) ∧
      c x + t • w ∈ c.target ∩ c.symm ⁻¹' N := by
    have h1 := ((hasDerivAt_iff_tendsto_slope_zero.1 hg).const_mul b).eventually (Ioi_mem_nhds hbc)
    have h3 : ∀ᶠ t in 𝓝 (0 : ℝ), c x + t • w ∈ c.target ∩ c.symm ⁻¹' N := by
      refine (by fun_prop : Continuous fun t : ℝ => c x + t • w).continuousAt.eventually_mem ?_
      rw [zero_smul, add_zero]
      exact inter_mem (c.open_target.mem_nhds (c.map_source hs))
        ((c.continuousAt_symm (c.map_source hs)).preimage_mem_nhds (by rwa [c.left_inv hs]))
    filter_upwards [nhdsWithin_mono 0 (fun t (ht : 0 < t) => ht.ne') h1, nhdsWithin_le_nhds h3,
      self_mem_nhdsWithin] with t h1 h3 ht
    refine ⟨?_, h3⟩
    have h4 := mul_pos (show 0 < t from ht) h1
    rw [zero_smul, add_zero, zero_add, smul_eq_mul, mul_left_comm, mul_inv_cancel_left₀
      (ne_of_gt ht), c.left_inv hs] at h4
    exact h4
  obtain ⟨δ, hδ, hδR⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hev
  have hIcc : ∀ t ∈ Icc 0 δ, 0 ≤ b * (f (c.symm (c x + t • w)) - f x) ∧
      c x + t • w ∈ c.target ∩ c.symm ⁻¹' N := fun t ht => by
    rcases ht.1.eq_or_lt with rfl | h
    · simpa [c.left_inv hs, c.map_source hs] using mem_of_mem_nhds hN
    · exact (hδR ⟨h, ht.2⟩).imp_left le_of_lt
  refine ⟨(fun t : ℝ => c.symm (c x + t • w)) '' Icc 0 δ, ?_, isPreconnected_Icc.image _
    (c.continuousOn_symm.comp (by fun_prop) fun t ht => (hIcc t ht).2.1),
    ⟨0, ⟨le_rfl, le_of_lt hδ⟩, by simp [c.left_inv hs]⟩, ?_, _,
    mem_image_of_mem _ ⟨le_of_lt hδ, le_rfl⟩, (hδR ⟨hδ, le_rfl⟩).1⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact (hIcc t ht).2.2
  · rintro _ ⟨t, ht, rfl⟩
    exact (hIcc t ht).1

end Short

/-- The square of radius `r` about the middle of a strip. -/
def middleSquare (r : ℝ) : Set (ℝ × ℝ) := {p | |p.1 - 1 / 2| ≤ r ∧ |p.2| ≤ r}

/-- The squares are compact. -/
theorem isCompact_middleSquare (r : ℝ) : IsCompact (middleSquare r) := by
  refine ((isCompact_Icc (a := 1 / 2 - r) (b := 1 / 2 + r)).prod
    (isCompact_Icc (a := -r) (b := r))).of_isClosed_subset ?_ fun p hp => ⟨?_, abs_le.1 hp.2⟩
  · exact (isClosed_le (f := fun p : ℝ × ℝ => |p.1 - 1 / 2|) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun p : ℝ × ℝ => |p.2|) (by fun_prop) continuous_const)
  · have h1 := abs_le.1 hp.1
    exact ⟨by linarith, by linarith⟩

variable {X κ : Type*} [TopologicalSpace X] {V B : Set X} {f : X → ℝ}
  {φ : κ → OpenPartialHomeomorph (ℝ × ℝ) X} {r : ℝ}

/-- In the disjoint squares of radius `r` of the charts `φ i` the function `f` is the distance from
the middle line, and the set `B` is the line across. -/
structure IsCrossing (V : Set X) (f : X → ℝ) (B : Set X)
    (φ : κ → OpenPartialHomeomorph (ℝ × ℝ) X) (r : ℝ) : Prop where
  pos : 0 < r
  subset_source : ∀ i, middleSquare r ⊆ (φ i).source
  eq_of_eq : ∀ i k, ∀ p ∈ middleSquare r, ∀ q ∈ middleSquare r, φ i p = φ k q → i = k ∧ p = q
  apply_square : ∀ i, ∀ p ∈ middleSquare r, φ i p ∈ V ∧ f (φ i p) = |p.1 - 1 / 2|
  mem_iff : ∀ i, ∀ p ∈ middleSquare r, φ i p ∈ B ↔ p.2 = 0

/-- The open strips of height `η` about the lines across the squares. -/
def lineStrips (φ : κ → OpenPartialHomeomorph (ℝ × ℝ) X) (r η : ℝ) : Set X :=
  ⋃ i, φ i '' {p | |p.1 - 1 / 2| < r ∧ |p.2| < η}

namespace IsCrossing

/-- The strips are open. -/
theorem isOpen_lineStrips (h : IsCrossing V f B φ r) {η : ℝ} (hη : η ≤ r) :
    IsOpen (lineStrips φ r η) := isOpen_iUnion fun i => (φ i).isOpen_image_of_subset_source
  ((isOpen_lt (f := fun p : ℝ × ℝ => |p.1 - 1 / 2|) (by fun_prop) continuous_const).inter
    (isOpen_lt (f := fun p : ℝ × ℝ => |p.2|) (by fun_prop) continuous_const))
    fun p hp => h.subset_source i ⟨le_of_lt hp.1, (le_of_lt hp.2).trans hη⟩

variable [T2Space X] [Finite κ] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [ChartedSpace E X] {T : κ → ℝ × ℝ → X} {Γ : Set X} {ε ρ : ℝ} (h : IsCrossing V f B φ r)
  (hf : IsSurfaceRibbon (E := E) T Γ V ε ρ f) {t : ℝ} (ht : t < r) (htε : t ≤ ε) {x : X}
  (hx : x ∈ V) (h0 : 0 < f x) (hxt : f x ≤ t) {e : ℝ} (he : e ∈ Icc 0 t)
include h hf ht htε hx h0 hxt he

/-- **Ways up and down.**  From a point near the loops off strips about the lines one may go to any
smaller distance from the loops, and to any larger one that is small, off the strips. -/
theorem exists_way_compl {η : ℝ} (hηr : η ≤ r) (hxO : x ∉ lineStrips φ r η) :
    ∃ C ⊆ V \ lineStrips φ r η, IsPreconnected C ∧ x ∈ C ∧ (∀ y ∈ C, f y ∈ uIcc (f x) e) ∧
      ∃ y ∈ C, f y = e := by
  have hle : ∀ y, f y ∈ uIcc (f x) e → f y ≤ t := fun y hy => hy.2.trans (max_le hxt he.2)
  set O : Set X := lineStrips φ r η
  set D : Set X := ⋃ i, φ i '' (middleSquare r ∩ {p | |p.2| ≤ η})
  have hsq : {p : ℝ × ℝ | |p.1 - 1 / 2| < r ∧ |p.2| < η} ⊆ middleSquare r ∩ {p | |p.2| ≤ η} :=
    fun p hp => ⟨⟨le_of_lt hp.1, (le_of_lt hp.2).trans hηr⟩, le_of_lt hp.2⟩
  have hOD : O ⊆ D := iUnion_mono fun i => image_mono hsq
  have hD : IsClosed D := isClosed_iUnion_of_finite fun i =>
    (((isCompact_middleSquare r).inter_right (isClosed_le (f := fun p : ℝ × ℝ => |p.2|)
      (by fun_prop) continuous_const)).image_of_continuousOn
        ((φ i).continuousOn.mono fun p hp => h.subset_source i hp.1)).isClosed
  set Z : Set X := {y ∈ V | f y ∈ uIcc (f x) e} \ O
  have hK : IsCompact {y ∈ V | f y ∈ uIcc (f x) e} := by
    have h1 := hf.isCompact.inter_right (isClosed_Icc.preimage hf.continuous :
      IsClosed (f ⁻¹' uIcc (f x) e))
    convert h1 using 1
    ext y
    exact ⟨fun hy => ⟨⟨hy.1, (hle y hy.2).trans htε⟩, hy.2⟩, fun hy => ⟨hy.1.1, hy.2⟩⟩
  have hZ : IsCompact Z := hK.diff (h.isOpen_lineStrips hηr)
  suffices key : ∃ C ⊆ Z, IsPreconnected C ∧ x ∈ C ∧ (C ∩ {y | f y = e}).Nonempty by
    obtain ⟨C, hC, hCc, hxC, y, hyC, hy⟩ := key
    exact ⟨C, fun y hy => ⟨(hC hy).1.1, (hC hy).2⟩, hCc, hxC, fun y hy => (hC hy).1.2, y, hyC, hy⟩
  refine exists_isPreconnected_of_descent (f := fun y => |f y - e|) hZ hZ.isClosed
    (hf.continuous.sub continuous_const).abs.continuousOn (fun y hy hye => ?_)
    ⟨⟨hx, left_mem_uIcc⟩, hxO⟩
  replace hye : f y ≠ e := hye
  have hy0 : 0 < f y := (hf.nonneg y).lt_of_ne fun h1 => hye (by
    have h2 : min (f x) e ≤ 0 := hy.1.2.1.trans_eq h1.symm
    exact h1.symm.trans (le_antisymm he.1 ((min_le_iff.1 h2).resolve_left (not_le.2 h0))))
  by_cases hyD : y ∈ D
  · -- in the strip one goes along the lines
    obtain ⟨i, p, ⟨hp, hpη⟩, rfl⟩ := mem_iUnion.1 hyD
    obtain ⟨a, ha⟩ : ∃ a, a = f (φ i p) := ⟨_, rfl⟩
    have hpa : |p.1 - 1 / 2| = a := by rw [ha, (h.apply_square i p hp).2]
    have har : a < r := ha ▸ (hle _ hy.1.2).trans_lt ht
    have hp2 : |p.2| = η := le_antisymm hpη (not_lt.1 fun h1 =>
      hy.2 (mem_iUnion.2 ⟨i, p, ⟨hpa ▸ har, h1⟩, rfl⟩))
    rw [← ha] at hy0 hye ⊢
    let q : ℝ → ℝ × ℝ := fun s => (1 / 2 + s / a * (p.1 - 1 / 2), p.2)
    have hq : ∀ s ∈ uIcc a e, |(q s).1 - 1 / 2| = s ∧ q s ∈ middleSquare r := fun s hs => by
      have h1 : 0 ≤ s := (le_min hy0.le he.1).trans hs.1
      have h2 : s ≤ r := hs.2.trans (max_le har.le (he.2.trans ht.le))
      have h3 : |(q s).1 - 1 / 2| = s := by
        simp only [q, add_sub_cancel_left, abs_mul, abs_div, abs_of_nonneg h1, abs_of_pos hy0,
          hpa]
        field_simp
      exact ⟨h3, h3.trans_le h2, hp2.trans_le hηr⟩
    have hqp : q a = p := Prod.ext (by simp [q, hy0.ne']) rfl
    refine ⟨φ i '' (q '' uIcc a e), ?_, (isPreconnected_uIcc.image q (by fun_prop)).image _
      ((φ i).continuousOn.mono ?_), ⟨p, ⟨a, left_mem_uIcc, hqp⟩, rfl⟩, _,
      ⟨_, ⟨e, right_mem_uIcc, rfl⟩, rfl⟩, ?_⟩
    · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := h.apply_square i _ (hq s hs).2
      refine ⟨⟨h1, ?_⟩, fun hO => ?_⟩
      · rw [h2, (hq s hs).1]
        exact uIcc_subset_uIcc_right (ha ▸ hy.1.2) hs
      · obtain ⟨k, z, hz, hzq⟩ := mem_iUnion.1 hO
        obtain ⟨-, rfl⟩ := h.eq_of_eq k i z (hsq hz).1 _ (hq s hs).2 hzq
        exact hz.2.ne hp2
    · rintro _ ⟨s, hs, rfl⟩
      exact h.subset_source i (hq s hs).2
    · rw [(h.apply_square i _ (hq e right_mem_uIcc).2).2, (hq e right_mem_uIcc).1, sub_self,
        abs_zero]
      exact abs_pos.2 (sub_ne_zero.2 hye)
  · have hN : ∀ᶠ z in 𝓝 y, z ∉ D ∧ z ∈ V ∧ |f z - f y| < |e - f y| :=
      (hD.isOpen_compl.eventually_mem hyD).and ((hf.isOpen.eventually_mem hy.1.1).and
        ((hf.continuous.sub continuous_const).abs.continuousAt.eventually_lt_const
          (by simpa [sub_eq_zero] using Ne.symm hye)))
    obtain ⟨C, hC, hCc, hyC, hCy, z, hz, hzy⟩ := hf.exists_way hy.1.1 hy0 hN
      (sub_ne_zero.2 (Ne.symm hye))
    have hmem : ∀ z ∈ C, f z ∈ uIcc (f y) e := fun z hz => by
      have h1 := hCy z hz
      have h2 := (hC hz).2.2
      rw [mem_uIcc]
      rcases lt_or_gt_of_ne hye with h3 | h3
      · rw [abs_of_pos (sub_pos.2 h3), abs_lt] at h2
        exact Or.inl ⟨by nlinarith, by linarith⟩
      · rw [abs_of_neg (sub_neg.2 h3), abs_lt] at h2
        exact Or.inr ⟨by linarith, by nlinarith⟩
    refine ⟨C, fun z hz => ⟨⟨(hC hz).2.1, uIcc_subset_uIcc_right hy.1.2 (hmem z hz)⟩,
      fun hO => (hC hz).1 (hOD hO)⟩, hCc, hyC, z, hz, ?_⟩
    rcases mem_uIcc.1 (hmem z hz) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_nonpos (sub_nonpos.2 h2), abs_of_nonpos (sub_nonpos.2 (h1.trans h2))]
      nlinarith
    · rw [abs_of_nonneg (sub_nonneg.2 h1), abs_of_nonneg (sub_nonneg.2 (h1.trans h2))]
      nlinarith

/-- **Ways that do not cross the set.** -/
theorem exists_way (hB : ∀ x ∈ V ∩ B, f x ≤ t → ∃ i, ∃ p ∈ middleSquare r, φ i p = x)
    (hxB : x ∉ B) : ∃ C ⊆ V \ B, IsPreconnected C ∧ x ∈ C ∧ (∀ y ∈ C, f y ∈ uIcc (f x) e) ∧
      ∃ y ∈ C, f y = e := by
  -- a thin strip about the lines
  obtain ⟨η, hη, hηr, hxη⟩ : ∃ η > 0, η ≤ r ∧ ∀ i, ∀ p ∈ middleSquare r, φ i p = x → η < |p.2| := by
    by_cases hx' : ∃ i, ∃ p ∈ middleSquare r, φ i p = x
    · obtain ⟨i, p, hp, rfl⟩ := hx'
      have hp2 : 0 < |p.2| := abs_pos.2 fun h0 => hxB ((h.mem_iff i p hp).2 h0)
      refine ⟨|p.2| / 2, half_pos hp2, by linarith [hp.2], fun k q hq hqp => ?_⟩
      obtain ⟨-, rfl⟩ := h.eq_of_eq k i q hq p hp hqp
      exact half_lt_self hp2
    · exact ⟨r, h.pos, le_rfl, fun i p hp hpx => absurd ⟨i, p, hp, hpx⟩ hx'⟩
  obtain ⟨C, hC, hCc, hxC, hCf, hy⟩ := h.exists_way_compl hf ht htε hx h0 hxt he hηr fun hxO => by
    obtain ⟨i, p, hp, hpx⟩ := mem_iUnion.1 hxO
    exact (hxη i p ⟨le_of_lt hp.1, (le_of_lt hp.2).trans hηr⟩ hpx).not_gt hp.2
  refine ⟨C, fun y hy => ⟨(hC hy).1, fun hyB => (hC hy).2 ?_⟩, hCc, hxC, hCf, hy⟩
  have hyt : f y ≤ t := (hCf y hy).2.trans (max_le hxt he.2)
  obtain ⟨i, p, hp, rfl⟩ := hB y ⟨(hC hy).1, hyB⟩ hyt
  rw [(h.apply_square i p hp).2] at hyt
  exact mem_iUnion.2 ⟨i, p, ⟨hyt.trans_lt ht, by
    rw [(h.mem_iff i p hp).1 hyB, abs_zero]; exact hη⟩, rfl⟩

end IsCrossing

end FurtherProofs.ContactClass
