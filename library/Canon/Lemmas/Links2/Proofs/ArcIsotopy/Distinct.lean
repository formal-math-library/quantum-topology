/-
Ambient isotopic simple arcs between two different marked points have the same class.
-/
import Canon.Bridge.Proofs.MarkedSkein.Isotopy
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.Straight
import Canon.Lemmas.Links2.Proofs.ArcIsotopy.Track

/-!
# Simple arcs between different marked points

Two simple arcs between two different marked points whose points are ambient isotopic have the same
class in the skein algebra: they may be taken to start and end along fixed rays, and motions near
the two marked points make the paths of the points near the ends null-homotopic.

## Main definitions and results

* `Published2.Links.ArcIsotopy.IsStartRay`: the rays.
* `Published2.Links.ArcIsotopy.exists_isStartRay`: they exist.
* `Published2.Links.ArcIsotopy.mk_eq_of_ne`: the classes agree.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Published2.Links.ArcIsotopy

open Canon Canon.MarkedSurface
open _root_.MarkedSurface (AmbientIsotopic exists_isotopy_symm exists_isotopy_trans)
open Skein.RelFibred (halfPoint)

variable {S : Canon.MarkedSurface} {U : Set S.carrier}

/-- What holds at zero and at all small positive numbers holds on small intervals. -/
theorem eventually_forall_Icc {P : ℝ → Prop} (h0 : P 0) (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), P t) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 d, P t := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h
  filter_upwards [Ioc_mem_nhdsGT hu] with d hd t ht
  rcases ht.1.eq_or_lt with rfl | ht0
  exacts [h0, hsub ⟨ht0, ht.2.trans hd.2⟩]

/-- The constant motion. -/
theorem isMotion_refl (S : Canon.MarkedSurface) :
    IsMotion fun _ : ℝ => Diffeomorph.refl (𝓡∂ 2) S.carrier ∞ :=
  ⟨contMDiff_snd, fun _ => rfl, fun _ _ _ => rfl⟩

variable (U) in
/-- A **ray** for the simple arcs that start at the marked point `p`: every such arc can be changed
near its start to start along the ray; and for two isotopic arcs that start along the ray a motion
in `U` keeps this start and makes the path of a point near the start null-homotopic. -/
structure IsStartRay (p : S.carrier) (r : ℝ → S.carrier) : Prop where
  exists_isStartChange : ∀ A : SimpleArc S, A.curve 0 = p →
    ∃ B : SimpleArc S, IsStartChange U A B ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), B.curve t = r t
  exists_isMotion : ∀ {A B : SimpleArc S} (K : ArcHomotopy A B), A.curve 0 = p →
    (∀ᶠ t in 𝓝[>] (0 : ℝ), A.curve t = r t) → (∀ᶠ t in 𝓝[>] (0 : ℝ), B.curve t = r t) →
    ∀ᶠ d in 𝓝[>] (0 : ℝ), ∃ Ξ : ℝ → S.carrier ≃ₘ⟮𝓡∂ 2, 𝓡∂ 2⟯ S.carrier, IsMotion Ξ ∧
      (∀ s, ∀ x ∉ U, Ξ s x = x) ∧ (∀ t ∈ Icc 0 d, Ξ 1 (B.curve t) = A.curve t) ∧
        IsNullSegment S.freePoints (fun u => Ξ u (K.toFun u d)) 0 1

/-- **Every marked point has a ray.** -/
theorem exists_isStartRay {p : S.carrier} (hp : p ∈ S.marked) (hU : IsOpen U) (hpU : p ∈ U) :
    ∃ r, IsStartRay U p r := by
  rcases (𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint p with hi | hb
  · obtain ⟨q, hq, rfl⟩ := exists_isEndChart_plane hp hi hU hpU
    refine ⟨fun t => q t, fun A hA => hq.exists_isStartChange_inner hA,
      fun {A B} K hA hAr hBr => ?_⟩
    have hAB : ∀ᶠ t in 𝓝[>] (0 : ℝ), A.curve t = q t ∧ B.curve t = q t := hAr.and hBr
    filter_upwards [K.eventually_exists_turn hq (v := 1) (w := 1) (by simp) (by simp) hA
      (by simpa using hAr) (by simpa using hBr), eventually_forall_Icc
        (by rw [K.ends.1, hA]; simp) hAB, Ioo_mem_nhdsGT one_pos] with d ⟨α, hα, hturn⟩ hd hd1
    obtain ⟨Ξ, hΞ, hΞq, hΞU⟩ := hq.exists_turn α
    refine ⟨Ξ, hΞ, hΞU, fun t ht => ?_, (hturn (fun s => Ξ s) hΞq).isNullSegment hq⟩
    rw [(hd t ht).1, (hd t ht).2, hΞq 1 t (by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact ht.2.trans hd1.2.le)]
    rw [mul_one] at hα
    rw [Complex.ofReal_one, one_mul, Complex.exp_neg, hα, inv_one, one_mul]
  · obtain ⟨q, hq, rfl⟩ := exists_isEndChart_halfPlane hp hb hU hpU
    refine ⟨fun t => q (halfPoint t t), fun A hA => hq.exists_isStartChange_wall hA,
      fun {A B} K hA hAr hBr => ?_⟩
    have hAB : ∀ᶠ t in 𝓝[>] (0 : ℝ), B.curve t = A.curve t := by
      filter_upwards [hAr, hBr] with t h h' using h'.trans h.symm
    filter_upwards [K.eventually_isNullSegment hq hA hAB, eventually_forall_Icc K.ends.1 hAB] with
      d hd hd'
    exact ⟨_, isMotion_refl S, fun _ _ _ => rfl, hd', hd⟩

/-- Whether a segment is null-homotopic depends on the curve over the segment alone. -/
theorem isNullSegment_congr {Y : Type*} [TopologicalSpace Y] {P : Set Y} {f g : ℝ → Y} {a b : ℝ}
    (h : IsNullSegment P f a b) (he : EqOn f g (uIcc a b)) : IsNullSegment P g a b := by
  obtain ⟨x₀, hr, h1, h2⟩ := h
  exact ⟨x₀, ⟨hr.1.congr he.symm, fun t ht => he ht ▸ hr.2 t ht⟩, by
    rw [← he left_mem_uIcc, ← he right_mem_uIcc, h1], by rw [segmentValue_congr hr he, h2]⟩

/-- Near an end of a simple arc in an open set the arc stays in the set. -/
private theorem eventually_curve_mem {A : SimpleArc S} (hU : IsOpen U) (h : A.curve 1 ∈ U) :
    ∀ᶠ t in 𝓝[<] (1 : ℝ), A.curve t ∈ U := by
  have h1 := (A.continuousOn 1 (right_mem_Icc.2 zero_le_one)).eventually_mem (hU.mem_nhds h)
  rw [← nhdsWithin_Ioo_eq_nhdsLT zero_lt_one]
  exact h1.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)

/-- Small numbers are mirrored to numbers near one. -/
private theorem tendsto_one_sub : Tendsto (fun t : ℝ => 1 - t) (𝓝[>] 0) (𝓝[<] 1) :=
  tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 1 (by simp)).mono_left
    nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun t ht => by
      rw [mem_Iio]; linarith [mem_Ioi.1 ht]⟩

/-- A simple arc and the arc run backwards are isotopic. -/
theorem SimpleArc.isIsotopic_reverse (A : SimpleArc S) : A.diagram.IsIsotopic A.reverse.diagram :=
  .of_image_eq (SimpleArc.image_diagram_comp _).symm

/-- Isotopic simple arcs have the same class. -/
theorem SimpleArc.mk_eq_of_isIsotopic {A B : SimpleArc S} (h : A.diagram.IsIsotopic B.diagram) :
    ClassicalSkeinAlgebra.mk A.diagram = ClassicalSkeinAlgebra.mk B.diagram :=
  (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).2 (Ideal.subset_span (.inl ⟨_, _, h, rfl⟩))

/-- Isotopic simple arcs have ambient isotopic points. -/
theorem SimpleArc.ambientIsotopic {A B : SimpleArc S} (h : A.diagram.IsIsotopic B.diagram) :
    AmbientIsotopic (S.marked : Set S.carrier) (A.curve '' Icc 0 1) (B.curve '' Icc 0 1) := by
  rw [← SimpleArc.image_diagram, ← SimpleArc.image_diagram]
  exact h.ambientIsotopic

/-- A simple arc between two different marked points is isotopic to one that starts and ends along
given rays. -/
private theorem exists_straight {U' : Set S.carrier} (hU : IsOpen U) (hd : Disjoint U U')
    {r r' : ℝ → S.carrier} {A : SimpleArc S} (hr : IsStartRay U (A.curve 0) r)
    (hr' : IsStartRay U' (A.curve 1) r') (h0 : A.curve 0 ∈ U) :
    ∃ B : SimpleArc S, A.diagram.IsIsotopic B.diagram ∧ B.curve 0 = A.curve 0 ∧
      B.curve 1 = A.curve 1 ∧ (∀ᶠ t in 𝓝[>] (0 : ℝ), B.curve t = r t) ∧
        ∀ᶠ t in 𝓝[>] (0 : ℝ), B.reverse.curve t = r' t := by
  obtain ⟨B, hB, hBr⟩ := hr.exists_isStartChange A rfl
  obtain ⟨C, hC, hCr⟩ := hr'.exists_isStartChange B.reverse (by simp [hB.one])
  have hC1 : ∀ᶠ t in 𝓝[<] (1 : ℝ), C.curve t = B.reverse.curve t :=
    hC.near_one ((eventually_curve_mem hU (by simpa [hB.zero] using h0)).mono
      fun t ht ht' => disjoint_left.1 hd ht ht')
  refine ⟨C.reverse, ((hB.isIsotopic.trans _ _ _ B.isIsotopic_reverse).trans _ _ _
    hC.isIsotopic).trans _ _ _ C.isIsotopic_reverse, ?_, ?_, ?_, ?_⟩
  · simp [hC.one, hB.zero]
  · simp [hC.zero, hB.one]
  · filter_upwards [tendsto_one_sub.eventually hC1, hBr] with t ht ht'
    simpa [ht'] using ht
  · simpa using hCr

/-- **Ambient isotopic simple arcs between two different marked points have the same class.** -/
theorem mk_eq_of_ne {A B : SimpleArc S} (hne : A.curve 0 ≠ A.curve 1)
    (h : AmbientIsotopic (S.marked : Set S.carrier) (A.curve '' Icc 0 1) (B.curve '' Icc 0 1)) :
    ClassicalSkeinAlgebra.mk A.diagram = ClassicalSkeinAlgebra.mk B.diagram := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the second arc, run in the same direction
  obtain ⟨B₁, hB, hB0, hB1⟩ : ∃ B₁ : SimpleArc S, B.diagram.IsIsotopic B₁.diagram ∧
      B₁.curve 0 = A.curve 0 ∧ B₁.curve 1 = A.curve 1 := by
    rcases exists_arcHomotopy h with ⟨⟨K⟩⟩ | ⟨⟨K⟩⟩
    exacts [⟨B, .refl _, K.ends⟩, ⟨B.reverse, B.isIsotopic_reverse, K.ends⟩]
  obtain ⟨U, U', hU, hU', hpU, hpU', hd⟩ := t2_separation hne
  obtain ⟨r, hr⟩ := exists_isStartRay A.curve_zero_mem hU hpU
  obtain ⟨r', hr'⟩ := exists_isStartRay A.curve_one_mem hU' hpU'
  obtain ⟨A', hA, hA0, hA1, hAr, hAr'⟩ := exists_straight hU hd hr hr' hpU
  obtain ⟨B', hB', hB0', hB1', hBr, hBr'⟩ := exists_straight hU hd (A := B₁) (hB0 ▸ hr)
    (hB1 ▸ hr') (hB0 ▸ hpU)
  have hAB := exists_isotopy_trans (exists_isotopy_symm (SimpleArc.ambientIsotopic hA))
    (exists_isotopy_trans h (SimpleArc.ambientIsotopic (hB.trans _ _ _ hB')))
  obtain ⟨K⟩ : Nonempty (ArcHomotopy A' B') := by
    rcases exists_arcHomotopy hAB with hK | ⟨⟨K⟩⟩
    · exact hK
    · refine absurd K.ends.1 ?_
      rw [SimpleArc.reverse_curve, sub_zero, hB1', hB1, hA0]
      exact hne.symm
  -- motions near the two ends
  obtain ⟨d, ⟨⟨Ξ, hΞ, hΞU, hΞ1, hΞn⟩, Ξ', hΞ', hΞU', hΞ1', hΞn'⟩, ⟨hKU, hKU'⟩, hd0, hd1⟩ :=
    (((hr.exists_isMotion K hA0 hAr hBr).and (hr'.exists_isMotion K.reverse (by simp [hA1]) hAr'
      hBr')).and (((K.eventually_mem (hU.mem_nhds (hA0 ▸ hpU))).and (K.reverse.eventually_mem
        (hU'.mem_nhds (by simpa [hA1] using hpU')))).and
          (Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)))).exists
  have hd0' : d ∈ Icc 0 d := ⟨hd0.le, le_rfl⟩
  have hIcc : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hfix : ∀ s, ∀ x ∈ U', Ξ s x = x := fun s x hx => hΞU s x fun h => disjoint_left.1 hd h hx
  have hfix' : ∀ s, ∀ x ∈ U, Ξ' s x = x := fun s x hx => hΞU' s x (disjoint_left.1 hd hx)
  have hmem : ∀ s, ∀ x ∈ U, Ξ s x ∈ U := fun s x hx => by_contra fun h => h <| by
    have e : Ξ s x = x := (Ξ s).injective (hΞU s _ h)
    rwa [e]
  rw [SimpleArc.mk_eq_of_isIsotopic hA, SimpleArc.mk_eq_of_isIsotopic (hB.trans _ _ _ hB'),
    ((K.move hΞ).move hΞ').mk_eq hd0 hd1 ?_ (isNullSegment_congr hΞn fun u hu => ?_)
      (isNullSegment_congr hΞn' fun u hu => ?_)]
  · exact (SimpleArc.mk_eq_of_isIsotopic ((SimpleArc.isIsotopic_move hΞ).trans _ _ _
      (SimpleArc.isIsotopic_move hΞ'))).symm
  · rintro t (ht | ht)
    · show Ξ' 1 (Ξ 1 (B'.curve t)) = A'.curve t
      have h1 := hKU 0 h01 t ht
      rw [K.zero ⟨ht.1, by linarith [ht.2]⟩] at h1
      rw [hΞ1 t ht, hfix' 1 _ h1]
    · show Ξ' 1 (Ξ 1 (B'.curve t)) = A'.curve t
      have ht' : 1 - t ∈ Icc 0 d := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have h1 := hKU' 1 h11 _ ht'
      have h2 := hΞ1' _ ht'
      rw [K.reverse.one ⟨ht'.1, by linarith [ht'.2]⟩] at h1
      simp only [SimpleArc.reverse_curve, sub_sub_cancel] at h1 h2
      rw [hfix 1 _ h1, h2]
  · exact (hfix' u _ (hmem u _ (hKU u (hIcc ▸ hu) d hd0'))).symm
  · exact congrArg (Ξ' u) (hfix u _ (hKU' u (hIcc ▸ hu) d hd0')).symm

end Published2.Links.ArcIsotopy

end
