/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionEndsSlide

/-!
# Straight ends of a web on a wall

In a chart at the wall an edge of a web is made straight near an end, and the end is moved along the
wall, or up and down, as long as it does not pass another end in height.

## Main definitions

* `FurtherTheorems.SLnInjective.IsEndMove`: isotopies near ends on the walls.
* `FurtherTheorems.SLnInjective.IsLineEnd`: an edge is straight near an end.

## Main results

* `FurtherTheorems.SLnInjective.exists_slope_wallCoord`: the direction of an edge at an end.
* `FurtherTheorems.SLnInjective.exists_isEndMove_isLineEnd`: the isotopy.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein Skein.SLnCut Skein.WallTangle Skein.WebPicture FurtherTheory.CornerGeneration

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {j₀ : Fin nE} {b : Bool} {ρ : ℝ} {O : Set (S × ℝ)}
  {ch : OpenPartialHomeomorph S (EuclideanHalfSpace 2)}

/-- **The direction of an edge at an end on a wall.**  Near such an end some linear form of the
coordinates of the surface increases along the edge. -/
theorem exists_slope_wallCoord (hch : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch ch.source)
    (hch' : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch.symm ch.target) (hp : IsWebParam n c e)
    (hx : (endFrame e (j₀, b)).proj.1 ∈ (𝓡∂ 2).boundary S)
    (hxs : (endFrame e (j₀, b)).proj.1 ∈ ch.source) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ (β ρ : ℝ) (d : ℝ → ℝ), 0 < ρ ∧ ρ < η ∧ (∀ t ∈ endTimes b ρ, (e j₀ t).proj.1 ∈ ch.source) ∧
      ContDiffOn ℝ ∞ (fun t => wallCoord ch (e j₀ t).proj) (endTimes b ρ) ∧
      ∀ t ∈ endTimes b ρ, HasDerivWithinAt (fun t => (wallCoord ch (e j₀ t).proj).1 0 +
        β * (wallCoord ch (e j₀ t).proj).1 1) (d t) (endTimes b ρ) t ∧ 0 < endSign b * d t := by
  have hF := (hp.2.1 j₀).1
  have hb := endTime_mem_Icc b
  set γ : ℝ → ModelVec := fun t => wallCoord ch (e j₀ t).proj with hγ
  -- the times in the chart
  obtain ⟨δ, hδ, hδt⟩ := Metric.mem_nhdsWithin_iff.1
    ((continuous_fst.comp_continuousOn hF.1.continuousOn) _ hb (ch.open_source.mem_nhds hxs))
  set ρ₁ := min δ η / 2 with hρ₁
  have hρ₁0 : 0 < ρ₁ := half_pos (lt_min hδ hη)
  have hρ₁δ : ρ₁ < δ := (half_lt_self (lt_min hδ hη)).trans_le (min_le_left _ _)
  have hρ₁η : ρ₁ < η := (half_lt_self (lt_min hδ hη)).trans_le (min_le_right _ _)
  have hρ₁1 : ρ₁ ≤ 1 := hρ₁η.le.trans hη1
  have hsrc : ∀ t ∈ endTimes b ρ₁, (e j₀ t).proj.1 ∈ ch.source := fun t ht => by
    refine hδt ⟨?_, ht.1⟩
    rw [Metric.mem_ball, Real.dist_eq, ← depth_eq_abs ht.1]
    exact ht.2.trans hρ₁δ
  have hT := uniqueDiffOn_endTimes (b := b) hρ₁1
  have hbT : endTime b ∈ endTimes b ρ₁ :=
    ⟨hb, by show depth b (endTime b) < ρ₁; rw [depth_endTime]; exact hρ₁0⟩
  have hγc : ContDiffOn ℝ ∞ γ (endTimes b ρ₁) := by
    have h1 := hF.1.mono (inter_subset_left : endTimes b ρ₁ ⊆ Icc 0 1)
    exact (contMDiffOn_iff_contDiffOn.1 ((𝓡∂ 2).contMDiff.comp_contMDiffOn
      (hch.comp (contMDiff_fst.comp_contMDiffOn h1) hsrc))).prodMk
        (contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn h1))
  set v := derivWithin γ (endTimes b ρ₁) with hv
  have hγd : ∀ t ∈ endTimes b ρ₁, HasDerivWithinAt γ (v t) (endTimes b ρ₁) t := fun t ht =>
    (hγc.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hlin : ∀ (β : ℝ) {t : ℝ} {T : Set ℝ} {w : ModelVec}, HasDerivWithinAt γ w T t →
      HasDerivWithinAt (fun t => (γ t).1 0 + β * (γ t).1 1) (w.1 0 + β * w.1 1) T t := by
    intro β t T w h
    set L : ModelVec →L[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 2) +
      β • EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).comp (.fst ℝ _ ℝ)
    exact L.hasFDerivAt.comp_hasDerivWithinAt t h
  -- the edge does not leave the surface
  have hv0 : 0 ≤ endSign b * (v (endTime b)).1 0 := by
    have h1 : HasDerivWithinAt (fun t => (γ t).1 0) ((v (endTime b)).1 0) (endTimes b ρ₁)
        (endTime b) := by simpa using hlin 0 (hγd _ hbT)
    have h2 : IsLocalMinOn (fun t => (γ t).1 0) (endTimes b ρ₁) (endTime b) := by
      refine IsMinOn.localize fun t ht => ?_
      show (γ (endTime b)).1 0 ≤ (γ t).1 0
      have h3 : (γ (endTime b)).1 0 = 0 := (Surface.mem_boundary_iff_chart ch hxs).1 hx
      rw [h3]
      exact (ch (e j₀ t).proj.1).2
    have h3 : endSign b * (ρ₁ / 2) ∈ posTangentConeAt (endTimes b ρ₁) (endTime b) := by
      refine mem_posTangentConeAt_of_segment_subset ?_
      have h4 : Convex ℝ (endTimes b ρ₁) := by
        rw [endTimes_eq hρ₁1]
        cases b
        exacts [convex_Ico 0 ρ₁, convex_Ioc _ 1]
      refine h4.segment_subset hbT ?_
      rw [← depth_eq_add]
      have h5 : ρ₁ / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine ⟨depth_mem h5, ?_⟩
      show depth b (depth b (ρ₁ / 2)) < ρ₁
      rw [depth_depth]
      linarith
    have h4 := h2.hasFDerivWithinAt_nonneg h1.hasFDerivWithinAt h3
    have h5 : 0 ≤ endSign b * (ρ₁ / 2) * (v (endTime b)).1 0 := by simpa using h4
    have h6 : 0 ≤ ρ₁ / 2 * (endSign b * (v (endTime b)).1 0) := by linarith
    exact nonneg_of_mul_nonneg_right h6 (half_pos hρ₁0)
  -- the edge is not vertical
  have hv1 : (v (endTime b)).1 ≠ 0 := by
    intro h0
    set σ : ℝ → S := fun t => (e j₀ t).proj.1 with hσ
    set f : EuclideanSpace ℝ (Fin 2) → S := fun q => (wallAt ch (q, 0)).1 with hf
    set U : Set (EuclideanSpace ℝ (Fin 2)) := {q | (q, (0 : ℝ)) ∈ wallRegion ch} with hU
    have hfc : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ f U :=
      contMDiff_fst.comp_contMDiffOn (contMDiffOn_wallAt hch' (Γ := fun q => (q, (0 : ℝ)))
        (contDiff_id.prodMk contDiff_const).contDiffOn fun q hq => hq)
    have hgU : endTimes b ρ₁ ⊆ (fun t => (γ t).1) ⁻¹' U := fun t ht => wallCoord_mem (hsrc t ht)
    have hσf : ∀ t ∈ endTimes b ρ₁, σ t = (f ∘ fun t => (γ t).1) t := fun t ht =>
      (congrArg Prod.fst (wallAt_wallCoord (hsrc t ht))).symm
    have hg : HasDerivWithinAt (fun t => (γ t).1) (0 : EuclideanSpace ℝ (Fin 2)) (endTimes b ρ₁)
        (endTime b) := by
      have h1 := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).hasFDerivAt
        |>.comp_hasDerivWithinAt _ (hγd _ hbT)
      have h2 : (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) (v (endTime b)) = 0 := h0
      rw [h2] at h1
      exact h1
    have h1 := mfderivWithin_comp (endTime b) ((hfc _ (hgU hbT)).mdifferentiableWithinAt (by simp))
      hg.differentiableWithinAt.mdifferentiableWithinAt hgU (hT _ hbT).uniqueMDiffWithinAt
    have h2 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) σ (endTimes b ρ₁) (endTime b) =
        mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (f ∘ fun t => (γ t).1) (endTimes b ρ₁) (endTime b) :=
      mfderivWithin_congr hσf (hσf _ hbT)
    have h3 : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) σ (endTimes b ρ₁) (endTime b) (1 : ℝ) = 0 := by
      rw [h2, h1]
      have h4 : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t => (γ t).1)
          (endTimes b ρ₁) (endTime b) (1 : ℝ) = (0 : EuclideanSpace ℝ (Fin 2)) := by
        rw [mfderivWithin_eq_fderivWithin]
        exact hg.derivWithin (hT _ hbT)
      show mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) f U (γ (endTime b)).1
        (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun t => (γ t).1)
          (endTimes b ρ₁) (endTime b) (1 : ℝ)) = 0
      rw [h4]
      exact map_zero _
    set u : EuclideanSpace ℝ (Fin 2) × ℝ := curveVelocity (e j₀) (Icc 0 1) (endTime b) with hu
    have hu1 : u.1 = 0 := by
      have h4 := mfderiv_comp_mfderivWithin (endTime b) (g := Prod.fst) (mdifferentiableAt_fst
        (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (x := (e j₀ (endTime b)).proj))
        ((hF.1.mono (inter_subset_left : endTimes b ρ₁ ⊆ Icc 0 1) _ hbT).mdifferentiableWithinAt
          (by simp)) (hT _ hbT).uniqueMDiffWithinAt
      rw [mfderiv_fst] at h4
      have h5 : u = curveVelocity (e j₀) (endTimes b ρ₁) (endTime b) :=
        (curveVelocity_endTimes (e j₀) hbT).symm
      rw [h5]
      exact (congr($h4 (1 : ℝ))).symm.trans h3
    obtain ⟨r, hr, hfr⟩ := hp.2.2.2.2.2.1 (j₀, b) hx
    have h4 : LinearIndependent ℝ ![u, endFraming e (j₀, b)] := hF.2.2 _ hb
    rw [hfr] at h4
    exact hr.ne' (LinearIndependent.pair_iff.1 h4 r (-u.2) (Prod.ext (by simp [hu1])
      (by simp [mul_comm]))).1
  set β := endSign b * (v (endTime b)).1 1 with hβ
  have hD : 0 < endSign b * ((v (endTime b)).1 0 + β * (v (endTime b)).1 1) := by
    have h1 : endSign b * endSign b = 1 := by cases b <;> norm_num [endSign, endTime]
    have h2 : endSign b * ((v (endTime b)).1 0 + β * (v (endTime b)).1 1) =
        endSign b * (v (endTime b)).1 0 + (v (endTime b)).1 1 * (v (endTime b)).1 1 := by
      linear_combination (v (endTime b)).1 1 * (v (endTime b)).1 1 * h1
    rw [h2]
    by_cases h3 : (v (endTime b)).1 1 = 0
    · have h4 : (v (endTime b)).1 0 ≠ 0 := fun h4 => hv1 (by
        ext i
        fin_cases i
        exacts [h4, h3])
      rw [h3, mul_zero, add_zero]
      exact lt_of_le_of_ne hv0 (mul_ne_zero (endSign_ne_zero b) h4).symm
    · exact add_pos_of_nonneg_of_pos hv0 (mul_self_pos.2 h3)
  have hvc : ContinuousOn (fun t => endSign b * ((v t).1 0 + β * (v t).1 1)) (endTimes b ρ₁) := by
    have h1 : ContinuousOn v (endTimes b ρ₁) := hγc.continuousOn_derivWithin hT (by simp)
    fun_prop
  obtain ⟨δ', hδ', hδt'⟩ := Metric.mem_nhdsWithin_iff.1 (hvc _ hbT (lt_mem_nhds hD))
  have hρ0 : 0 < min δ' ρ₁ := lt_min hδ' hρ₁0
  have hsub : endTimes b (min δ' ρ₁ / 2) ⊆ endTimes b ρ₁ := fun t ht =>
    ⟨ht.1, lt_trans ht.2 ((half_lt_self hρ0).trans_le (min_le_right _ _))⟩
  refine ⟨β, min δ' ρ₁ / 2, fun t => (v t).1 0 + β * (v t).1 1, half_pos hρ0,
    ((half_lt_self hρ0).trans_le (min_le_right _ _)).trans hρ₁η, fun t ht => hsrc t (hsub ht),
    hγc.mono hsub, fun t ht => ⟨(hlin β (hγd t (hsub ht))).mono hsub, hδt' ⟨?_, hsub ht⟩⟩⟩
  rw [Metric.mem_ball, Real.dist_eq, ← depth_eq_abs ht.1]
  exact lt_trans ht.2 ((half_lt_self hρ0).trans_le (min_le_left _ _))

/-- A function that increases from an end on is larger than at the end. -/
theorem lt_of_depth_pos {f d : ℝ → ℝ} (hρ : ρ ≤ 1)
    (hf : ∀ t ∈ endTimes b ρ, HasDerivWithinAt f (d t) (endTimes b ρ) t ∧ 0 < endSign b * d t)
    {t : ℝ} (ht : t ∈ endTimes b ρ) (h : 0 < depth b t) : f (endTime b) < f t := by
  have hb : endTime b ∈ endTimes b ρ :=
    ⟨endTime_mem_Icc b, by
      show depth b (endTime b) < ρ
      rw [depth_endTime]
      exact h.trans ht.2⟩
  have h1 := strictMonoOn_endSign_mul hρ hf
  cases b
  · have h2 := h1 hb ht (show (0 : ℝ) < t from h)
    simpa [endSign, endTime] using h2
  · have h2 := h1 ht hb (show t < 1 from sub_pos.1 h)
    norm_num [endSign, endTime] at h2
    exact h2

/-- The distances of a time from both ends add up to `1`. -/
theorem depth_of_ne {b b' : Bool} (h : b ≠ b') (t : ℝ) : depth b t = 1 - depth b' t := by
  cases b <;> cases b' <;> first | exact absurd rfl h | simp [depth]

/-- The web `W'` with the edges `e'` arises from the web `W` with the edges `e` by an isotopy that
changes the edges only near the ends in `Y`, and only over the set `O`. -/
structure IsEndMove (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (s : Fin nE → Bool → Fin n) (O : Set (S × ℝ)) (Y : Set (Fin nE × Bool))
    (W : FramedWeb (𝓡∂ 2) S n) (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (W' : FramedWeb (𝓡∂ 2) S n) (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) :
    Prop where
  /-- The changed edges draw the changed web. -/
  isDrawing : IsDrawing W' c e' s
  /-- The webs are isotopic. -/
  isotopic : W.Isotopic W'
  /-- The edges are changed only near the given ends. -/
  eq_of_depth : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (∀ b, (j, b) ∈ Y → 1 / 2 ≤ depth b t) → e' j t = e j t
  /-- The vertices are not changed. -/
  vertices_eq : W'.vertices = W.vertices
  /-- The framed points are changed only over the given set. -/
  frames_eq : W'.frames \ pairsOver O = W.frames \ pairsOver O

namespace IsEndMove

variable {s : Fin nE → Bool → Fin n} {Y Y' : Set (Fin nE × Bool)} {W W' W'' : FramedWeb (𝓡∂ 2) S n}
  {e' e'' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- Nothing is changed. -/
theorem refl (hW : IsDrawing W c e s) : IsEndMove c s O Y W e W e :=
  ⟨hW, .refl _, fun _ _ _ _ => rfl, rfl, rfl⟩

/-- One change after another. -/
theorem trans (h : IsEndMove c s O Y W e W' e') (h' : IsEndMove c s O Y W' e' W'' e'') :
    IsEndMove c s O Y W e W'' e'' :=
  ⟨h'.isDrawing, .trans _ _ _ h.isotopic h'.isotopic, fun j t ht h1 =>
    (h'.eq_of_depth j t ht h1).trans (h.eq_of_depth j t ht h1), h'.vertices_eq.trans h.vertices_eq,
    h'.frames_eq.trans h.frames_eq⟩

/-- More ends may be changed. -/
theorem mono (h : IsEndMove c s O Y W e W' e') (hY : Y ⊆ Y') : IsEndMove c s O Y' W e W' e' :=
  ⟨h.isDrawing, h.isotopic, fun j t ht h1 => h.eq_of_depth j t ht fun b hb => h1 b (hY hb),
    h.vertices_eq, h.frames_eq⟩

/-- The change of one edge near one end. -/
theorem of_update {g : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hW' : IsDrawing W' c (update e j₀ g) s) (h : W.Isotopic W')
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, 1 / 2 ≤ depth b t → g t = e j₀ t) (hv : W'.vertices = W.vertices)
    (hf : W'.frames \ pairsOver O = W.frames \ pairsOver O) :
    IsEndMove c s O {(j₀, b)} W e W' (update e j₀ g) := by
  refine ⟨hW', h, fun j t ht h1 => ?_, hv, hf⟩
  rcases eq_or_ne j j₀ with rfl | hj
  · rw [update_self]
    exact hg t ht (h1 b rfl)
  · rw [update_of_ne hj]

/-- The other ends stay. -/
theorem endFrame_eq (h : IsEndMove c s O Y W e W' e') {y : Fin nE × Bool} (hy : y ∉ Y) :
    endFrame e' y = endFrame e y := by
  refine h.eq_of_depth y.1 (endTime y.2) (endTime_mem_Icc _) fun b hb => ?_
  have h1 : b ≠ y.2 := by
    rintro rfl
    exact hy hb
  rw [depth_of_ne h1, depth_endTime]
  norm_num

end IsEndMove

/-- In the chart `ch` the edge `F` is near its end `b` the line with the second coordinate `y` and
the height `h`, with upward framing: at the times within `ρ` of the end its first coordinate is
`x`. -/
structure IsLineEnd (ch : OpenPartialHomeomorph S (EuclideanHalfSpace 2))
    (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (b : Bool) (y h ρ : ℝ) (x : ℝ → ℝ) :
    Prop where
  /-- There are such times. -/
  pos : 0 < ρ
  /-- They are near the end. -/
  lt_half : ρ < 1 / 2
  /-- The first coordinate is smooth. -/
  contDiffOn : ContDiffOn ℝ ∞ x (endTimes b ρ)
  /-- The end is on the wall. -/
  zero : x (endTime b) = 0
  /-- The edge leaves the wall. -/
  deriv_pos : ∀ t ∈ endTimes b ρ, 0 < endSign b * derivWithin x (endTimes b ρ) t
  /-- The line is in the chart. -/
  mem : ∀ t ∈ endTimes b ρ, ((!₂[x t, y], h) : ModelVec) ∈ wallRegion ch
  /-- The edge is the line. -/
  eq_upAt : ∀ t ∈ endTimes b ρ, F t = upAt (wallAt ch (!₂[x t, y], h))

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The end of an edge that is straight there. -/
theorem IsLineEnd.endFrame_eq {y h : ℝ} {x : ℝ → ℝ} (hl : IsLineEnd ch (e j₀) b y h ρ x) :
    endFrame e (j₀, b) = upAt (wallAt ch (!₂[0, y], h)) := by
  have h1 := hl.eq_upAt (endTime b) ⟨endTime_mem_Icc b, by
    show depth b (endTime b) < ρ
    rw [depth_endTime]
    exact hl.pos⟩
  rwa [hl.zero] at h1

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- An edge that is straight at an end and has the coordinates of a point of a wall there ends at
this point. -/
theorem IsLineEnd.endFrame_proj {z : S × ℝ} {x : ℝ → ℝ}
    (hl : IsLineEnd ch (e j₀) b ((ch z.1).1 1) z.2 ρ x) (hz : z.1 ∈ (𝓡∂ 2).boundary S)
    (hzs : z.1 ∈ ch.source) : (endFrame e (j₀, b)).proj = z := by
  have h1 : ((!₂[0, (ch z.1).1 1], z.2) : ModelVec) = wallCoord ch z := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i
    exacts [((Surface.mem_boundary_iff_chart ch hzs).1 hz).symm, rfl]
  rw [hl.endFrame_eq, h1]
  exact wallAt_wallCoord hzs

/-- Changes near another end keep an end straight. -/
theorem IsLineEnd.of_isEndMove {s : Fin nE → Bool → Fin n} {W W' : FramedWeb (𝓡∂ 2) S n}
    {e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {y h : ℝ} {x : ℝ → ℝ}
    {z z' : Fin nE × Bool} (hl : IsLineEnd ch (e z.1) z.2 y h ρ x)
    (hW : IsEndMove c s O {z'} W e W' e') (hz : z ≠ z') :
    IsLineEnd ch (e' z.1) z.2 y h ρ x := by
  refine { hl with eq_upAt := fun t ht => ?_ }
  rw [hW.eq_of_depth z.1 t ht.1 fun b hb => ?_, hl.eq_upAt t ht]
  have h1 : b ≠ z.2 := by
    rintro rfl
    exact hz hb
  have h2 : depth z.2 t < 1 / 2 := ht.2.trans hl.lt_half
  rw [depth_of_ne h1]
  linarith

section

variable [T2Space S] {s : Fin nE → Bool → Fin n} {W : FramedWeb (𝓡∂ 2) S n}

/-- **Straightening an end on a wall.** -/
theorem exists_isEndMove_straight (hch : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch ch.source)
    (hch' : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch.symm ch.target) (hW : IsDrawing W c e s)
    (hx : (endFrame e (j₀, b)).proj.1 ∈ (𝓡∂ 2).boundary S)
    (hxs : (endFrame e (j₀, b)).proj.1 ∈ ch.source) (hO : IsOpen O)
    (hxO : (endFrame e (j₀, b)).proj ∈ O) :
    ∃ (ρ : ℝ) (x : ℝ → ℝ) (W' : FramedWeb (𝓡∂ 2) S n)
      (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsEndMove c s O {(j₀, b)} W e W' e' ∧
        IsLineEnd ch (e' j₀) b ((ch (endFrame e (j₀, b)).proj.1).1 1)
          (endFrame e (j₀, b)).proj.2 ρ x := by
  obtain ⟨ρ₀, g₁, W₁, hρ₀, hρ₀η, hW₁, hiso₁, hproj, hup, hout₁, hv₁, hfr₁⟩ :=
    exists_isotopic_upward hW hx (η := 1 / 2) (by norm_num) (by norm_num) hO hxO
  have hend : (endFrame (update e j₀ g₁) (j₀, b)).proj = (endFrame e (j₀, b)).proj := by
    simp only [endFrame, update_self]
    exact hproj _ (endTime_mem_Icc b)
  obtain ⟨β, ρ, d, hρ, hρρ₀, hsrc, hγ, hd⟩ := exists_slope_wallCoord hch hch' hW₁.1
    (by rw [hend]; exact hx) (by rw [hend]; exact hxs) hρ₀ (by linarith)
  rw [update_self] at hsrc hγ hd
  set γ : ℝ → ModelVec := fun t => wallCoord ch (g₁ t).proj with hγdef
  have hγb : γ (endTime b) = wallCoord ch (endFrame e (j₀, b)).proj := by
    rw [← hend]
    simp only [endFrame, update_self, hγdef]
  set y₀ := (γ (endTime b)).1 1 with hy₀
  set h₀ := (γ (endTime b)).2 with hh₀
  set γ' : ℝ → ModelVec := fun t => (!₂[(γ t).1 0 + β * ((γ t).1 1 - y₀), y₀], h₀) with hγ'
  have hγb0 : (γ (endTime b)).1 0 = 0 := by
    rw [hγb]
    exact (Surface.mem_boundary_iff_chart ch hxs).1 hx
  have hγγ' : γ' (endTime b) = γ (endTime b) := by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i
    · simp [hγ', hγb0, hy₀]
    · rfl
  have hb : endTime b ∈ endTimes b ρ :=
    ⟨endTime_mem_Icc b, by show depth b (endTime b) < ρ; rw [depth_endTime]; exact hρ⟩
  have hx1 : ∀ t, (γ' t).1 0 = (γ t).1 0 + β * (γ t).1 1 - β * y₀ := fun t => by
    show (γ t).1 0 + β * ((γ t).1 1 - y₀) = _
    ring
  have hγ'c : ContDiffOn ℝ ∞ γ' (endTimes b ρ) := by
    refine (contDiffOn_euclidean.2 fun i => ?_).prodMk contDiffOn_const
    have h1 := contDiffOn_euclidean.1 hγ.fst
    fin_cases i
    · exact (h1 0).add (contDiffOn_const.mul ((h1 1).sub contDiffOn_const))
    · exact contDiffOn_const
  have hpos : ∀ t ∈ endTimes b ρ, 0 < depth b t → 0 < (γ t).1 0 ∧ 0 < (γ' t).1 0 := by
    intro t ht h0
    constructor
    · refine lt_of_le_of_ne (ch (g₁ t).proj.1).2 fun h1 => ?_
      have h2 : (g₁ t).proj.1 ∈ (𝓡∂ 2).boundary S :=
        (Surface.mem_boundary_iff_chart ch (hsrc t ht)).2 h1.symm
      rw [hproj t ht.1] at h2
      exact Set.disjoint_left.1 ((𝓡∂ 2).disjoint_interior_boundary (M := S))
        ((hW.1.2.1 j₀).2 t (mem_Ioo_of_mem_endTimes (by linarith) ht h0)) h2
    · have h1 := lt_of_depth_pos (by linarith) hd ht h0
      beta_reduce at h1
      change (γ (endTime b)).1 0 + β * y₀ < (γ t).1 0 + β * (γ t).1 1 at h1
      rw [hx1]
      linarith
  obtain ⟨R, g, W', hR, hRρ, hW', hiso', hg, hg', hv, hfr⟩ := exists_isotopic_slide hch hch' hW₁
    hρ (by linarith) hO hγ hγ'c (fun t ht => wallCoord_mem (hsrc t ht)) (fun t ht => by
      rw [update_self, wallAt_wallCoord (hsrc t ht), hproj t ht.1]
      exact hup t ⟨ht.1, lt_trans ht.2 hρρ₀⟩) hpos ⟨hγb0, by rw [hγγ', hγb0]⟩ hd (fun t ht => by
      rw [hx1]
      show _ + β * y₀ = _
      ring) (fun w hw => by
      rw [hγγ', sub_self, smul_zero, add_zero, hγb, wallAt_wallCoord hxs]
      exact ⟨wallCoord_mem hxs, hxO⟩) fun w hw y hy hyb hc => by
      rw [hγγ', sub_self, smul_zero, add_zero, hγb] at hc ⊢
      rw [wallAt_wallCoord hxs, ← hend] at hc
      intro hh
      refine hy (hW₁.1.2.2.2.2.2.2.1 y (j₀, b) hyb (by rw [hend]; exact hx) hc (hh.trans ?_))
      rw [hend]
      rfl
  have hsub : endTimes b R ⊆ endTimes b ρ := fun t ht => ⟨ht.1, lt_trans ht.2 hRρ⟩
  rw [update_idem] at hW'
  have hy₀' : (ch (endFrame e (j₀, b)).proj.1).1 1 = y₀ := by
    rw [hy₀, hγb]
    rfl
  have hh₀' : (endFrame e (j₀, b)).proj.2 = h₀ := by
    rw [hh₀, hγb]
    rfl
  rw [hy₀', hh₀']
  refine ⟨R, fun t => (γ' t).1 0, W', update e j₀ g, .of_update hW' (.trans _ _ _ hiso₁ hiso')
    (fun t ht h1 => ?_) (hv.trans hv₁) (hfr.trans hfr₁), hR, by linarith,
    (contDiffOn_euclidean.1 hγ'c.fst 0).mono hsub, by rw [hγγ', hγb0], fun t ht => ?_,
    fun t ht => (hg t ht).1, fun t ht => ?_⟩
  · rw [hg' t ht (by linarith), update_self, hout₁ t ht h1]
  · have h1 : HasDerivWithinAt (fun t => (γ' t).1 0) (d t) (endTimes b R) t := by
      simp only [hx1]
      exact ((hd t (hsub ht)).1.mono hsub).sub_const _
    rw [h1.derivWithin (uniqueDiffOn_endTimes (by linarith) t ht)]
    exact (hd t (hsub ht)).2
  · rw [update_self]
    exact (hg t ht).2

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- The points of a straight piece of the wall in a chart lie on one wall. -/
theorem connectedComponentIn_wallAt {y y' : ℝ}
    (hK : ∀ r ∈ uIcc y y', (𝓡∂ 2).symm !₂[0, r] ∈ ch.target) (k k' : ℝ) :
    connectedComponentIn ((𝓡∂ 2).boundary S) (wallAt ch (!₂[0, y'], k')).1 =
      connectedComponentIn ((𝓡∂ 2).boundary S) (wallAt ch (!₂[0, y], k)).1 := by
  set σ : ℝ → S := fun r => ch.symm ((𝓡∂ 2).symm !₂[0, r]) with hσ
  have h1 : IsPreconnected (σ '' uIcc y y') := by
    refine (isPreconnected_uIcc).image σ (ch.continuousOn_symm.comp (f := fun r : ℝ =>
      (𝓡∂ 2).symm !₂[0, r]) (Continuous.continuousOn ?_) hK)
    refine (𝓡∂ 2).continuous_symm.comp ?_
    fun_prop
  have h2 : σ '' uIcc y y' ⊆ (𝓡∂ 2).boundary S := by
    rintro _ ⟨r, hr, rfl⟩
    exact (wallAt_mem_boundary_iff (q := (!₂[0, r], k)) ⟨le_rfl, hK r hr⟩).2 rfl
  exact (connectedComponentIn_eq (h1.subset_connectedComponentIn (mem_image_of_mem σ left_mem_uIcc)
    h2 (mem_image_of_mem σ right_mem_uIcc))).symm

/-- **Moving a straight end along the wall and in height.** -/
theorem IsLineEnd.exists_isEndMove (hch : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch ch.source)
    (hch' : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch.symm ch.target) (hW : IsDrawing W c e s) {y k : ℝ}
    {x : ℝ → ℝ} (h : IsLineEnd ch (e j₀) b y k ρ x) (hO : IsOpen O)
    (hbO : Prod.fst ⁻¹' (𝓡∂ 2).boundary S ⊆ O) {y' k' : ℝ}
    (hK : ∀ r ∈ uIcc y y', (𝓡∂ 2).symm !₂[0, r] ∈ ch.target)
    (hheight : ∀ z, z ≠ (j₀, b) → (endFrame e z).proj.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e z).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e (j₀, b)).proj.1 →
      (endFrame e z).proj.2 ∉ uIcc k k') :
    ∃ (ρ' : ℝ) (W' : FramedWeb (𝓡∂ 2) S n)
      (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsEndMove c s O {(j₀, b)} W e W' e' ∧ IsLineEnd ch (e' j₀) b y' k' ρ' x := by
  have hb : endTime b ∈ endTimes b ρ :=
    ⟨endTime_mem_Icc b, by show depth b (endTime b) < ρ; rw [depth_endTime]; exact h.pos⟩
  have hρ1 : ρ < 1 := h.lt_half.trans (by norm_num)
  have hseg : ∀ w : ℝ, ((!₂[x (endTime b), y], k) : ModelVec) +
      w • (((!₂[x (endTime b), y'], k') : ModelVec) - (!₂[x (endTime b), y], k)) =
      (!₂[0, y + w • (y' - y)], k + w • (k' - k)) := fun w => by
    refine Prod.ext ?_ rfl
    ext i
    fin_cases i <;> simp [h.zero]
  have hr : ∀ w ∈ Icc (0 : ℝ) 1, y + w • (y' - y) ∈ uIcc y y' := fun w hw =>
    (convex_uIcc y y').add_smul_sub_mem left_mem_uIcc right_mem_uIcc hw
  have hc : ∀ y : ℝ, ∀ k : ℝ, ContDiffOn ℝ ∞ (fun t => ((!₂[x t, y], k) : ModelVec))
      (endTimes b ρ) := fun y k => by
    refine (contDiffOn_euclidean.2 fun i => ?_).prodMk contDiffOn_const
    fin_cases i
    exacts [h.contDiffOn, contDiffOn_const]
  have hd : ∀ t ∈ endTimes b ρ, HasDerivWithinAt x (derivWithin x (endTimes b ρ) t)
      (endTimes b ρ) t ∧ 0 < endSign b * derivWithin x (endTimes b ρ) t := fun t ht =>
    ⟨(h.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt, h.deriv_pos t ht⟩
  have key := exists_isotopic_slide hch hch' hW (β := 0) (d := derivWithin x (endTimes b ρ)) h.pos
    hρ1 hO (hc y k) (hc y' k') h.mem h.eq_upAt (fun t ht h0 => ?_) ⟨h.zero, h.zero⟩
    (fun t ht => ?_) (fun t ht => ?_) (fun w hw => ?_) fun w hw z hz hzb hc => ?_
  · obtain ⟨R, g, W', hR, hRρ, hW', hiso', hg, hg', hv, hfr⟩ := key
    have hsub : endTimes b R ⊆ endTimes b ρ := fun t ht => ⟨ht.1, lt_trans ht.2 hRρ⟩
    refine ⟨R, W', update e j₀ g, .of_update hW' hiso' (fun t ht h1 => hg' t ht
      (h.lt_half.le.trans h1)) hv hfr, hR, hRρ.trans h.lt_half, h.contDiffOn.mono hsub, h.zero,
      fun t ht => ?_, fun t ht => (hg t ht).1, fun t ht => ?_⟩
    · rw [((hd t (hsub ht)).1.mono hsub).derivWithin
        (uniqueDiffOn_endTimes (hRρ.trans hρ1).le t ht)]
      exact (hd t (hsub ht)).2
    · rw [update_self]
      exact (hg t ht).2
  · have h1 := lt_of_depth_pos hρ1.le hd ht h0
    rw [h.zero] at h1
    exact ⟨h1, h1⟩
  · simpa using hd t ht
  · simp
  · rw [hseg]
    have h1 : ((!₂[0, y + w • (y' - y)], k + w • (k' - k)) : ModelVec) ∈ wallRegion ch :=
      ⟨le_rfl, hK _ (hr w hw)⟩
    exact ⟨h1, hbO ((wallAt_mem_boundary_iff h1).2 rfl)⟩
  · rw [hseg] at hc ⊢
    intro hh
    refine hheight z hz hzb (hc.trans ?_) ?_
    · rw [h.endFrame_eq]
      exact connectedComponentIn_wallAt (fun r hr' => hK r
        (uIcc_subset_uIcc left_mem_uIcc (hr w hw) hr')) _ _
    · rw [hh]
      exact (convex_uIcc k k').add_smul_sub_mem left_mem_uIcc right_mem_uIcc hw

/-- **Moving an end on a wall.**  The end is moved in one chart to the place `y'` and the height
`k'`, and it is straight there. -/
theorem exists_isEndMove_isLineEnd (hch : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch ch.source)
    (hch' : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ ch.symm ch.target) (hW : IsDrawing W c e s)
    (hx : (endFrame e (j₀, b)).proj.1 ∈ (𝓡∂ 2).boundary S)
    (hxs : (endFrame e (j₀, b)).proj.1 ∈ ch.source) (hO : IsOpen O)
    (hbO : Prod.fst ⁻¹' (𝓡∂ 2).boundary S ⊆ O) {y' k' : ℝ}
    (hK : ∀ r ∈ uIcc ((ch (endFrame e (j₀, b)).proj.1).1 1) y', (𝓡∂ 2).symm !₂[0, r] ∈ ch.target)
    (hheight : ∀ z, z ≠ (j₀, b) → (endFrame e z).proj.1 ∈ (𝓡∂ 2).boundary S →
      connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e z).proj.1 =
        connectedComponentIn ((𝓡∂ 2).boundary S) (endFrame e (j₀, b)).proj.1 →
      (endFrame e z).proj.2 ∉ uIcc (endFrame e (j₀, b)).proj.2 k') :
    ∃ (ρ : ℝ) (x : ℝ → ℝ) (W' : FramedWeb (𝓡∂ 2) S n)
      (e' : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)),
      IsEndMove c s O {(j₀, b)} W e W' e' ∧ IsLineEnd ch (e' j₀) b y' k' ρ x := by
  obtain ⟨ρ, x, W₁, e₁, h₁, hl⟩ := exists_isEndMove_straight hch hch' hW hx hxs hO (hbO hx)
  have hend : (endFrame e₁ (j₀, b)).proj = (endFrame e (j₀, b)).proj := hl.endFrame_proj hx hxs
  have key := hl.exists_isEndMove hch hch' h₁.isDrawing hO hbO hK (k' := k')
    fun z hz hzb hc => ?_
  · obtain ⟨ρ', W', e', h', hl'⟩ := key
    exact ⟨ρ', x, W', e', h₁.trans h', hl'⟩
  · rw [hend, h₁.endFrame_eq hz] at hc
    rw [h₁.endFrame_eq hz] at hzb ⊢
    exact hheight z hz hzb hc

end

end FurtherTheorems.SLnInjective
