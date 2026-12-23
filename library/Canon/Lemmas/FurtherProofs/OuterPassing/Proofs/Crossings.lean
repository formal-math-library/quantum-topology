/-
The crossings of two drawings of one link, matched along their free arcs.
-/
import Canon.Lemmas.FloerLinks.SameLink.CrossParam
import Canon.Lemmas.FloerLinks.TraceMatching.Proofs.Unique
import Canon.Lemmas.FoamCategories.Lasagna.DrawingCode.Match

/-!
# Crossings of two drawings of one link

A crossing segment without its crossing point is free.  Between two drawings of one link the
placement of the one followed by the inverse placement of the other takes the crossing points to
crossing points and the free arc at which the over segment of a crossing starts to the free arc at
which the over segment of the image starts.  So a comparison renumbers the crossings as the
crossing points say.

## Main results

* `FloerLinks.OuterPassing.mem_freeSupport_of_mem_segment`: crossing segments are free off
  their crossing points.
* `FloerLinks.OuterPassing.exists_crossPoint_joinedIn_tail`: the matched crossing.
* `FloerLinks.OuterPassing.isCrossPoint_of_follows`: **a comparison renumbers as the points
  say.**
-/

open Set Filter Topology GlFoam FoamCat
open FloerLinks.SameLink FloerLinks.TraceMatching FloerLinks.LocalMaps
open scoped Manifold

noncomputable section

namespace FloerLinks.OuterPassing

variable {D D' : DrawnDiagram} {n : ℕ}
  {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {k k' : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)}

/-- A crossing segment is free but at its crossing point. -/
theorem mem_freeSupport_of_mem_segment (hD : CrossingsApart D) {c : Fin D.numCrossings}
    {f : Fin D.numEdges} (hf : f = D.overEdge c ∨ f = D.underEdge c) {z : ℝ × ℝ}
    (hz : z ∈ segment ℝ (D.tail f) (D.head f)) (hzc : ¬ Placement.IsCrossPoint D c z) :
    z ∈ freeSupport D :=
  ⟨mem_iUnion.2 ⟨f, hz⟩, fun d hd => by
    obtain rfl := crossing_eq_of_mem hD hf (.inl rfl) hz hd.1
    exact hzc hd⟩

/-- The points before the crossing on the over segment are joined to its tail by free points. -/
theorem joinedIn_tail_point (hD : CrossingsApart D) (c : Fin D.numCrossings) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) (overParam D c)) :
    JoinedIn (freeSupport D) (D.tail (D.overEdge c)) (point D (D.overEdge c) r) := by
  refine JoinedIn.ofLine (f := fun t => point D (D.overEdge c) (t * r))
    (AffineMap.lineMap_continuous.comp (continuous_id.mul continuous_const)).continuousOn
    (by simp) (by simp) ?_
  rintro _ ⟨t, ht, rfl⟩
  have h₁ : t * r ≤ r := mul_le_of_le_one_left hr.1 ht.2
  refine mem_freeSupport_of_mem_segment hD (.inl rfl)
    (mem_segment_iff.2 ⟨t * r, ⟨mul_nonneg ht.1 hr.1,
      (h₁.trans hr.2.le).trans (overParam_mem c).2.le⟩, rfl⟩) fun hc => ?_
  have := Placement.crossPoint_unique hc
    ⟨mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (overParam_mem c), rfl⟩,
      mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (underParam_mem c), (point_overParam c).symm⟩⟩
  exact (h₁.trans_lt hr.2).ne (point_injective _ this)

/-- The point at the parameters is the crossing point. -/
theorem isCrossPoint_overParam (c : Fin D.numCrossings) :
    Placement.IsCrossPoint D c (point D (D.overEdge c) (overParam D c)) :=
  ⟨mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (overParam_mem c), rfl⟩,
    mem_segment_iff.2 ⟨_, Ioo_subset_Icc_self (underParam_mem c), (point_overParam c).symm⟩⟩

/-- Over segments of matched crossings run through one point of the link. -/
theorem overPoint_eq {comp : Fin D.numEdges → Fin n} {u : Fin D.numEdges → ℝ → ℝ}
    {comp' : Fin D'.numEdges → Fin n} {u' : Fin D'.numEdges → ℝ → ℝ}
    (hd : Draws D K k) (H : DrawingCode.IsTracing D K k comp u)
    (H' : DrawingCode.IsTracing D' K k' comp' u') {c : Fin D.numCrossings}
    {d : Fin D'.numCrossings}
    (hcd : k (point D (D.overEdge c) (overParam D c)) =
      k' (point D' (D'.overEdge d) (overParam D' d))) :
    K (comp (D.overEdge c)) (u (D.overEdge c) (overParam D c)) =
      K (comp' (D'.overEdge d)) (u' (D'.overEdge d) (overParam D' d)) := by
  set x := K (comp (D.overEdge c)) (u (D.overEdge c) (overParam D c)) with hxdef
  set y := K (comp (D.underEdge c)) (u (D.underEdge c) (underParam D c))
  set x' := K (comp' (D'.overEdge d)) (u' (D'.overEdge d) (overParam D' d))
  set y' := K (comp' (D'.underEdge d)) (u' (D'.underEdge d) (underParam D' d))
  have hs := Ioo_subset_Icc_self (overParam_mem (D := D) c)
  have hs' := Ioo_subset_Icc_self (underParam_mem (D := D) c)
  have ht := Ioo_subset_Icc_self (overParam_mem (D := D') d)
  have ht' := Ioo_subset_Icc_self (underParam_mem (D := D') d)
  have hyx : y 2 < x 2 := H.over c _ hs _ hs' (point_overParam c)
  have hyx' : y' 2 < x' 2 := H'.over d _ ht _ ht' (point_overParam d)
  have ex : planeProj x = k (point D (D.overEdge c) (overParam D c)) := H.proj _ _ hs
  have ey : planeProj x = planeProj y := by
    rw [ex, point_overParam c]
    exact (H.proj _ _ hs').symm
  have ex' : planeProj x = planeProj x' := ex.trans (hcd.trans (H'.proj _ _ ht).symm)
  have ey' : planeProj x = planeProj y' := by
    rw [ex, hcd, point_overParam d]
    exact (H'.proj _ _ ht').symm
  have hmem : ∀ {i : Fin n} {θ : ℝ}, K i θ ∈ K.carrier := fun {i θ} => mem_iUnion.2 ⟨i, θ, rfl⟩
  have hxy : x ≠ y := fun e => hyx.ne (by rw [e])
  rcases DrawingCode.eq_or_eq_of_double hd.2.1 hmem hmem (z := x') hmem hxy ey ex' with e | e
  · exact e.symm
  exfalso
  rcases DrawingCode.eq_or_eq_of_double hd.2.1 hmem hmem (z := y') hmem hxy ey ey' with e' | e'
  · rw [e, e'] at hyx'
    exact hyx.not_gt hyx'
  · rw [e, e'] at hyx'
    exact lt_irrefl _ hyx'

/-- **The matched crossing.**  The crossing point goes to a crossing point, and the free arc at
which the over segment starts goes to that at which the over segment of the image starts. -/
theorem exists_crossPoint_joinedIn_tail (hd : Draws D K k) (hd' : Draws D' K k')
    (hD : CrossingsApart D) (hD' : CrossingsApart D') (c : Fin D.numCrossings) {p : ℝ × ℝ}
    (hp : Placement.IsCrossPoint D c p) :
    ∃ d, Placement.IsCrossPoint D' d (k.trans k'.symm p) ∧
      JoinedIn (freeSupport D') (k.trans k'.symm (D.tail (D.overEdge c)))
        (D'.tail (D'.overEdge d)) := by
  obtain rfl := Placement.crossPoint_unique hp (isCrossPoint_overParam c)
  obtain ⟨x, hx, y, hy, hxy, ex, ey⟩ := Placement.isDouble_crossPoint hd hp
  obtain ⟨d, hcross⟩ := Placement.exists_crossPoint_of_double hd' hx hy hxy (ex.trans ey.symm)
  rw [ex] at hcross
  refine ⟨d, hcross, ?_⟩
  obtain ⟨comp, u, H⟩ := DrawingCode.exists_isTracing hd
  obtain ⟨comp', u', H'⟩ := DrawingCode.exists_isTracing hd'
  set e := D.overEdge c
  set e' := D'.overEdge d
  set s := overParam D c
  set t := overParam D' d
  have hpt : k.trans k'.symm (point D e s) = point D' e' t :=
    Placement.crossPoint_unique hcross (isCrossPoint_overParam d)
  have hpart := DrawingCode.eventually_partner H H' (overParam_mem c) (overParam_mem d)
    (overPoint_eq hd H H' (by
      rw [← hpt]
      exact (k'.apply_symm_apply _).symm))
  have hne := D'.tail_ne_head e'
  have hclose : ∀ᶠ a in 𝓝 (0 : ℝ), dist (k.trans k'.symm (point D e (s + a))) (point D' e' t) <
      t * dist (D'.tail e') (D'.head e') := by
    have hc : Continuous fun a => k.trans k'.symm (point D e (s + a)) :=
      (k.trans k'.symm).continuous.comp
        (AffineMap.lineMap_continuous.comp (continuous_const.add continuous_id))
    exact hc.continuousAt.eventually_mem (Metric.isOpen_ball.mem_nhds
      (by rw [add_zero, hpt]
          exact Metric.mem_ball_self (mul_pos (overParam_mem d).1 (dist_pos.2 hne))))
  have hrange : ∀ᶠ a in 𝓝 (0 : ℝ), -s < a := Ioi_mem_nhds (neg_lt_zero.2 (overParam_mem c).1)
  obtain ⟨a, ⟨⟨b, hb, hba⟩, hab, has⟩, ha⟩ :=
    ((hpart.and (hclose.and hrange)).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
  have hgb : k.trans k'.symm (point D e (s + a)) = point D' e' (t + b) :=
    (k'.symm_apply_eq).2 hb
  have hb₀ : b < 0 := by
    rcases lt_trichotomy b 0 with h | h | h
    · exact h
    · rw [h, add_zero, ← hpt] at hgb
      have := point_injective e ((k.trans k'.symm).injective hgb)
      linarith [ha]
    · exact absurd hba (mul_neg_of_pos_of_neg h ha).not_ge
  have hbt : -b < t := by
    rw [hgb, point, point, dist_lineMap_lineMap, Real.dist_eq, add_sub_cancel_left] at hab
    have := lt_of_mul_lt_mul_right hab dist_nonneg
    rwa [abs_of_neg hb₀] at this
  have h₁ := (joinedIn_tail_point hD c (r := s + a)
    ⟨by linarith, by linarith [ha]⟩).map (k.trans k'.symm).continuous
  rw [hgb] at h₁
  refine (h₁.mono ?_).trans (joinedIn_tail_point hD' d ⟨by linarith, by linarith⟩).symm
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨w, hw, hwz⟩ := (image_freeSupport_eq hd hd').subset ⟨z, hz, rfl⟩
  show k'.symm (k z) ∈ _
  rwa [← hwz, Homeomorph.symm_apply_apply]

variable {N : ℕ} {L : Canon.Link} {A B : Drawn L}

/-- Free points of one drawing go to free points of the other. -/
theorem image_freeSupport (A B : Drawn L) :
    A.chart.trans B.chart.symm '' freeSupport A.diagram = freeSupport B.diagram := by
  show (B.chart.symm ∘ A.chart) '' _ = _
  rw [image_comp, image_freeSupport_eq A.draws B.draws, ← image_comp,
    Homeomorph.symm_comp_self, image_id]

/-- A plain point is joined to its end by free points of the second drawing. -/
theorem joinedIn_of_follows {ω : PlaneIsotopy} (h : Follows A B ω) {x : ℝ × ℝ}
    (hx : x ∈ plainSupport A.diagram) :
    JoinedIn (freeSupport B.diagram) (A.chart.trans B.chart.symm x) (ω.toFun 1 x) := by
  have := (h x hx).map B.chart.symm.continuous
  rw [Homeomorph.symm_apply_apply, image_freeSupport_eq A.draws B.draws, ← image_comp,
    Homeomorph.symm_comp_self, image_id] at this
  exact this

/-- **A comparison renumbers the crossings as their points say.** -/
theorem isCrossPoint_of_follows {ω : PlaneIsotopy}
    {σ : Fin A.diagram.numCrossings ≃ Fin B.diagram.numCrossings}
    {F : GradedChainMap N A.diagram B.diagram 0} (hF : IsTraceMap ω σ F) (h : Follows A B ω)
    {c : Fin A.diagram.numCrossings} {p : ℝ × ℝ}
    (hp : Placement.IsCrossPoint A.diagram c p) :
    Placement.IsCrossPoint B.diagram (σ c) (A.chart.trans B.chart.symm p) := by
  obtain ⟨d, hd, hj⟩ := exists_crossPoint_joinedIn_tail A.draws B.draws A.apart B.apart c hp
  have hj' := joinedIn_of_follows h (tail_head_mem_plainSupport A.apart (c := c) (.inl rfl)).1
  rw [(hF.corner c).1] at hj'
  have he := eq_of_joinedIn_tail B.apart (not_isPlain (.inl rfl)) (not_isPlain (.inl rfl))
    (hj.symm.trans hj')
  obtain rfl : d = σ c :=
    Sum.inl.inj (B.diagram.crossing_injective (a₁ := .inl d) (a₂ := .inl (σ c)) he)
  exact hd

end FloerLinks.OuterPassing
