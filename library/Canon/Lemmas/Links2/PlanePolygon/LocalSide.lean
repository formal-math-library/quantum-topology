import Canon.Lemmas.Links2.PlanePolygon.JordanBoundary

/-!
# Simple polygons near an inner point of a side

In the coordinate in which a side of a simple polygon is the interval from `0` to `1`, the polygon
is, near an inner point of this side, the upper half-plane, if it lies to the left of the side.
-/

open Set Filter
open scoped Topology

namespace Published2.Polygon.IsSimple

variable {n : ℕ} {p : Polygon ℂ n}

theorem edgePath_eq (p : Polygon ℂ n) (i : Fin n) (t : ℝ) :
    p.edgePath ℝ i t = p i + t * (p (finRotate n i) - p i) := by
  simp [Polygon.edgePath, AffineMap.lineMap_apply]
  ring

/-- Near an inner point of a side the boundary of a simple polygon is a line. -/
theorem eventually_mem_boundary_iff (hp : IsSimple p) (i : Fin n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ w : ℂ in 𝓝 t, p i + w * (p (finRotate n i) - p i) ∈ p.boundary ℝ ↔ w.im = 0 := by
  have hv : p (finRotate n i) - p i ≠ 0 := sub_ne_zero.2 (hp.ne_finRotate i).symm
  have hc : Continuous fun w : ℂ => p i + w * (p (finRotate n i) - p i) := by fun_prop
  have h1 : ∀ᶠ w : ℂ in 𝓝 t, ∀ j, j ≠ i → p i + w * (p (finRotate n i) - p i) ∉ p.edgeSet ℝ j := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j = i
    · exact Eventually.of_forall fun _ h => absurd hj h
    have h2 : IsClosed (p.edgeSet ℝ j) := (isCompact_Icc.image
      (p.edgePath ℝ j).continuous_of_finiteDimensional).isClosed
    have h3 : p i + t * (p (finRotate n i) - p i) ∉ p.edgeSet ℝ j := by
      rintro ⟨u, hu, h⟩
      rw [← edgePath_eq] at h
      rcases hp.eq_or_of_edgePath_eq hu (Ioo_subset_Icc_self ht) h with h | ⟨-, h | h⟩
      exacts [hj h.1, ht.1.ne' h, ht.2.ne h]
    exact (hc.continuousAt.eventually (h2.isOpen_compl.mem_nhds h3)).mono fun w hw _ => hw
  have h2 : ∀ᶠ w : ℂ in 𝓝 t, w.re ∈ Ioo (0 : ℝ) 1 :=
    Complex.continuous_re.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
  filter_upwards [h1, h2] with w h1 h2
  constructor
  · intro h
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain rfl : j = i := by_contra fun h => h1 j h hj
    obtain ⟨u, -, hu⟩ := hj
    have h3 : (u : ℂ) = w := by
      change p.edgePath ℝ j u = _ at hu
      rw [edgePath_eq] at hu
      exact mul_right_cancel₀ hv (add_left_cancel hu)
    rw [← h3, Complex.ofReal_im]
  · intro h
    refine mem_iUnion.2 ⟨i, w.re, Ioo_subset_Icc_self h2, ?_⟩
    change p.edgePath ℝ i w.re = _
    rw [edgePath_eq, show ((w.re : ℝ) : ℂ) = w from Complex.ext (by simp) (by simp [h])]

/-- Near an inner point of a side the points on its left are all inside or all outside. -/
theorem eventually_mem_inside_or (hp : IsSimple p) (i : Fin n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (σ : ℝ) :
    (∀ᶠ w : ℂ in 𝓝 t, 0 < σ * w.im →
      p i + w * (p (finRotate n i) - p i) ∈ Jordan.inside (p.boundary ℝ)) ∨
    ∀ᶠ w : ℂ in 𝓝 t, 0 < σ * w.im →
      p i + w * (p (finRotate n i) - p i) ∈ Jordan.outside (p.boundary ℝ) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff_ball.1 (hp.eventually_mem_boundary_iff i ht)
  have hc : Continuous fun w : ℂ => p i + w * (p (finRotate n i) - p i) := by fun_prop
  have hS : IsPreconnected ((fun w : ℂ => p i + w * (p (finRotate n i) - p i)) ''
      (Metric.ball (t : ℂ) r ∩ {w | 0 < σ * w.im})) := by
    refine IsPreconnected.image ?_ _ hc.continuousOn
    refine ((convex_ball _ _).inter ?_).isPreconnected
    exact (convex_Ioi (0 : ℝ)).is_linear_preimage (f := fun w : ℂ => σ * w.im)
      ⟨fun x y => by simp [mul_add], fun c x => by simp; ring⟩
  have hd : (fun w : ℂ => p i + w * (p (finRotate n i) - p i)) ''
      (Metric.ball (t : ℂ) r ∩ {w | 0 < σ * w.im}) ⊆ (p.boundary ℝ)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩ h'
    have h1 := hw.2
    rw [mem_ofPred_eq, (h w hw.1).1 h', mul_zero] at h1
    exact h1.false
  rcases (Metric.ball (t : ℂ) r ∩ {w | 0 < σ * w.im}).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
  · refine .inl ?_
    filter_upwards [Metric.ball_mem_nhds _ hr] with w hw hσ
    exact (eq_empty_iff_forall_notMem.1 h0 w ⟨hw, hσ⟩).elim
  have ha' := mem_image_of_mem (fun w : ℂ => p i + w * (p (finRotate n i) - p i)) ha
  have hS' := hS.subset_connectedComponentIn ha' hd
  refine (Jordan.mem_inside_or_mem_outside (hd ha')).imp (fun h1 => ?_) fun h1 => ?_
  · filter_upwards [Metric.ball_mem_nhds _ hr] with w hw hσ
    exact Jordan.connectedComponentIn_subset_inside h1 (hS' (mem_image_of_mem _ ⟨hw, hσ⟩))
  · filter_upwards [Metric.ball_mem_nhds _ hr] with w hw hσ
    exact Jordan.connectedComponentIn_subset_outside h1 (hS' (mem_image_of_mem _ ⟨hw, hσ⟩))

/-- If a simple polygon lies to the left of the midpoint of a side, it lies to the left of all inner
points of the side. -/
theorem eventually_mem_inside (hp : IsSimple p) (i : Fin n)
    (hl : ∀ᶠ ε : ℝ in 𝓝[>] 0, p i + (1 / 2 + ε * Complex.I) * (p (finRotate n i) - p i) ∈
      Jordan.inside (p.boundary ℝ)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ w : ℂ in 𝓝 t, 0 < w.im →
      p i + w * (p (finRotate n i) - p i) ∈ Jordan.inside (p.boundary ℝ) := by
  let A : Set ℝ := {t | ∀ᶠ w : ℂ in 𝓝 t, 0 < w.im →
    p i + w * (p (finRotate n i) - p i) ∈ Jordan.inside (p.boundary ℝ)}
  let B : Set ℝ := {t | ∀ᶠ w : ℂ in 𝓝 t, 0 < w.im →
    p i + w * (p (finRotate n i) - p i) ∈ Jordan.outside (p.boundary ℝ)}
  have hA : IsOpen A := isOpen_iff_mem_nhds.2 fun t ht =>
    Complex.continuous_ofReal.continuousAt.eventually (eventually_eventually_nhds.2 ht)
  have hB : IsOpen B := isOpen_iff_mem_nhds.2 fun t ht =>
    Complex.continuous_ofReal.continuousAt.eventually (eventually_eventually_nhds.2 ht)
  have hAB : Ioo (0 : ℝ) 1 ⊆ A ∪ B := fun t ht =>
    (hp.eventually_mem_inside_or i ht 1).imp (fun h => h.mono fun w hw hi => hw (by rwa [one_mul]))
      fun h => h.mono fun w hw hi => hw (by rwa [one_mul])
  have hg (t : ℝ) : Tendsto (fun ε : ℝ => (t + ε * Complex.I : ℂ)) (𝓝[>] 0) (𝓝 t) := by
    have h : Continuous fun ε : ℝ => (t + ε * Complex.I : ℂ) := by fun_prop
    exact (h.tendsto' 0 t (by simp)).mono_left nhdsWithin_le_nhds
  have hpos (t : ℝ) {ε : ℝ} (hε : ε ∈ Ioi (0 : ℝ)) : 0 < (t + ε * Complex.I : ℂ).im := by
    simpa using hε
  have hhalf : (1 / 2 : ℝ) ∈ A := by
    refine (hAB ⟨by norm_num, by norm_num⟩).resolve_right fun h => ?_
    obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := ((hl.and ((hg _).eventually h)).and self_mem_nhdsWithin).exists
    have h3 := h2 (hpos _ hε)
    push_cast at h3
    exact (Jordan.disjoint_inside_outside _).le_bot ⟨h1, h3⟩
  refine isPreconnected_Ioo.subset_left_of_subset_union hA hB ?_ hAB ⟨1 / 2, ⟨by norm_num,
    by norm_num⟩, hhalf⟩ ht
  refine disjoint_left.2 fun t h1 h2 => ?_
  obtain ⟨ε, ⟨h3, h4⟩, hε⟩ := (((hg t).eventually (h1.and h2)).and self_mem_nhdsWithin).exists
  exact (Jordan.disjoint_inside_outside _).le_bot ⟨h3 (hpos _ hε), h4 (hpos _ hε)⟩

/-- Near an inner point of a side, in the coordinate in which the side is the interval from `0` to
`1`, the points inside a simple polygon on the left of this side are the upper half-plane. -/
theorem eventually_mem_inside_iff (hp : IsSimple p) (i : Fin n)
    (hl : ∀ᶠ ε : ℝ in 𝓝[>] 0, p i + (1 / 2 + ε * Complex.I) * (p (finRotate n i) - p i) ∈
      Jordan.inside (p.boundary ℝ)) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ w : ℂ in 𝓝 t,
      p i + w * (p (finRotate n i) - p i) ∈ Jordan.inside (p.boundary ℝ) ↔ 0 < w.im := by
  have h1 := hp.eventually_mem_inside i hl ht
  have h2 := hp.eventually_mem_boundary_iff i ht
  have h3 : ∀ᶠ w : ℂ in 𝓝 t, 0 < -1 * w.im →
      p i + w * (p (finRotate n i) - p i) ∈ Jordan.outside (p.boundary ℝ) := by
    refine (hp.eventually_mem_inside_or i ht (-1)).resolve_left fun h => ?_
    have hv : p (finRotate n i) - p i ≠ 0 := sub_ne_zero.2 (hp.ne_finRotate i).symm
    have hmem : p i + t * (p (finRotate n i) - p i) ∈ p.boundary ℝ :=
      h2.self_of_nhds.2 (Complex.ofReal_im t)
    rw [← hp.isJordanCurve_boundary.frontier_outside] at hmem
    have hc : Tendsto (fun z : ℂ => (z - p i) / (p (finRotate n i) - p i))
        (𝓝 (p i + t * (p (finRotate n i) - p i))) (𝓝 t) :=
      Continuous.tendsto' (by fun_prop) _ _
        (by rw [add_sub_cancel_left, mul_div_cancel_right₀ _ hv])
    obtain ⟨z, hz, hz'⟩ := mem_closure_iff_nhds.1 (frontier_subset_closure hmem) _
      (hc.eventually ((h1.and h2).and h))
    obtain ⟨⟨h3, h4⟩, h5⟩ := hz
    rw [div_mul_cancel₀ _ hv, add_sub_cancel] at h3 h4 h5
    rcases lt_trichotomy ((z - p i) / (p (finRotate n i) - p i)).im 0 with h6 | h6 | h6
    · exact (Jordan.disjoint_inside_outside _).le_bot ⟨h5 (by linarith), hz'⟩
    · exact hz'.1 (h4.2 h6)
    · exact (Jordan.disjoint_inside_outside _).le_bot ⟨h3 h6, hz'⟩
  filter_upwards [h1, h2, h3] with w h1 h2 h3
  refine ⟨fun h => ?_, h1⟩
  rcases lt_trichotomy w.im 0 with h4 | h4 | h4
  · exact ((Jordan.disjoint_inside_outside _).le_bot ⟨h, h3 (by linarith)⟩).elim
  · exact ((Jordan.disjoint_inside _).le_bot ⟨h, h2.2 h4⟩).elim
  · exact h4

end Published2.Polygon.IsSimple
