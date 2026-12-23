/-
A tangent field with finitely many zeros off the circles of a triple.
-/
import Canon.HeegaardFloer.TwoHandleTriple
import Canon.Lemmas.FloerAnalysis.IND.FiniteZeros
import Canon.Lemmas.FloerAnalysis.IND.IndexFormula
import Canon.Lemmas.FloerAnalysis.SpinClass.PuncturedTurns
import Canon.Lemmas.FloerAnalysis.SpinClass.SurfaceTurn
import Canon.Lemmas.FloerAnalysis.SpinPairing.CurveTurns
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.TransverseTriple

/-!
# A tangent field off the circles

A field transverse to three families of circles, changed away from the circles and so that it is
nonzero at one more point, has finitely many zeros, none there, and has indices at them and turns
along the circles.

## Main results

* `FloerTheory.NegativeDefinite.exists_winds_small_circles`: the index.
* `FloerTheory.NegativeDefinite.exists_field_off_triple`: the field.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer HeegaardFloer.CurveFamily
  HeegaardFloer.ModelDisk FloerAnalysis FloerAnalysis.TransverseField FloerAnalysis.SpinClass
  PoleDegree
open scoped Manifold ContDiff Real ComplexConjugate

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **The index.**  A function without zeros near a point, save perhaps there, turns alike round
all small circles. -/
theorem exists_winds_small_circles {f : ℂ → ℂ} {z₀ : ℂ}
    (hf : ∀ᶠ z in 𝓝[≠] z₀, ContinuousAt f z ∧ f z ≠ 0) :
    ∃ k : ℤ, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => f (z₀ + r * rim θ)) k := by
  rw [eventually_nhdsWithin_iff] at hf
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1 hf
  have hin : ∀ r : ℝ, r ∈ Ioo 0 R → ∀ θ, ContinuousAt f (z₀ + r * rim θ) ∧
      f (z₀ + r * rim θ) ≠ 0 := fun r hr θ => by
    refine hball _ ?_ ?_
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul_rim hr.1.le]
      exact hr.2
    · intro e
      rw [mem_singleton_iff, add_eq_left] at e
      exact hr.1.ne' (by rw [← norm_mul_rim hr.1.le θ, e, norm_zero])
  have hr₀ : R / 2 ∈ Ioo 0 R := ⟨half_pos hR, half_lt_self hR⟩
  obtain ⟨k, hk⟩ := exists_winds (g := fun θ => f (z₀ + (R / 2 : ℝ) * rim θ))
    (continuous_iff_continuousAt.2 fun θ => ContinuousAt.comp (g := f) (hin _ hr₀ θ).1
      (continuous_const.add (continuous_const.mul continuous_rim)).continuousAt)
    (fun θ => (hin _ hr₀ θ).2) fun θ => by simp only [periodic_rim θ]
  refine ⟨k, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hR] with r hr
  have hmem : ∀ τ ∈ Icc (0 : ℝ) 1, (1 - τ) * (R / 2) + τ * r ∈ Ioo 0 R := fun τ hτ =>
    (convex_Ioo 0 R) hr₀ hr (by linarith [hτ.2]) hτ.1 (by ring)
  have h := winds_of_homotopy (n := k)
    (G := fun τ θ => f (z₀ + ((1 - τ) * (R / 2) + τ * r : ℝ) * rim θ))
    (fun q hq => (ContinuousAt.comp (g := f) (hin _ (hmem _ hq.1) q.2).1
      (f := fun q : ℝ × ℝ => z₀ + ((1 - q.1) * (R / 2) + q.1 * r : ℝ) * rim q.2)
      (continuous_const.add ((Complex.continuous_ofReal.comp (by fun_prop)).mul
        (continuous_rim.comp continuous_snd))).continuousAt).continuousWithinAt)
    (fun τ hτ θ => (hin _ (hmem τ hτ) θ).2) (fun τ _ θ => by simp only [periodic_rim θ])
    (by simpa using hk)
  simpa using h

variable [CompactSpace S] {d : ℕ} {a b c : Fin d → Circle → S}

/-- **The field.**  For three crossing families without triple points and a point off them there
is a tangent field with finitely many zeros, all off the circles and other than the point, with
indices at them and turns along the circles. -/
theorem exists_field_off_triple (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hac : Crosses a c) (hbc : Crosses b c)
    (htriple : ∀ i j k r s t, a i r = b j s → b j s ≠ c k t) {z : S} (hz : z ∈ offTriple a b c) :
    ∃ (ZY : Finset S) (Y : S → ℂ) (ind : S → ℤ) (Ta Tb Tc : Fin d → ℤ),
      (∀ q ∈ ZY, q ∈ offTriple a b c ∧ q ≠ z) ∧
      (∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
        ContinuousOn (component Y φ) (φ.source \ ↑ZY)) ∧
      (∀ p ∉ ZY, Y p ≠ 0) ∧
      (∀ q ∈ ZY, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => component Y (chartAt ℂ q)
        ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) (ind q)) ∧
      (∀ i, Winds (fun θ => velocity (a i) (Circle.exp θ) / Y (a i (Circle.exp θ))) (Ta i)) ∧
      (∀ i, Winds (fun θ => velocity (b i) (Circle.exp θ) / Y (b i (Circle.exp θ))) (Tb i)) ∧
      ∀ i, Winds (fun θ => velocity (c i) (Circle.exp θ) / Y (c i (Circle.exp θ))) (Tc i) := by
  obtain ⟨V, hV, hPa, hPb, hPc⟩ := exists_transverse_triple ha hb hc hab hbc hac htriple
    (sa := fun _ => 1) (sb := fun _ => 1) (sc := fun _ => 1) (fun _ => one_ne_zero)
    (fun _ => one_ne_zero) fun _ => one_ne_zero
  -- nonzero at the point
  set C : Set S := Manifold3.circleSet a ∪ Manifold3.circleSet b ∪ Manifold3.circleSet c
  have hCc : IsClosed C := ((isClosed_iUnion_of_finite ha.isClosed_range).union
    (isClosed_iUnion_of_finite hb.isClosed_range)).union
      (isClosed_iUnion_of_finite hc.isClosed_range)
  set φ₀ := chartAt ℂ z
  have hz₀ := mem_chart_source ℂ z
  obtain ⟨R, hR, hball⟩ := nhds_basis_closedBall.mem_iff.1
    ((φ₀.symm.isOpen_inter_preimage hCc.isOpen_compl).mem_nhds (x := φ₀ z)
      ⟨φ₀.map_source hz₀, by rw [mem_preimage, φ₀.left_inv hz₀]; exact hz⟩)
  set c₀ := component V φ₀ z
  set δ : ℂ → ℂ := fun u => (1 - c₀) * (max 0 (1 - ‖u - φ₀ z‖ / R) : ℝ)
  obtain ⟨W, hW, hWcomp, hWout⟩ := exists_modified (φ := φ₀) hV
    (IsManifold.chart_mem_maximalAtlas z) (δ := δ) (by fun_prop) (isCompact_closedBall (φ₀ z) R)
    (hball.trans inter_subset_left) fun u hu => by
      rw [mem_closedBall, dist_eq_norm, not_le] at hu
      have : 1 - ‖u - φ₀ z‖ / R ≤ 0 := by rw [sub_nonpos, one_le_div hR]; exact hu.le
      simp [δ, max_eq_left this]
  have hWC : ∀ p ∈ C, W p = V p := fun p hp => hWout p fun ⟨u, hu, hup⟩ =>
    (hball hu).2 (hup.symm ▸ hp)
  have hV0 : ∀ {e : Fin d → Circle → S} {se : Fin d → ℝ}, PointsTo e se V →
      ∀ i t, V (e i t) ≠ 0 := fun hP i t h => by simpa [h] using hP i t
  have hW0 : ∀ p ∈ C ∪ {z}, W p ≠ 0 := by
    rintro p (hp | rfl)
    · rw [hWC p hp]
      rcases hp with (hp | hp) | hp <;> obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
      exacts [hV0 hPa i t, hV0 hPb i t, hV0 hPc i t]
    · intro e
      have h := hWcomp p hz₀
      rw [(component_eq_zero_iff (IsManifold.chart_mem_maximalAtlas p) W hz₀).2 e] at h
      simp [δ, c₀] at h
  -- finitely many zeros
  have hopen : IsOpen {p | W p ≠ 0} := by
    refine isOpen_iff_mem_nhds.2 fun p (hp : W p ≠ 0) => ?_
    have hat := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) p
    filter_upwards [((hW _ hat).continuousAt ((chartAt ℂ p).open_source.mem_nhds
        (mem_chart_source ℂ p))).eventually_ne
        (fun e => hp ((component_eq_zero_iff hat W (mem_chart_source ℂ p)).1 e)),
      (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)] with q hq hqs
    exact fun e => hq ((component_eq_zero_iff hat W hqs).2 e)
  obtain ⟨Y, hY, hYfin, hYeq⟩ := exists_finite_zeros hW (hCc.union isClosed_singleton) hopen
    (fun p hp => hW0 p hp) (by simp)
  have hYC : ∀ p ∈ C ∪ {z}, Y p ≠ 0 := fun p hp => by
    rw [(eventually_nhdsSet_iff_forall.1 hYeq p hp).self_of_nhds]
    exact hW0 p hp
  have hYsrc : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S,
      ContinuousOn (component Y φ) φ.source := hY
  have hturn : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → (∀ i t, e i t ∈ C) → ∀ i,
      ∃ T, Winds (fun θ => velocity (e i) (Circle.exp θ) / Y (e i (Circle.exp θ))) T := by
    intro e he heC i
    refine exists_winds (SpinPairing.continuous_velocity_div (he.contMDiff i)
      (O := {p | Y p ≠ 0}) (fun φ hφ => (hY φ hφ).mono inter_subset_left) (fun p hp => hp)
      fun θ => hYC _ (Or.inl (heC i _)))
      (fun θ => div_ne_zero (he.velocity_ne_zero i _) (hYC _ (Or.inl (heC i _))))
      fun θ => by simp [Circle.exp_add]
  choose Ta hTa using hturn ha fun i t => Or.inl (Or.inl (mem_iUnion.2 ⟨i, t, rfl⟩))
  choose Tb hTb using hturn hb fun i t => Or.inl (Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩))
  choose Tc hTc using hturn hc fun i t => Or.inr (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hind : ∀ q : S, ∃ k : ℤ, ∀ᶠ r : ℝ in 𝓝[>] 0, Winds (fun θ => component Y (chartAt ℂ q)
      ((chartAt ℂ q).symm (chartAt ℂ q q + r * rim θ))) k := fun q => by
    set φ := chartAt ℂ q
    have hq := mem_chart_source ℂ q
    refine exists_winds_small_circles (f := fun u => component Y φ (φ.symm u)) ?_
    have hfar : ∀ᶠ p in 𝓝[≠] q, Y p ≠ 0 := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds
        ((hYfin.sdiff (t := {q})).isClosed.isOpen_compl.mem_nhds (by simp : q ∉ _)),
        self_mem_nhdsWithin] with p hp hpq e
      exact hp ⟨e, hpq⟩
    rw [eventually_nhdsWithin_iff] at hfar ⊢
    filter_upwards [(φ.continuousAt_symm (φ.map_source hq)).eventually
      (show ∀ᶠ p in 𝓝 (φ.symm (φ q)), p ≠ q → Y p ≠ 0 by rw [φ.left_inv hq]; exact hfar),
      φ.open_target.mem_nhds (φ.map_source hq)] with u hu hut hne
    refine ⟨(hY φ (IsManifold.chart_mem_maximalAtlas q)).comp φ.continuousOn_symm
      (fun u hu => φ.map_target hu) |>.continuousAt (φ.open_target.mem_nhds hut), fun e => ?_⟩
    refine hu (fun e' => hne ?_) ((component_eq_zero_iff (IsManifold.chart_mem_maximalAtlas q) Y
      (φ.map_target hut)).1 e)
    rw [mem_singleton_iff, ← e', φ.right_inv hut]
  choose ind hind using hind
  refine ⟨hYfin.toFinset, Y, ind, Ta, Tb, Tc, fun q hq => ?_,
    fun φ hφ => (hYsrc φ hφ).mono sdiff_subset, fun p hp e => hp (hYfin.mem_toFinset.2 e),
    fun q _ => hind q, hTa, hTb, hTc⟩
  have hq0 : Y q = 0 := hYfin.mem_toFinset.1 hq
  exact ⟨fun h => hYC q (Or.inl h) hq0, fun e => hYC q (Or.inr e) hq0⟩

end FloerTheory.NegativeDefinite

end
