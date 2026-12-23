/-
Plumbing along glueing data with the two points exchanged.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Plumbed.UniqueTwist
import Canon.Lemmas.FurtherNotions.SymmetricGlueing.Exchange

/-!
# Plumbing and exchanged glueing data

The equation `ξ η = t` of plumbing is symmetric in the coordinates at the two points.  So a curve
adapted to a glueing map is adapted to its inverse, and the curves plumbed from it along glueing
data are the curves plumbed along the exchanged data: a coordinate `w` of the band which is `ξ` on
the one collar and `t / η` on the other becomes `t / w`.

## Main results

* `FurtherNotions.IsExchangedGlueing.isAdapted_iff`: adapted curves.
* `FurtherNotions.IsExchangedGlueing.isPlumbed_iff`: plumbed curves.
-/

open BordismB BordismB.MarkedSurface FarTopology.ConformalBlocks Metric Set
open scoped Manifold Topology ComplexConjugate

noncomputable section

namespace FurtherNotions

variable {S S' : MarkedSurface} {p q : S.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {c' : Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier))}
  {G : S.Glueing p q c S'} {G' : S.Glueing q p c' S'} {m : ℕ}

/-- A curve adapted to a map of rays is adapted to a right inverse of it. -/
theorem isAdapted_of_rightInverse (h : Function.RightInverse c' c) {C : PointedCurve S m}
    (hC : C.IsAdapted c) : C.IsAdapted c' := fun v hv v' hv' hvv' => by
  obtain ⟨r, hr, e⟩ := hC v' hv' v hv (by rw [← hvv', h])
  exact ⟨r, hr, by rw [mul_comm, e]⟩

/-- The curves adapted to the two glueing maps are the same. -/
theorem IsExchangedGlueing.isAdapted_iff (h : IsExchangedGlueing G G') {C : PointedCurve S m} :
    C.IsAdapted c' ↔ C.IsAdapted c :=
  ⟨isAdapted_of_rightInverse h.1, isAdapted_of_rightInverse h.rightInverse⟩

/-- The radii of plumbing do not depend on the order of the points. -/
theorem isPlumbingRadius_symm {C : PointedCurve S m} {δ : ℝ} (h : C.IsPlumbingRadius p q δ) :
    C.IsPlumbingRadius q p δ :=
  ⟨h.1, h.2.2.1, h.2.1, h.2.2.2.1.symm, fun i hi hi' => by
    rw [union_comm]
    exact h.2.2.2.2 i hi' hi⟩

/-- The inversion `w ↦ t / w` turns arguments around. -/
theorem div_mul_conj_mem_slitPlane {t : ℝ} (ht : 0 < t) {w z : ℂ}
    (h : w * z ∈ Complex.slitPlane) : t / w * conj z ∈ Complex.slitPlane := by
  have hw : w ≠ 0 := left_ne_zero_of_mul (Complex.slitPlane_ne_zero h)
  have hconj : conj (w * z) ∈ Complex.slitPlane := by
    rcases Complex.mem_slitPlane_iff.1 h with h | h
    · exact Complex.mem_slitPlane_iff.2 (Or.inl (by rwa [Complex.conj_re]))
    · exact Complex.mem_slitPlane_iff.2 (Or.inr (by rwa [Complex.conj_im, neg_ne_zero]))
  have hr : 0 < t / Complex.normSq w := div_pos ht (Complex.normSq_pos.2 hw)
  convert PointedCurve.smul_mem_slitPlane hr hconj using 1
  rw [Complex.real_smul, Complex.ofReal_div, ← Complex.mul_conj, map_mul]
  have hw' : conj w ≠ 0 := (map_ne_zero _).2 hw
  field_simp

/-- Two directions with a positive product are conjugate, so they turn other arguments alike. -/
theorem mul_mem_slitPlane_of_mul_eq {a b z : ℂ} {r : ℝ} (hr : 0 < r) (h : a * b = r)
    (hz : z * conj a ∈ Complex.slitPlane) : z * b ∈ Complex.slitPlane := by
  have ha : a ≠ 0 := left_ne_zero_of_mul (b := b) (h ▸ Complex.ofReal_ne_zero.2 hr.ne')
  convert PointedCurve.smul_mem_slitPlane (div_pos hr (Complex.normSq_pos.2 ha)) hz using 1
  have ha' : conj a ≠ 0 := (map_ne_zero _).2 ha
  rw [Complex.real_smul, Complex.ofReal_div, ← Complex.mul_conj, ← h]
  field_simp

/-- The inversion `w ↦ t / w` is a bijection of the annulus `t / δ < |w| < δ`. -/
theorem bijOn_div_annulus {t δ : ℝ} (ht : 0 < t) (hδ : 0 < δ) :
    BijOn (fun z : ℂ => t / z) {z | t / δ < ‖z‖ ∧ ‖z‖ < δ} {z | t / δ < ‖z‖ ∧ ‖z‖ < δ} := by
  have hmaps : MapsTo (fun z : ℂ => t / z) {z | t / δ < ‖z‖ ∧ ‖z‖ < δ}
      {z | t / δ < ‖z‖ ∧ ‖z‖ < δ} := fun z hz => by
    have hz0 : 0 < ‖z‖ := (div_pos ht hδ).trans hz.1
    have e : ‖(t : ℂ) / z‖ = t / ‖z‖ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.le]
    show t / δ < ‖(t : ℂ) / z‖ ∧ ‖(t : ℂ) / z‖ < δ
    rw [e]
    exact ⟨div_lt_div_of_pos_left ht hz0 hz.2, (div_lt_comm₀ hδ hz0).1 hz.1⟩
  have hinv : LeftInvOn (fun z : ℂ => t / z) (fun z : ℂ => t / z)
      {z | t / δ < ‖z‖ ∧ ‖z‖ < δ} := fun z hz =>
    div_div_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne')
  exact InvOn.bijOn ⟨hinv, hinv⟩ hmaps hmaps

/-- A curve plumbed along glueing data is plumbed along the exchanged data. -/
theorem IsExchangedGlueing.isPlumbed (h : IsExchangedGlueing G G') {C : PointedCurve S m}
    (hC : C.IsAdapted c) {t : ℝ} {C' : PointedCurve S' m}
    (hp : PointedCurve.IsPlumbed G C t C') : PointedCurve.IsPlumbed G' C t C' := by
  obtain ⟨ht, δ, ρ, w, hρ, hrad, hhol, ⟨hbij, hw⟩, hwp, hwq, hslit, hseam, hmk, hfur⟩ := hp
  have hδ := hrad.1
  have hnear : ∀ y ∉ range G.seam, G'.collapse =ᶠ[𝓝 y] G.collapse := fun y hy =>
    Filter.mem_of_superset (G.isClosed_range_seam.isOpen_compl.mem_nhds hy) fun z hz => h.2.2 z hz
  -- over a set around zero at the two points the two collapses have the same points
  have hmem : ∀ {U : Set ℂ}, (0 : ℂ) ∈ U → ∀ y,
      G'.collapse y ∈ C.coordPreimage (Sum.inl q) U ∪ C.coordPreimage (Sum.inl p) U ↔
        G.collapse y ∈ C.coordPreimage (Sum.inl p) U ∪ C.coordPreimage (Sum.inl q) U :=
    fun {U} hU y => by
      by_cases hy : y ∈ range G.seam
      · rw [(G.mem_range_seam_iff y).1 hy, (G'.mem_range_seam_iff y).1 (h.range_seam ▸ hy)]
        exact iff_of_true (Or.inl (C.marked_mem_coordPreimage q hU))
          (Or.inl (C.marked_mem_coordPreimage p hU))
      · rw [h.2.2 y hy, union_comm]
  have hoff : ∀ {y : S'.surface.carrier}, y ∉ range G'.seam → y ∉ range G.seam :=
    fun hy => h.range_seam ▸ hy
  have hband : G'.collapse ⁻¹' (C.coordPreimage (Sum.inl q) (ball 0 δ) ∪
        C.coordPreimage (Sum.inl p) (ball 0 δ)) =
      G.collapse ⁻¹' (C.coordPreimage (Sum.inl p) (ball 0 δ) ∪
        C.coordPreimage (Sum.inl q) (ball 0 δ)) := ext (hmem (mem_ball_self hδ))
  refine ⟨ht, δ, ρ, fun y => t / w y, hρ, isPlumbingRadius_symm hrad, fun y hy => ?_, ?_,
    fun y hy => ?_, fun y hy => ?_, fun y hy => ⟨fun hy' => ?_, fun hy' => ?_⟩, fun v hv => ?_,
    fun y x hyx => ?_, fun k => ?_⟩
  · have hc := (hmem (mem_closedBall_self hρ.1.le) y).not.1 hy
    refine (hhol y hc).congr_of_eventuallyEq (hnear y fun hs => hc (Or.inl ?_))
    rw [(G.mem_range_seam_iff y).1 hs]
    exact C.marked_mem_coordPreimage p (mem_closedBall_self hρ.1.le)
  · show BijOn _ (G'.collapse ⁻¹' _) _ ∧ C'.complexStructure.IsHolomorphicOn _ (G'.collapse ⁻¹' _)
    rw [hband]
    refine ⟨(bijOn_div_annulus ht hδ).comp hbij, fun y hy => ?_⟩
    have hwy : w y ≠ 0 := norm_pos_iff.1 ((div_pos ht hδ).trans (hbij.mapsTo hy).1)
    have hd : DifferentiableAt ℂ (fun z : ℂ => (t : ℂ) / z) (w y) :=
      (differentiableAt_const _).div differentiableAt_id hwy
    exact hd.mdifferentiableAt.comp (M := C'.complexStructure.Curve) y (hw y hy)
  · have hne : C.coord (Sum.inl q) (G'.collapse y) ≠ 0 := fun e =>
      hy.2.2 (e ▸ mem_closedBall_self hρ.1.le)
    have hs := hoff (PointedCurve.notMem_seam_of_coord_ne_zero G' C hne)
    rw [h.2.2 y hs] at hy ⊢
    show t / w y = _
    rw [hwq y hy, div_div_cancel₀ (Complex.ofReal_ne_zero.2 ht.ne')]
  · have hs := hoff ((isPlumbingRadius_symm hrad).notMem_seam_right G'
      (sdiff_subset.trans ball_subset_closedBall) hy)
    rw [h.2.2 y hs] at hy ⊢
    exact congrArg (fun z : ℂ => (t : ℂ) / z) (hwp y hy)
  · have hs := hoff hy
    rw [h.2.2 y hs] at hy' ⊢
    exact div_mul_conj_mem_slitPlane ht ((hslit y hs).2 hy')
  · have hs := hoff hy
    rw [h.2.2 y hs] at hy' ⊢
    have := div_mul_conj_mem_slitPlane ht ((hslit y hs).1 hy')
    rwa [Complex.conj_conj] at this
  · obtain ⟨v₁, hv₁, e⟩ : ∃ (v₁ : TangentSpace (𝓡 2) (p : S.surface.carrier)) (hv₁ : v₁ ≠ 0),
        c' (rayOfNeZero ℝ v hv) = rayOfNeZero ℝ v₁ hv₁ := by
      induction c' (rayOfNeZero ℝ v hv) using Module.Ray.ind with
      | h v₁ hv₁ => exact ⟨v₁, hv₁, rfl⟩
    obtain ⟨r, hr, er⟩ := hC v₁ hv₁ v hv (by rw [← e, h.rightInverse])
    show t / w (G'.seam (rayOfNeZero ℝ v hv)) * _ ∈ _
    refine div_mul_conj_mem_slitPlane ht ?_
    rw [← h.symm.2.1, e]
    exact mul_mem_slitPlane_of_mul_eq hr er (hseam v₁ hv₁)
  · have hs := ((G.mem_points_iff y).1 y.2).1
    refine (hmk y x ((h.2.2 y hs).symm.trans hyx)).trans ?_
    exact (hnear y hs).symm.fun_comp (C.coord (Sum.inl x))
  · obtain ⟨hs, hpt, hco⟩ := hfur k
    exact ⟨fun h' => hs (h.range_seam ▸ h'), (h.2.2 _ hs).trans hpt,
      hco.trans ((hnear _ hs).symm.fun_comp (C.coord (Sum.inr k)))⟩

/-- The curves plumbed from an adapted curve along glueing data and along the exchanged data are
the same. -/
theorem IsExchangedGlueing.isPlumbed_iff (h : IsExchangedGlueing G G') {C : PointedCurve S m}
    (hC : C.IsAdapted c) {t : ℝ} {C' : PointedCurve S' m} :
    PointedCurve.IsPlumbed G' C t C' ↔ PointedCurve.IsPlumbed G C t C' :=
  ⟨h.symm.isPlumbed (h.isAdapted_iff.2 hC), h.isPlumbed hC⟩

end FurtherNotions

end
