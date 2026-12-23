/-
The local model at a boundary point of a closed disc embedded in a Riemann surface.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ConformalMap
import Canon.Models.FloerAnalysis.JordanDisc

/-!
# Boundary charts of an embedded closed disc

Near a boundary point a closed disc embedded in a Riemann surface is, by the planar Riemann
mapping and Carathéodory theorems, the biholomorphic image of the closed unit disc near a point of
the circle.
-/

open Complex Metric Topology Filter Set
open scoped Manifold

open FloerAnalysis

namespace FurtherProofs.BorderedCells

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- **Boundary chart**: near a boundary point of an embedded closed disc there are a compact
neighbourhood `N` in the disc, a map `Ψ` of `N` to the closed unit disc, holomorphic at the inner
points, and an inverse `P`. -/
theorem exists_boundary_model {e : ℂ → S} (he : ContinuousOn e (closedBall 0 1))
    (hinj : InjOn e (closedBall 0 1)) (ho : IsOpen (e '' ball 0 1)) {a : ℂ}
    (ha : a ∈ sphere (0 : ℂ) 1) :
    ∃ (N V : Set S) (Ψ : S → ℂ) (P : ℂ → S) (b : ℂ), ‖b‖ = 1 ∧ IsCompact N ∧ IsOpen V ∧
      V ⊆ e '' ball 0 1 ∩ N ∧ N ⊆ e '' closedBall 0 1 ∧
      (∀ᶠ x in 𝓝 (e a), x ∈ e '' closedBall 0 1 → x ∈ N) ∧
      (∀ᶠ x in 𝓝 (e a), x ∈ e '' ball 0 1 → x ∈ V) ∧
      (∀ᶠ x in 𝓝 (e a), x ∈ N → x ∉ V → x ∈ e '' sphere 0 1) ∧
      ContinuousOn Ψ N ∧ (∀ x ∈ N, ‖Ψ x‖ ≤ 1 ∧ P (Ψ x) = x) ∧
      ContinuousOn P (closedBall 0 1) ∧ (∀ w ∈ closedBall (0 : ℂ) 1, P w ∈ N ∧ Ψ (P w) = w) ∧
      (∀ x ∈ V, ‖Ψ x‖ < 1) ∧ (∀ x ∈ N, x ∉ V → ‖Ψ x‖ = 1) ∧ Ψ (e a) = b ∧ e a ∈ N ∧
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) Ψ V ∧ MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) P (ball 0 1) := by
  set x₀ := e a
  set φ := chartAt ℂ x₀
  have han : ‖a‖ = 1 := by simpa using ha
  have haD : a ∈ closedBall (0 : ℂ) 1 := sphere_subset_closedBall ha
  obtain ⟨r₀, hr₀, hr₀s⟩ := Metric.mem_nhdsWithin_iff.1
    ((he a haD).preimage_mem_nhdsWithin (φ.open_source.mem_nhds (mem_chart_source ℂ x₀)))
  set r := min (r₀ / 2) 1
  have hr : 0 < r := by positivity
  set K := closedBall (0 : ℂ) 1 ∩ closedBall a r
  have hK : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_closedBall
  have hKs : ∀ z ∈ K, e z ∈ φ.source := fun z hz => hr₀s
    ⟨closedBall_subset_ball (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hz.2, hz.1⟩
  have hKi : interior K = ball (0 : ℂ) 1 ∩ ball a r := by
    rw [interior_inter, interior_closedBall _ one_ne_zero, interior_closedBall _ hr.ne']
  have hne : (interior K).Nonempty := by
    refine ⟨((1 - r / 2 : ℝ) : ℂ) * a, ?_⟩
    have h1 : r ≤ 1 := min_le_right _ _
    rw [hKi]
    refine ⟨?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, han, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
      linarith
    · rw [mem_ball, dist_eq_norm, show ((1 - r / 2 : ℝ) : ℂ) * a - a = ((-(r / 2) : ℝ) : ℂ) * a by
        push_cast; ring, norm_mul, han, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_neg,
        abs_of_pos (by positivity)]
      linarith
  have hoK : IsOpen (e '' interior K) := by
    have hc : IsCompact (e '' (closedBall 0 1 \ interior K)) :=
      ((isCompact_closedBall _ _).diff isOpen_interior).image_of_continuousOn
        (he.mono sdiff_subset)
    convert ho.sdiff hc.isClosed using 1
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, (hKi ▸ hz).1, rfl⟩, ?_⟩
      rintro ⟨w, ⟨hw, hwi⟩, hwz⟩
      exact hwi (hinj hw (interior_subset hz).1 hwz ▸ hz)
    · rintro ⟨⟨z, hz, rfl⟩, hzn⟩
      exact ⟨z, by_contra fun h => hzn ⟨z, ⟨ball_subset_closedBall hz, h⟩, rfl⟩, rfl⟩
  have hKsub : e '' interior K ⊆ φ.source := by
    rintro _ ⟨z, hz, rfl⟩; exact hKs z (interior_subset hz)
  set γ := fun z => φ (e z)
  obtain ⟨Ψ, Φ, hΨc, hΦc, hΨΦ, hΦΨ, hlt, heq, hΨd, hΦd⟩ := exists_riemann_of_convex
    ((convex_closedBall (0 : ℂ) 1).inter (convex_closedBall a r)) hK hne
    (φ.continuousOn.comp (he.mono inter_subset_left) hKs)
    (fun x hx y hy h => hinj hx.1 hy.1 (φ.injOn (hKs x hx) (hKs y hy) h))
    (by rw [show (φ ∘ e) '' interior K = φ '' (e '' interior K) from image_comp _ _ _]
        exact φ.isOpen_image_of_subset_source hoK hKsub)
  have hγK : γ '' K ⊆ φ.target := by
    rintro _ ⟨z, hz, rfl⟩; exact φ.map_source (hKs z hz)
  have hPN : ∀ z ∈ γ '' K, φ.symm z ∈ e '' K := by
    rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, (φ.left_inv (hKs z hz)).symm⟩
  have hN : IsCompact (e '' K) := hK.image_of_continuousOn (he.mono inter_subset_left)
  have hfar : IsClosed (e '' (closedBall 0 1 \ ball a r)) :=
    (((isCompact_closedBall _ _).diff isOpen_ball).image_of_continuousOn
      (he.mono sdiff_subset)).isClosed
  have hfara : e a ∉ e '' (closedBall 0 1 \ ball a r) := by
    rintro ⟨z, ⟨hz, hzb⟩, hze⟩
    exact hzb (hinj hz haD hze ▸ mem_ball_self hr)
  have hnear : ∀ᶠ x in 𝓝 (e a), ∀ z ∈ closedBall (0 : ℂ) 1, e z = x → z ∈ ball a r := by
    filter_upwards [hfar.isOpen_compl.mem_nhds hfara] with x hx z hz hzx
    exact by_contra fun h => hx ⟨z, ⟨hz, h⟩, hzx⟩
  have haK : a ∈ K := ⟨haD, mem_closedBall_self hr.le⟩
  have hanotin : a ∉ interior K := fun h => by
    have := mem_ball_zero_iff.1 (hKi ▸ h).1; linarith
  refine ⟨e '' K, e '' interior K, fun x => Ψ (φ x), fun w => φ.symm (Φ w), Ψ (γ a), ?_, hN, hoK,
    ?_, image_mono inter_subset_left, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ⟨a, haK, rfl⟩,
    ?_, ?_⟩
  · exact heq _ ⟨a, ⟨subset_closure haK, hanotin⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨⟨z, (hKi ▸ hz).1, rfl⟩, z, interior_subset hz, rfl⟩
  · filter_upwards [hnear] with x hx ⟨z, hz, hzx⟩
    exact ⟨z, ⟨hz, ball_subset_closedBall (hx z hz hzx)⟩, hzx⟩
  · filter_upwards [hnear] with x hx ⟨z, hz, hzx⟩
    exact ⟨z, hKi ▸ ⟨hz, hx z (ball_subset_closedBall hz) hzx⟩, hzx⟩
  · filter_upwards [hnear] with x hx ⟨z, hz, hzx⟩ hxV
    refine ⟨z, ?_, hzx⟩
    rcases eq_or_lt_of_le (mem_closedBall.1 hz.1) with h | h
    · exact h
    · exact absurd ⟨z, hKi ▸ ⟨h, hx z hz.1 hzx⟩, hzx⟩ hxV
  · refine hΨc.comp (φ.continuousOn.mono ?_) ?_
    · rintro _ ⟨z, hz, rfl⟩; exact hKs z hz
    · rintro _ ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hΨΦ (γ z) ⟨z, hz, rfl⟩
    refine ⟨mem_closedBall_zero_iff.1 h1, ?_⟩
    show φ.symm (Φ (Ψ (γ z))) = e z
    rw [h2]; exact φ.left_inv (hKs z hz)
  · exact φ.continuousOn_symm.comp hΦc fun w hw => hγK (hΦΨ w hw).1
  · intro w hw
    refine ⟨hPN _ (hΦΨ w hw).1, ?_⟩
    show Ψ (φ (φ.symm (Φ w))) = w
    rw [φ.right_inv (hγK (hΦΨ w hw).1)]
    exact (hΦΨ w hw).2
  · rintro _ ⟨z, hz, rfl⟩
    exact hlt _ ⟨z, hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩ hzV
    exact heq _ ⟨z, ⟨subset_closure hz, fun h => hzV ⟨z, h, rfl⟩⟩, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    have hd : DifferentiableAt ℂ Ψ (γ z) := (hΨd _ ⟨z, hz, rfl⟩).differentiableAt
      ((by rw [show γ '' interior K = φ '' (e '' interior K) from image_comp _ _ _]
           exact φ.isOpen_image_of_subset_source hoK hKsub : IsOpen (γ '' interior K)).mem_nhds
        ⟨z, hz, rfl⟩)
    exact ((mdifferentiableAt_iff_differentiableAt.2 hd).comp (e z)
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ x₀)
        (hKs z (interior_subset hz)))).mdifferentiableWithinAt
  · intro w hw
    have hd : DifferentiableAt ℂ Φ w := (hΦd w hw).differentiableAt (isOpen_ball.mem_nhds hw)
    exact ((mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x₀)
      (hγK (hΦΨ w (ball_subset_closedBall hw)).1)).comp w
        (mdifferentiableAt_iff_differentiableAt.2 hd)).mdifferentiableWithinAt

end FurtherProofs.BorderedCells
