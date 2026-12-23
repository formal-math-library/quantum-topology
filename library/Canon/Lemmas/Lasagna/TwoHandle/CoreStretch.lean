/-
Radial stretches of the flat discs of a handle chart.
-/
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.Lasagna.TwoHandle.Moves
import Canon.Lemmas.Manifold.RadialStretch

/-!
# Stretched cores

A diffeomorphism which stretches the first coordinate of the charts along the rays by an
increasing profile carries flat discs of one radius, with their positive bases and their
framings, to flat discs of the radius given by the profile.

## Main results

* `Lasagna.HandleChart.tangentMap_push_stretch`: the differential in a chart.
* `Lasagna.HandleChart.image_cores_stretch`: the images of the cores.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna.HandleChart

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W} {H : HandleChart o g η T}

/-- The radial map of a profile in a plane. -/
abbrev stretch (h : ℝ → ℝ) : ℂ → ℂ := fun z => ((h ‖z‖ / ‖z‖ : ℝ) : ℂ) * z

variable {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (hd : ∀ s, 0 < deriv h s) (h0 : h 0 = 0)
  (hlin : ∃ c, ∀ᶠ s in 𝓝 0, h s = c * s) (φ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W) {R' : ℝ}

include hh hd h0 hlin

/-- The differential of a stretch in the coordinates of a chart. -/
theorem tangentMap_push_stretch (h2 : h 2 = 2) {i : Fin m}
    (hform : ∀ w x : ℂ, ‖w‖ < 2 → ‖x‖ < 1 → ‖x‖ < R' →
      φ (H i (w, x)) = H i (stretch h w, x))
    {w x : ℂ} (hw : ‖w‖ < 2) (hx : ‖x‖ < R') (hx1 : ‖x‖ < 1) (u v : ℂ) :
    tangentMap (𝓡∂ 4) (𝓡∂ 4) φ (H.push i (w, x) (u, v)) =
      H.push i (stretch h w, x) (fderiv ℝ (stretch h) w u, v) := by
  obtain ⟨hΦ, -⟩ := Manifold.exists_fderiv_stretch hh hd h0 hlin w
  have hmono : StrictMono h := strictMono_of_deriv_pos hd
  have hn : ‖(stretch h) w‖ < 2 := by
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    · have hp : 0 < ‖w‖ := norm_pos_iff.2 hw0
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (div_nonneg (h0 ▸ (hmono hp).le) hp.le), div_mul_cancel₀ _ hp.ne']
      exact (hmono hw).trans_eq h2
  have hdom : (w, x) ∈ handleDomain := ⟨mem_ball_zero_iff.2 hw, mem_ball_zero_iff.2 hx1⟩
  let Ψ : ℂ × ℂ → ℂ × ℂ := Prod.map (stretch h) _root_.id
  have hΨ : HasFDerivAt Ψ ((fderiv ℝ (stretch h) w).prodMap (ContinuousLinearMap.id ℝ ℂ)) (w, x) :=
    HasFDerivAt.prodMap (w, x) hΦ.hasFDerivAt (hasFDerivAt_id x)
  have heq : (φ ∘ H i) =ᶠ[𝓝 (w, x)] H i ∘ Ψ := by
    filter_upwards [(((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const)).inter
      (isOpen_lt continuous_snd.norm continuous_const)).mem_nhds
        (show (w, x) ∈ ({q : ℂ × ℂ | ‖q.1‖ < 2} ∩ {q | ‖q.2‖ < 1}) ∩ {q | ‖q.2‖ < R'} from
          ⟨⟨hw, hx1⟩, hx⟩)] with q hq
    exact hform q.1 q.2 hq.1.1 hq.1.2 hq.2
  have hH : ∀ q ∈ handleDomain, MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) q := fun q hq =>
    (H.isLocalDiffeomorphAt' i q hq).contMDiffAt.mdifferentiableAt (by simp)
  show tangentMap _ _ φ (tangentMap _ _ (H i) ⟨(w, x), (u, v)⟩) = _
  rw [← tangentMap_comp_at (⟨(w, x), (u, v)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ))
    (φ.mdifferentiable (by simp) _) (hH _ hdom)]
  have e : tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (φ ∘ H i) ⟨(w, x), (u, v)⟩ =
      tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i ∘ Ψ) ⟨(w, x), (u, v)⟩ := by
    simp only [tangentMap]
    exact Bundle.TotalSpace.ext heq.eq_of_nhds (heq_of_eq (by rw [heq.mfderiv_eq]; rfl))
  rw [e, tangentMap_comp_at (⟨(w, x), (u, v)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ))
    (hH (Ψ (w, x)) ⟨mem_ball_zero_iff.2 hn, mem_ball_zero_iff.2 hx1⟩)
      hΨ.differentiableAt.mdifferentiableAt]
  show tangentMap 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (H i) (⟨Ψ (w, x),
    mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) Ψ (w, x) (u, v)⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ)) = _
  rw [mfderiv_eq_fderiv, hΨ.fderiv]
  rfl

/-- **The cores stretched**: their carrier, positive bases and framing go to those of the radius
given by the profile. -/
theorem image_cores_stretch (h2 : h 2 = 2) {k : (Fin m → ℕ) × (Fin m → ℕ)} {r r' : ℝ}
    (hr0 : 0 < r) (hr2 : r ≤ 2) (hr : h (2 - r) = 2 - r')
    (hform : ∀ i (w x : ℂ), ‖w‖ < 2 → ‖x‖ < 1 → ‖x‖ < R' →
      φ (H i (w, x)) = H i (stretch h w, x))
    (hR : ∀ a : Strand k, ‖a.point‖ < R') :
    φ '' H.coreCarrier k r = H.coreCarrier k r' ∧
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) (tangentMap (𝓡∂ 4) (𝓡∂ 4) φ) '' H.coreFrames k r =
        H.coreFrames k r' ∧
      tangentMap (𝓡∂ 4) (𝓡∂ 4) φ '' H.coreNormal k r = H.coreNormal k r' := by
  have hball := Manifold.image_closedBall_stretch hh.continuous (strictMono_of_deriv_pos hd) h0
    (s := 2 - r) (by linarith)
  rw [hr] at hball
  have hmem : ∀ w : ℂ, ‖w‖ ≤ 2 - r → ‖(stretch h) w‖ ≤ 2 - r' := fun w hw =>
    mem_closedBall_zero_iff.1 (hball.subset (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hw)))
  have hsur : ∀ w' : ℂ, ‖w'‖ ≤ 2 - r' → ∃ w, ‖w‖ ≤ 2 - r ∧ (stretch h) w = w' := fun w' hw' => by
    obtain ⟨w, hw, e⟩ := hball.symm.subset (mem_closedBall_zero_iff.2 hw')
    exact ⟨w, mem_closedBall_zero_iff.1 hw, e⟩
  have hpush : ∀ (a : Strand k) (w u v : ℂ), ‖w‖ ≤ 2 - r →
      tangentMap (𝓡∂ 4) (𝓡∂ 4) φ (H.push a.1 (w, a.point) (u, v)) =
        H.push a.1 ((stretch h) w, a.point) (fderiv ℝ (stretch h) w u, v) := fun a w u v hw =>
    tangentMap_push_stretch hh hd h0 hlin φ h2 (hform a.1) (by linarith) (hR a) a.norm_point_lt u v
  have hpt : ∀ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - r →
      φ (H a.1 (w, a.point)) = H a.1 ((stretch h) w, a.point) := fun a w hw =>
    hform a.1 w a.point (by linarith) a.norm_point_lt (hR a)
  refine ⟨Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨a, w, hw, rfl⟩, rfl⟩
    exact ⟨a, _, hmem w hw, hpt a w hw⟩
  · rintro _ ⟨a, w', hw', rfl⟩
    obtain ⟨w, hw, rfl⟩ := hsur w' hw'
    exact ⟨_, ⟨a, w, hw, rfl⟩, hpt a w hw⟩
  · rintro _ ⟨_, ⟨a, w, u, v, hw, hs, rfl⟩, rfl⟩
    obtain ⟨-, c, hc', hcr⟩ := Manifold.exists_fderiv_stretch hh hd h0 hlin w
    refine ⟨a, _, fderiv ℝ (stretch h) w u, fderiv ℝ (stretch h) w v, hmem w hw, ?_,
      Prod.ext (hpush a w u 0 hw) (hpush a w v 0 hw)⟩
    rw [hcr, ← mul_assoc, mul_comm _ c, mul_assoc]
    exact mul_neg_of_pos_of_neg hc' hs
  · rintro _ ⟨a, w', u', v', hw', hs, rfl⟩
    obtain ⟨w, hw, rfl⟩ := hsur w' hw'
    obtain ⟨-, c, hc', hcr⟩ := Manifold.exists_fderiv_stretch hh hd h0 hlin w
    set A := fderiv ℝ (stretch h) w
    have hsurj : Surjective A := by
      refine (LinearMap.injective_iff_surjective (f := (A : ℂ →ₗ[ℝ] ℂ))).1 ?_
      refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
      have hu' : A u = 0 := hu
      have h1 := hcr u 1
      have h2 := hcr u Complex.I
      simp [hu'] at h1 h2
      exact Complex.ext (by simpa [hc'.ne'] using h2) (by simpa [hc'.ne'] using h1)
    obtain ⟨u, rfl⟩ := hsurj u'
    obtain ⟨v, rfl⟩ := hsurj v'
    refine ⟨_, ⟨a, w, u, v, hw, ?_, rfl⟩, Prod.ext (hpush a w u 0 hw) (hpush a w v 0 hw)⟩
    rw [hcr, ← mul_assoc, mul_comm _ c, mul_assoc] at hs
    exact neg_of_mul_neg_right hs hc'.le
  · rintro _ ⟨_, ⟨a, w, hw, rfl⟩, rfl⟩
    exact ⟨a, _, hmem w hw, by rw [hpush a w 0 _ hw, map_zero]⟩
  · rintro _ ⟨a, w', hw', rfl⟩
    obtain ⟨w, hw, rfl⟩ := hsur w' hw'
    exact ⟨_, ⟨a, w, hw, rfl⟩, by rw [hpush a w 0 _ hw, map_zero]⟩

end Lasagna.HandleChart

end
