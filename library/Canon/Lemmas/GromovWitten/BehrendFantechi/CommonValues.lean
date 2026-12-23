/-
The values of maps of surfaces with common coordinates.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.NearbyFibre
import Canon.Lemmas.StableMappingClass.Moduli.CommonCharts.Separation

/-!
# Values of maps with a common coordinate

Surfaces with a common coordinate in a space `E` are mapped to the sphere by the restrictions of a
continuous map of `E`.  The maps take the value of the first one at a point at points near it.

## Main results

* `GromovWitten.exists_tendsto_eq_of_isCommonChart`
-/

open Filter Function OnePoint Set Topology Metric StableMappingClass.Moduli
open Canon.Models.RiemannSphereOnePoint GromovWitten.FixedMaps
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {α : Type*}
  {Y : α → Type*} [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)]
  {l : Filter α} {E : Type*} [TopologicalSpace E] {i : X → E} {j : ∀ a, Y a → E}

/-- **Hurwitz's theorem** for maps to the sphere in a common coordinate: they take the value of the
limit at a point at points that tend to it, and are not constant there. -/
theorem exists_tendsto_eq_of_isCommonChart {O : Set E} {v : E → ℂ} {z : OpenPartialHomeomorph X ℂ}
    {ψ : ∀ a, OpenPartialHomeomorph (Y a) ℂ} (hc : IsCommonChart l i j O v z ψ)
    {φ : E → OnePoint ℂ} (hφ : Continuous φ) (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun x => φ (i x))
    (hj : ∀ a, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) fun y => φ (j a y)) {x : X} (hx : x ∈ z.source)
    (hxi : φ (i x) ≠ ∞) (hne : ∃ y ∈ connectedComponent x, φ (i y) ≠ φ (i x)) :
    ∃ y : ∀ a, Y a, Tendsto (fun a => j a (y a)) l (𝓝 (i x)) ∧ ∀ᶠ a in l, φ (j a (y a)) = φ (i x) ∧
      ∃ y' ∈ connectedComponent (y a), φ (j a y') ≠ φ (j a (y a)) := by
  have hzx := z.map_source hx
  have hz : Tendsto z.symm (𝓝 (z x)) (𝓝 x) := by
    simpa [z.left_inv hx] using (z.continuousAt_symm hzx).tendsto
  -- a disc in which the map is finite
  obtain ⟨R, hR, hRK⟩ : ∃ R > 0, closedBall (z x) R ⊆ z.target ∩ {w | φ (i (z.symm w)) ≠ ∞} :=
    nhds_basis_closedBall.mem_iff.1 (inter_mem (z.open_target.mem_nhds hzx)
      (hz.eventually (hi.continuous.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hxi))))
  have hlim : ∀ w ∈ closedBall (z x) R, Tendsto (fun p : α × ℂ => φ (j p.1 ((ψ p.1).symm p.2)))
      (l ×ˢ 𝓝 w) (𝓝 (φ (i (z.symm w)))) := fun w hw => by
    refine (hφ.tendsto _).comp fun N hN => ?_
    have h1 := hc.tendsto_symm _ (z.map_target (hRK hw).1) N hN
    rw [z.right_inv (hRK hw).1] at h1
    exact h1.mono fun p hp => hp.2
  have hev : ∀ᶠ a in l, ∀ w ∈ closedBall (z x) R, w ∈ (ψ a).target ∧
      φ (j a ((ψ a).symm w)) ≠ ∞ := by
    refine eventually_forall_of_isCompact (isCompact_closedBall _ _) fun w hw => ?_
    have h1 := hc.tendsto_symm _ (z.map_target (hRK hw).1) univ univ_mem
    rw [z.right_inv (hRK hw).1] at h1
    filter_upwards [h1, (hlim w hw).eventually (isOpen_ne.mem_nhds (hRK hw).2)] with p h2 h3
    exact ⟨h2.1, h3⟩
  -- the maps in the coordinate
  let G : α → ℂ → ℂ := fun a w => coordinate (φ (j a ((ψ a).symm w)))
  let g : ℂ → ℂ := fun w => coordinate (φ (i (z.symm w)))
  have hcoord : ∀ q ≠ ∞, ContinuousAt coordinate q := fun q hq =>
    (mdifferentiableAt_coordinate (f := id) mdifferentiableAt_id hq).continuousAt
  have hg : ∀ w ∈ closedBall (z x) R, ContinuousAt g w := fun w hw =>
    ContinuousAt.comp (f := fun w => φ (i (z.symm w))) (hcoord _ (hRK hw).2)
      (hi.continuous.continuousAt.comp (z.continuousAt_symm (hRK hw).1))
  have hG : TendstoUniformlyOn G g l (closedBall (z x) R) := by
    refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
      (isCompact_closedBall _ _)).1 (tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun w hw => ?_)
    exact (((hg w hw).tendsto.comp tendsto_snd).prodMk_nhds ((hcoord _ (hRK hw).2).tendsto.comp
      (hlim w hw))).mono_left (prod_mono le_rfl nhdsWithin_le_nhds) |>.mono_right
        (nhds_le_uniformity _)
  have hx1 : ∀ᶠ w in 𝓝[≠] z x, g w ≠ g (z x) := by
    have h1 : Tendsto z.symm (𝓝[≠] z x) (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hz.mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (z.open_target.mem_nhds hzx)]
        with w hw hwt he
      exact hw (by rw [← z.right_inv hwt, show z.symm w = x from he]; rfl)
    have h2 := h1.eventually (eventually_ne_of_not_const hi hne)
    simpa only [g, z.left_inv hx] using h2
  obtain ⟨w, hw, hwe⟩ := exists_tendsto_eq (closedBall_mem_nhds (z x) hR) (l := l) (G := G) (g := g)
    (by
      filter_upwards [hev, hc.eventually_chart] with a ha hψ w hw
      exact (mdifferentiableAt_coordinate ((hj a _).comp w
        (((contMDiffOn_symm_of_mem_maximalAtlas hψ.1).mdifferentiableOn (by simp)).mdifferentiableAt
          ((ψ a).open_target.mem_nhds (ha w hw).1))) (ha w hw).2).mdifferentiableWithinAt)
    (fun w hw => (hg w hw).continuousWithinAt) hG hx1 (p := fun _ => g (z x)) tendsto_const_nhds
  obtain ⟨w₁, hw₁g, hw₁⟩ := (hx1.and (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hR))).exists
  refine ⟨fun a => (ψ a).symm (w a), fun N hN => ((tendsto_id.prodMk hw).eventually
    (hc.tendsto_symm x hx N hN)).mono fun a h => h.2, ?_⟩
  filter_upwards [hev, hwe, hw (ball_mem_nhds _ hR),
    (hG.tendsto_at (ball_subset_closedBall hw₁)).eventually_ne hw₁g] with a ha h1 h2 h3
  refine ⟨?_, (ψ a).symm w₁, ?_, fun he => h3 ((congrArg coordinate he).trans h1.1)⟩
  · rw [← coe_coordinate (ha (w a) (ball_subset_closedBall h2)).2, ← coe_coordinate hxi]
    refine congrArg _ (h1.1.trans ?_)
    simp only [g, z.left_inv hx]
  · exact ((convex_ball _ _).isPreconnected.image _ ((ψ a).continuousOn_symm.mono fun v hv =>
      (ha v (ball_subset_closedBall hv)).1)).subset_connectedComponent
        (mem_image_of_mem _ h2) (mem_image_of_mem _ hw₁)

end GromovWitten
