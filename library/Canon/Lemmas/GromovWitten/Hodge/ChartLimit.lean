/-
Convergence of differentials in converging charts.
-/
import Canon.Lemmas.GromovWitten.Hodge.Limit

/-!
# Convergence of differentials in converging charts

Let surfaces `Y a` tend to a surface `X` by maps `h a`.  When charts of the `Y a` tend by these maps
to a chart of `X` near a point, their changes to other such charts have converging derivatives.  So
regular differentials converge when near every point their coefficients in some such charts do.

## Main results

* `StableMappingClass.Moduli.IsCoordinateLimit.tendsto_deriv`: the derivatives converge.
* `RiemannSurface.tendsToForm_iff_exists_charts`: convergence in some charts is convergence.
-/

open Filter Set Topology Metric StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] {α : Type*} {Y : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] {l : Filter α} {h : ∀ a, X → Y a}
  {z z' : OpenPartialHomeomorph X ℂ} {x : X} {r : ℝ} {φ φ' : ∀ a, OpenPartialHomeomorph (Y a) ℂ}
  {U : Set X}

/-- **Changes of converging charts** tend to the change of the limits, with their derivatives. -/
theorem StableMappingClass.Moduli.IsCoordinateLimit.tendsto_deriv
    (hz : IsCoordinateLimit l h z (z x) r φ) (hx : x ∈ z.source)
    (hz' : z' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X) (hx' : x ∈ z'.source) (hU : U ∈ 𝓝 x)
    (hφ' : ∀ᶠ a in l, φ' a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (Y a) ∧ MapsTo (h a) U (φ' a).source)
    (h' : TendstoUniformlyOn (fun a y => φ' a (h a y)) z' l U) :
    Tendsto (fun a => deriv (φ' a ∘ (φ a).symm) (φ a (h a x))) l
      (𝓝 (deriv (z' ∘ z.symm) (z x))) := by
  -- a small disc on which both charts are defined
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((z.continuousAt_symm (z.map_source hx)).preimage_mem_nhds
      (by rw [z.left_inv hx]; exact inter_mem hU (z'.open_source.mem_nhds hx')))
  set ρ := min r ε
  have hρ : 0 < ρ := lt_min hz.pos hε
  have hzρ := hz.mono hρ (min_le_left r ε)
  have hsub : ∀ w ∈ closedBall (z x) ρ, w ∈ z.target ∧ z.symm w ∈ U ∧ z.symm w ∈ z'.source :=
    fun w hw => ⟨hzρ.subset_target hw, hεU (closedBall_subset_closedBall (min_le_right r ε) hw)⟩
  have hcont : ContinuousOn (z' ∘ z.symm) (closedBall (z x) ρ) := fun w hw =>
    ((z'.continuousAt (hsub w hw).2.2).comp (z.continuousAt_symm (hsub w hw).1)).continuousWithinAt
  have hhalf : ball (z x) (ρ / 2) ⊆ closedBall (z x) ρ :=
    ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  -- the changes of charts converge there
  have hlim : TendstoUniformlyOn (fun a => φ' a ∘ (φ a).symm) (z' ∘ z.symm) l
      (ball (z x) (ρ / 2)) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun η hη => ?_
    obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_closedBall (z x) ρ).uniformContinuousOn_of_continuous hcont) (η / 2) (by linarith)
    filter_upwards [hzρ.eventually_chart, Metric.tendstoUniformlyOn_iff.1 hzρ.tendsto δ hδ,
      Metric.tendstoUniformlyOn_iff.1 h' (η / 2) (by linarith)] with a ha h1 h2 w hw
    obtain ⟨_, ⟨v, hv, rfl⟩, hvw⟩ := ha.2.2.2 (mem_image_of_mem _ hw)
    have h3 := h1 v hv
    rw [hvw, (φ a).right_inv (ha.2.2.1 hw), id] at h3
    have h4 := h2 _ (hsub v (ball_subset_closedBall hv)).2.1
    rw [hvw] at h4
    have h5 : dist ((z' ∘ z.symm) w) (z' (z.symm v)) < η / 2 :=
      hδ' w (hhalf hw) v (ball_subset_closedBall hv) (by rwa [dist_comm])
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add h5 h4).trans_eq (add_halves η))
  have hdiff : ∀ᶠ a in l, DifferentiableOn ℂ (φ' a ∘ (φ a).symm) (ball (z x) (ρ / 2)) := by
    filter_upwards [hzρ.eventually_chart, hφ'] with a ha ha' w hw
    obtain ⟨_, ⟨v, hv, rfl⟩, hvw⟩ := ha.2.2.2 (mem_image_of_mem _ hw)
    have h1 := RiemannSurface.differentiableAt_coordinate ha.1 ha'.1
      ((φ a).map_target (ha.2.2.1 hw)) (by
        rw [← hvw]
        exact ha'.2 (hsub v (ball_subset_closedBall hv)).2.1)
    rw [(φ a).right_inv (ha.2.2.1 hw)] at h1
    exact h1.differentiableWithinAt
  have hd := hlim.tendstoLocallyUniformlyOn.deriv hdiff isOpen_ball
  have hlimd : DifferentiableOn ℂ (z' ∘ z.symm) (ball (z x) (ρ / 2)) := fun w hw => by
    have h1 := RiemannSurface.differentiableAt_coordinate hz.mem_atlas hz'
      (z.map_target (hsub w (hhalf hw)).1) (hsub w (hhalf hw)).2.2
    rw [z.right_inv (hsub w (hhalf hw)).1] at h1
    exact h1.differentiableWithinAt
  have hc : z x ∈ ball (z x) (ρ / 2) := mem_ball_self (by linarith)
  refine hd.tendsto_comp ((hlimd.deriv isOpen_ball).continuousOn _ hc) hc ?_
  refine tendsto_nhdsWithin_iff.2 ?_
  have h1 : Tendsto (fun a => φ a (h a x)) l (𝓝 (z x)) := by
    have h2 := hz.tendsto.tendsto_at (mem_ball_self hz.pos)
    simpa only [z.left_inv hx, id] using h2
  exact ⟨h1, h1.eventually (isOpen_ball.mem_nhds hc)⟩

end Surface

namespace RiemannSurface

variable {g n m : ℕ} {C : StableNodalCurve g n} {α : Type*} {D : α → StableNodalCurve g m}
  {l : Filter α} {h : ∀ a, C.carrier → (D a).carrier} {B : Set C.carrier}
  {θ : ∀ a, regularOneForms (D a).node} {θ₀ : regularOneForms C.node}

/-- **Convergence in some charts** near every point is convergence. -/
theorem tendsToForm_iff_exists_charts (H : IsCurveLimit l C.node (fun a => (D a).node) h B) :
    TendsToForm l h B (fun a => (θ a : atlas ℂ (D a).carrier → ℂ → ℂ)) θ₀ ↔
      ∀ x ∉ B, ∃ z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C.carrier, ∃ U ∈ 𝓝 x,
        ∃ φ : ∀ a, OpenPartialHomeomorph (D a).carrier ℂ, x ∈ z.source ∧
          (∀ᶠ a in l, φ a ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω (D a).carrier ∧
            MapsTo (h a) U (φ a).source) ∧
          TendstoUniformlyOn (fun a y => φ a (h a y)) z l U ∧
          Tendsto (fun a => coefficient (φ a) (h a x) (θ a : atlas ℂ (D a).carrier → ℂ → ℂ)) l
            (𝓝 (coefficient z x (θ₀ : atlas ℂ C.carrier → ℂ → ℂ))) := by
  constructor
  · intro hθ x hx
    obtain ⟨z, r, φ, hxz, hz⟩ := H.exists_coordinates x hx
    have hsub : ball (z x) r ⊆ z.target := ball_subset_closedBall.trans hz.subset_target
    refine ⟨z, hz.mem_atlas, z.symm '' ball (z x) r,
      (z.isOpen_image_symm_of_subset_target isOpen_ball hsub).mem_nhds
        ⟨z x, mem_ball_self hz.pos, z.left_inv hxz⟩, φ, hxz,
      hz.eventually_chart.mono fun a ha => ⟨ha.1, ?_⟩, ?_,
      hθ x hx z r φ hxz hz _ fun V hV => .of_forall fun a => mem_image_of_mem _ (mem_of_mem_nhds hV)⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ha.2.1 hw
    · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hz.tendsto ε hε] with a ha
      rintro _ ⟨w, hw, rfl⟩
      rw [z.right_inv (hsub hw)]
      exact ha w hw
  · intro hθ
    have := C.compactSpace
    obtain ⟨p, hp, hpU, hreg⟩ := exists_regularValues_bijective (node := C.node)
      H.finite_special.isClosed.isOpen_compl fun w => by
        obtain ⟨v, hv, hvU⟩ := exists_mem_connectedComponent_notMem H.finite_special w
        exact ⟨v, hvU, hv⟩
    obtain ⟨P⟩ := H.nonempty_poleCoordinates hp fun j => (hpU j).1
    refine tendsToForm_of_tendsto P H isPoleFamily_comp hp hreg.1 fun j => ?_
    obtain ⟨z', hz', U, hU, φ', hxz', hφ', h', hlim⟩ := hθ (p j) (P.notMem_special j)
    have hz := P.isLimit j
    have hx := P.mem_source j
    have h1 := hlim.mul (hz.tendsto_deriv hx hz' hxz' hU hφ' h')
    rw [← coefficient_eq_mul_deriv hz.mem_atlas hz' hx hxz'] at h1
    refine h1.congr' ?_
    filter_upwards [hz.eventually_chart, hφ'] with a ha ha'
    refine (coefficient_eq_mul_deriv ha.1 ha'.1 ?_ (ha'.2 (mem_of_mem_nhds hU)) _).symm
    have h2 := ha.2.1 (mem_ball_self hz.pos)
    simpa only [(P.chart j).left_inv hx] using h2

end RiemannSurface
