/-
Pull-backs of converging differentials.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.PullForm
import Canon.Lemmas.GromovWitten.Hodge.PullbackLimit

/-!
# Pull-backs of converging differentials

Let surfaces converge by maps that are restrictions of maps of larger surfaces.  If differentials on
the larger surfaces converge, then so do their pull-backs.

## Main results

* `RiemannSurface.TendsToForm.pullForm`
* `RiemannSurface.TendsToForm.tendsto_apply`: differentials on one surface.
-/

open Filter Set Topology Metric StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace RiemannSurface

section

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y]

/-- The coefficient of a differential in the preferred chart. -/
theorem coefficient_chartAt (θ : atlas ℂ X → ℂ → ℂ) (x : X) : coefficient (chartAt ℂ x) x θ =
    θ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ (chartAt ℂ x x) := by
  have h : chartAt ℂ x ∘ (chartAt ℂ x).symm =ᶠ[𝓝 (chartAt ℂ x x)] id :=
    (chartAt ℂ x).eventually_right_inverse (mem_chart_target ℂ x)
  rw [coefficient_apply, h.deriv_eq, deriv_id, mul_one]

/-- The pull-back of a differential is its pull-back at every point. -/
theorem isPullbackAt_pullForm (i : X → Y) (θ : atlas ℂ Y → ℂ → ℂ) (x : X) :
    IsPullbackAt i (pullForm i θ) θ x := by
  have h (y : Y) (hy : y = i x) : θ ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ (chartAt ℂ y y) *
      deriv (chartAt ℂ y ∘ i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) =
        coefficient (chartAt ℂ (i x)) (i x) θ *
          deriv (chartAt ℂ (i x) ∘ i ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
    rw [hy, coefficient_chartAt]
  rw [IsPullbackAt, coefficient_chartAt, pullForm_apply, indicator_of_mem (mem_chart_target ℂ x),
    tensorAlong, zpow_one]
  exact h _ (congrArg i ((chartAt ℂ x).left_inv (mem_chart_source ℂ x)))

/-- The coefficient of a differential in a chart. -/
theorem coefficient_of_mem_formsOn {U : Set X} {θ : atlas ℂ X → ℂ → ℂ} (hθ : θ ∈ formsOn U)
    (e : atlas ℂ X) {z : ℂ} (hz : z ∈ e.1.target) : coefficient e.1 (e.1.symm z) θ = θ e z := by
  rw [(hθ ⟨_, chart_mem_atlas ℂ (e.1.symm z)⟩ e).2.2 z ⟨hz, mem_chart_source ℂ (e.1.symm z)⟩,
    coefficient_apply, e.1.right_inv hz]
  rfl

end

/-- Differentials on one surface that converge do so in every chart. -/
theorem TendsToForm.tendsto_apply {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] {α : Type*} {l : Filter α} {B : Set X} {θ : α → atlas ℂ X → ℂ → ℂ}
    {θ₀ : atlas ℂ X → ℂ → ℂ} (H : TendsToForm l (fun _ => id) B θ θ₀) {U : α → Set X} {U₀ : Set X}
    (hθ : ∀ a, θ a ∈ formsOn (U a)) (hθ₀ : θ₀ ∈ formsOn U₀) (e : atlas ℂ X) {z : ℂ}
    (hz : z ∈ e.1.target) (hzB : e.1.symm z ∉ B) : Tendsto (fun a => θ a e z) l (𝓝 (θ₀ e z)) := by
  obtain ⟨r, hr, hre⟩ := nhds_basis_closedBall.mem_iff.1 (e.1.open_target.mem_nhds hz)
  have he : e.1 ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω X := IsManifold.subset_maximalAtlas e.2
  have hb : ball z r ⊆ e.1.target := ball_subset_closedBall.trans hre
  have h1 := H _ hzB e.1 r (fun _ => e.1) (e.1.map_target hz) (by
    rw [e.1.right_inv hz]
    exact ⟨he, hr, hre, .of_forall fun _ => ⟨he, fun w hw => e.1.map_target (hb hw),
      (ball_subset_ball (by linarith)).trans hb, (image_id _).symm ▸ image_mono
        (ball_subset_ball (by linarith))⟩, tendstoUniformlyOn_iff.2 fun ε hε => .of_forall
          fun _ w hw => by rwa [id, id, e.1.right_inv (hb hw), dist_self]⟩) (fun _ => e.1.symm z)
    fun V hV => .of_forall fun _ => ⟨_, mem_of_mem_nhds hV, rfl⟩
  rw [coefficient_of_mem_formsOn hθ₀ e hz] at h1
  exact h1.congr fun a => coefficient_of_mem_formsOn (hθ a) e hz

variable {X X' : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  [TopologicalSpace X'] [ChartedSpace ℂ X'] [RiemannSurface X'] {α : Type*} {Y Y' : α → Type*}
  [∀ a, TopologicalSpace (Y a)] [∀ a, ChartedSpace ℂ (Y a)] [∀ a, RiemannSurface (Y a)]
  [∀ a, Nonempty (Y a)] [∀ a, TopologicalSpace (Y' a)] [∀ a, ChartedSpace ℂ (Y' a)]
  [∀ a, RiemannSurface (Y' a)] {l : Filter α} {h : ∀ a, X → Y a} {h' : ∀ a, X' → Y' a} {B : Set X'}
  {i : X → X'} {k : ∀ a, Y a → Y' a}

/-- **Pull-backs of converging differentials converge**, for open embeddings which commute with the
maps by which the surfaces converge. -/
theorem TendsToForm.pullForm {θ : ∀ a, atlas ℂ (Y' a) → ℂ → ℂ} {θ₀ : atlas ℂ X' → ℂ → ℂ}
    (hθ : TendsToForm l h' B θ θ₀) (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) (he : IsOpenEmbedding i)
    (hk : ∀ a, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (k a)) (hke : ∀ a, IsOpenEmbedding (k a))
    (hki : ∀ a x, h' a (i x) = k a (h a x)) :
    TendsToForm l h (i ⁻¹' B) (fun a => RiemannSurface.pullForm (k a) (θ a))
      (RiemannSurface.pullForm i θ₀) := by
  intro x hx z r φ hxz hz y hy
  have hz' := hz.image hi he hk hke hki
  rw [← imageCoordinate_apply he] at hz'
  have h1 := hθ (i x) hx _ _ _ ((apply_mem_source_imageCoordinate he _).2 hxz) hz'
    (fun a => k a (y a)) fun V hV => (hy _ (he.continuous.continuousAt.preimage_mem_nhds hV)).mono
      fun a ⟨v, hv, hva⟩ => ⟨i v, hv, by rw [hki, hva]⟩
  rw [(isPullbackAt_pullForm i θ₀ x).coefficient_eq hi hz.mem_atlas
    (imageCoordinate_mem he _ hi hz.mem_atlas) hxz ((apply_mem_source_imageCoordinate he _).2 hxz)
    (.of_forall fun y => imageCoordinate_apply he _ y)]
  refine h1.congr' ?_
  filter_upwards [hz.eventually_chart, hy _ (z.isOpen_inter_preimage isOpen_ball |>.mem_nhds
    ⟨hxz, mem_ball_self hz.pos⟩)] with a hc ⟨v, hv, hva⟩
  have hs : y a ∈ (φ a).source := by
    have h2 : h a (z.symm (z v)) ∈ (φ a).source := hc.2.1 hv.2
    rwa [z.left_inv hv.1, hva] at h2
  exact ((isPullbackAt_pullForm (k a) (θ a) (y a)).coefficient_eq (hk a) hc.1
    (imageCoordinate_mem (hke a) _ (hk a) hc.1) hs
    ((apply_mem_source_imageCoordinate (hke a) _).2 hs)
    (.of_forall fun y => imageCoordinate_apply (hke a) _ y)).symm

end RiemannSurface
