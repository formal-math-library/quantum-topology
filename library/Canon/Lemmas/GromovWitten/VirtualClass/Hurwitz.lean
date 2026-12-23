/-
Solutions of equations between converging holomorphic functions converge.
-/
import Canon.Lemmas.RiemannSurface.SphereCharts
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Geometry.Manifold.Complex
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Hurwitz's theorem with moving values

Let holomorphic functions `G a` on a surface converge uniformly near `x` to a function `g` that is
not constant there, and let the numbers `p a` converge to `g x`.  Then `G a` takes the value `p a`
at points that tend to `x`.

## Main results

* `GromovWitten.exists_mem_ball_eq`: a holomorphic function on a disc that is nearer to a number at
  the centre than on the boundary takes this value.
* `GromovWitten.exists_tendsto_eq`: the theorem.
-/

open Filter Metric Set Topology
open scoped Manifold

namespace GromovWitten

/-- A holomorphic function on a disc that is nearer to the number `p` at the centre than on the
boundary takes the value `p`. -/
theorem exists_mem_ball_eq {f : ℂ → ℂ} {z₀ p : ℂ} {r m : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball z₀ r)) (h₀ : ‖f z₀ - p‖ < m)
    (h : ∀ z ∈ sphere z₀ r, m ≤ ‖f z - p‖) : ∃ z ∈ ball z₀ r, f z = p := by
  by_contra! hne
  have hm : 0 < m := (norm_nonneg _).trans_lt h₀
  have hcl : ∀ z ∈ closure (ball z₀ r), f z - p ≠ 0 := fun z hz => by
    rw [closure_ball z₀ hr.ne', ← ball_union_sphere] at hz
    rcases hz with hz | hz
    · exact sub_ne_zero.2 (hne z hz)
    · exact norm_pos_iff.1 (hm.trans_le (h z hz))
  have key := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    ((hf.sub_const p).inv hcl) (C := m⁻¹) (fun z hz => by
      rw [frontier_ball z₀ hr.ne'] at hz
      rw [Pi.inv_apply, norm_inv]
      exact inv_anti₀ hm (h z hz)) (subset_closure (mem_ball_self hr))
  rw [Pi.inv_apply, norm_inv] at key
  exact absurd ((inv_le_inv₀ (norm_pos_iff.2 (hcl _ (subset_closure (mem_ball_self hr)))) hm).1 key)
    (not_le.2 h₀)

variable {α X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]

/-- **Hurwitz's theorem** with moving values.  The functions are not constant near the solutions. -/
theorem exists_tendsto_eq {l : Filter α} {G : α → X → ℂ} {g : X → ℂ} {x : X} {K : Set X}
    (hK : K ∈ 𝓝 x) (hG : ∀ᶠ a in l, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G a) K) (hg : ContinuousOn g K)
    (h : TendstoUniformlyOn G g l K) (hne : ∀ᶠ y in 𝓝[≠] x, g y ≠ g x) {p : α → ℂ}
    (hp : Tendsto p l (𝓝 (g x))) :
    ∃ y : α → X, Tendsto y l (𝓝 x) ∧ ∀ᶠ a in l, G a (y a) = p a ∧
      ∃ z ∈ connectedComponent (y a), G a z ≠ p a := by
  classical
  set φ := chartAt ℂ x
  have hx : x ∈ φ.source := mem_chart_source ℂ x
  have hφx : φ.symm (φ x) = x := φ.left_inv hx
  have hc : ContinuousAt φ.symm (φ x) := φ.continuousAt_symm (φ.map_source hx)
  -- a closed disc in which everything is defined
  obtain ⟨R, hR, hRt⟩ : ∃ R > 0, closedBall (φ x) R ⊆ φ.target ∩ φ.symm ⁻¹' K ∩
      {z | z ≠ φ x → g (φ.symm z) ≠ g x} := by
    refine nhds_basis_closedBall.mem_iff.1 (inter_mem (inter_mem (φ.open_target.mem_nhds
      (φ.map_source hx)) (hc.preimage_mem_nhds (by rwa [hφx]))) ?_)
    have h1 := eventually_nhdsWithin_iff.1 hne
    rw [← hφx] at h1
    filter_upwards [hc.eventually h1, φ.open_target.mem_nhds (φ.map_source hx)] with z hz hzt hzx
    have h2 := hz fun he => hzx (φ.symm.injOn hzt (φ.map_source hx) he)
    rwa [hφx] at h2
  have hcont : ContinuousOn (g ∘ φ.symm) (closedBall (φ x) R) :=
    hg.comp (φ.continuousOn_symm.mono fun z hz => (hRt hz).1.1) fun z hz => (hRt hz).1.2
  have hdiff : ∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (G a) K →
      DifferentiableOn ℂ (G a ∘ φ.symm) (ball (φ x) R) := fun a ha =>
    mdifferentiableOn_iff_differentiableOn.1 (ha.comp ((mdifferentiableOn_atlas_symm
      (chart_mem_atlas ℂ x)).mono fun z hz => (hRt (ball_subset_closedBall hz)).1.1)
      fun z hz => (hRt (ball_subset_closedBall hz)).1.2)
  -- solutions in small discs
  have hsol : ∀ r > 0, r < R → ∀ᶠ a in l, ∃ z ∈ ball (φ x) r, G a (φ.symm z) = p a := by
    intro r hr hrR
    have hsub : closedBall (φ x) r ⊆ ball (φ x) R := closedBall_subset_ball hrR
    obtain ⟨z₁, hz₁, hmin⟩ := (isCompact_sphere (φ x) r).exists_isMinOn
      (NormedSpace.sphere_nonempty.2 hr.le) ((hcont.sub (continuousOn_const (c := g x))).norm.mono
        (sphere_subset_closedBall.trans (closedBall_subset_closedBall hrR.le)))
    set m := ‖g (φ.symm z₁) - g x‖
    have hm : 0 < m := norm_pos_iff.2 (sub_ne_zero.2 ((hRt (closedBall_subset_closedBall hrR.le
      (sphere_subset_closedBall hz₁))).2 (ne_of_mem_sphere hz₁ hr.ne')))
    filter_upwards [hG, Metric.tendstoUniformlyOn_iff.1 h (m / 4) (by positivity),
      Metric.tendsto_nhds.1 hp (m / 4) (by positivity)] with a ha hga hpa
    have hxK : x ∈ K := mem_of_mem_nhds hK
    refine exists_mem_ball_eq (m := m / 2) hr ((hdiff a ha).diffContOnCl_ball hsub) ?_
      fun z hz => ?_
    · rw [hφx, ← dist_eq_norm]
      have h1 := hga x hxK
      rw [dist_comm] at h1
      rw [dist_comm] at hpa
      linarith [dist_triangle (G a x) (g x) (p a)]
    · have h1 : m ≤ ‖g (φ.symm z) - g x‖ := hmin hz
      have h2 := hga (φ.symm z) (hRt (closedBall_subset_closedBall hrR.le
        (sphere_subset_closedBall hz))).1.2
      change m / 2 ≤ ‖G a (φ.symm z) - p a‖
      rw [← dist_eq_norm] at h1 ⊢
      linarith [dist_triangle4 (g (φ.symm z)) (G a (φ.symm z)) (p a) (g x)]
  -- the nearest solutions converge
  have hnear : ∀ᶠ a in l, ∃ z ∈ ball (φ x) R, G a (φ.symm z) = p a ∧
      ∀ w ∈ closedBall (φ x) (R / 2), G a (φ.symm w) = p a → dist z (φ x) ≤ dist w (φ x) := by
    filter_upwards [hG, hsol (R / 2) (half_pos hR) (half_lt_self hR)] with a ha ⟨w, hw, hwa⟩
    have hsub : closedBall (φ x) (R / 2) ⊆ ball (φ x) R := closedBall_subset_ball (half_lt_self hR)
    have hS : IsCompact (closedBall (φ x) (R / 2) ∩ (G a ∘ φ.symm) ⁻¹' {p a}) :=
      (isCompact_closedBall _ _).of_isClosed_subset (((hdiff a ha).continuousOn.mono
        hsub).preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton)
          inter_subset_left
    obtain ⟨z, hz, hzmin⟩ := hS.exists_isMinOn ⟨w, ball_subset_closedBall hw, hwa⟩
      (f := fun z => dist z (φ x)) (by fun_prop)
    exact ⟨z, hsub hz.1, hz.2, fun v hv hva => hzmin ⟨hv, hva⟩⟩
  refine ⟨fun a => if h : ∃ z ∈ ball (φ x) R, G a (φ.symm z) = p a ∧
      ∀ w ∈ closedBall (φ x) (R / 2), G a (φ.symm w) = p a → dist z (φ x) ≤ dist w (φ x)
    then φ.symm h.choose else x, ?_, ?_⟩
  · have hz : Tendsto (fun a => if h : ∃ z ∈ ball (φ x) R, G a (φ.symm z) = p a ∧
        ∀ w ∈ closedBall (φ x) (R / 2), G a (φ.symm w) = p a → dist z (φ x) ≤ dist w (φ x)
        then h.choose else φ x) l (𝓝 (φ x)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hsol (min ε (R / 2)) (by positivity) ((min_le_right _ _).trans_lt
        (half_lt_self hR)), hnear] with a ⟨w, hw, hwa⟩ ha
      rw [dif_pos ha]
      refine (ha.choose_spec.2.2 w (ball_subset_closedBall (ball_subset_ball (min_le_right _ _) hw))
        hwa).trans_lt ((mem_ball.1 hw).trans_le (min_le_left _ _))
    have h1 := hc.tendsto.comp hz
    rw [hφx] at h1
    refine h1.congr fun a => ?_
    rw [Function.comp_apply]
    split_ifs
    · rfl
    · exact hφx
  · have hz : φ x + (R / 2 : ℝ) ∈ ball (φ x) R := by
      simpa [abs_of_pos hR] using hR
    have hne' : g (φ.symm (φ x + (R / 2 : ℝ))) ≠ g x :=
      (hRt (ball_subset_closedBall hz)).2 (by simpa using hR.ne')
    filter_upwards [hnear, ((h.tendsto_at (hRt (ball_subset_closedBall hz)).1.2).sub
      hp).eventually_ne (sub_ne_zero.2 hne')] with a ha hza
    rw [dif_pos ha]
    exact ⟨ha.choose_spec.2.1, _, ((convex_ball (φ x) R).isPreconnected.image φ.symm
      (φ.continuousOn_symm.mono fun z hz => (hRt (ball_subset_closedBall hz)).1.1)
        ).subset_connectedComponent (mem_image_of_mem _ ha.choose_spec.1) (mem_image_of_mem _ hz),
          sub_ne_zero.1 hza⟩

end GromovWitten
