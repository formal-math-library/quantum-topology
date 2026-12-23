import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Gluing a handle to a ball

Two smoothly embedded pieces of a manifold, a ball and a handle that lies outside the ball and
touches its boundary sphere along an end disc, cover a neighbourhood of every inner point of that
disc.

## Main results

* `Published2.Attach.eventually_neg`: a function that vanishes on a hyperplane with non-zero
  derivative and is positive on one side of it is negative on the other side.
* `Published2.Attach.eventually_mem`: near an inner point of the end disc every point lies in the
  open ball or in the handle.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

namespace Published2.Attach

/-- A strictly differentiable function `h` with non-zero derivative at `p` that vanishes near `p`
on the hyperplane through `p` where the linear functional `ℓ` is constant, and is positive near `p`
on the side where `ℓ` is smaller, is negative near `p` on the side where `ℓ` is larger. -/
theorem eventually_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {h : E → ℝ}
    {h' : E →L[ℝ] ℝ} {p : E} (hd : HasStrictFDerivAt h h' p) (h0 : h' ≠ 0) {ℓ : E →L[ℝ] ℝ} {u : E}
    (hu : ℓ u = 1) (hz : ∀ᶠ q in 𝓝 p, ℓ q = ℓ p → h q = 0)
    (hpos : ∀ᶠ q in 𝓝 p, ℓ q < ℓ p → 0 < h q) : ∀ᶠ q in 𝓝 p, ℓ p < ℓ q → h q < 0 := by
  have hp : h p = 0 := hz.self_of_nhds rfl
  -- the derivative vanishes on the hyperplane
  have hker : ∀ w, ℓ w = 0 → h' w = 0 := by
    intro w hw
    have hline : HasDerivAt (fun t : ℝ => p + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
    have hcomp : HasDerivAt (fun t : ℝ => h (p + t • w)) (h' w) 0 := by
      have := (show HasFDerivAt h h' (p + (0 : ℝ) • w) by simpa using hd.hasFDerivAt)
      exact this.comp_hasDerivAt (0 : ℝ) hline
    have hev : (fun t : ℝ => h (p + t • w)) =ᶠ[𝓝 0] fun _ => 0 := by
      have ht : Tendsto (fun t : ℝ => p + t • w) (𝓝 0) (𝓝 p) := by
        simpa using hline.continuousAt.tendsto
      filter_upwards [ht.eventually hz] with t h1
      exact h1 (by simp [hw])
    exact hcomp.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  have hne : h' u ≠ 0 := by
    intro hu0
    refine h0 (ContinuousLinearMap.ext fun x => ?_)
    have h1 := hker (x - ℓ x • u) (by simp [hu])
    simpa [hu0] using h1
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 (by rintro rfl; simp at hu)
  obtain ⟨ε, hε, hεu⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * ‖u‖ < |h' u| := by
    refine ⟨|h' u| / (2 * ‖u‖), by positivity, ?_⟩
    have := abs_pos.2 hne
    field_simp
    linarith
  have hest := hd.isLittleO.def hε
  -- the point of the hyperplane below `q`
  have hproj : Tendsto (fun q => (q, q - (ℓ q - ℓ p) • u)) (𝓝 p) (𝓝 (p, p)) := by
    have hc : Continuous fun q => (q, q - (ℓ q - ℓ p) • u) := by fun_prop
    simpa using hc.tendsto p
  have hkey : ∀ᶠ q in 𝓝 p, |h q - (ℓ q - ℓ p) * h' u| ≤ ε * (|ℓ q - ℓ p| * ‖u‖) := by
    have hz' : ∀ᶠ q in 𝓝 p, h (q - (ℓ q - ℓ p) • u) = 0 := by
      have ht : Tendsto (fun q => q - (ℓ q - ℓ p) • u) (𝓝 p) (𝓝 p) := by
        have hc : Continuous fun q => q - (ℓ q - ℓ p) • u := by fun_prop
        simpa using hc.tendsto p
      filter_upwards [ht.eventually hz] with q h1
      exact h1 (by simp [hu])
    filter_upwards [hproj.eventually hest, hz'] with q h1 h2
    simpa [h2, norm_smul] using h1
  have hneg : h' u < 0 := by
    by_contra hcon
    have hu' : 0 < h' u := lt_of_le_of_ne (not_lt.1 hcon) hne.symm
    have ht : Tendsto (fun s : ℝ => p - s • u) (𝓝[>] 0) (𝓝 p) := by
      have hc : Continuous fun s : ℝ => p - s • u := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨s, ⟨h1, h2⟩, hs⟩ := (((ht.eventually hkey).and (ht.eventually hpos)).and
      self_mem_nhdsWithin).exists
    have hs' : (0 : ℝ) < s := hs
    have hl : ℓ (p - s • u) - ℓ p = -s := by simp [hu]
    have h3 := h2 (by linarith)
    rw [hl, abs_neg, abs_of_pos hs'] at h1
    have h4 := (abs_le.1 h1).2
    rw [abs_of_pos hu'] at hεu
    nlinarith
  filter_upwards [hkey] with q h1 hq
  have hs : 0 < ℓ q - ℓ p := sub_pos.2 hq
  rw [abs_of_pos hs] at h1
  have h4 := (abs_le.1 h1).2
  rw [abs_of_neg hneg] at hεu
  nlinarith

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A ball `f` and a handle `g` in a Hausdorff manifold such that an end disc of the handle lies on
the boundary sphere of the ball and the rest of the handle lies outside the ball: near an inner
point of the end disc every point lies in the open ball or in the handle without its side wall. -/
theorem eventually_mem [T2Space M] {f g : EuclideanSpace ℝ (Fin 3) → M}
    {x p : EuclideanSpace ℝ (Fin 3)} {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hf : IsLocalDiffeomorphOn (𝓡 3) I ∞ f (closedBall 0 1)) (hfi : InjOn f (closedBall 0 1))
    (hg : IsLocalDiffeomorphAt (𝓡 3) I ∞ g p) (hp : p 0 = σ) (hp' : p 1 ^ 2 + p 2 ^ 2 < 1)
    (hx : x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hfg : f x = g p)
    (hend : ∀ q : EuclideanSpace ℝ (Fin 3), q 0 = σ → q 1 ^ 2 + q 2 ^ 2 < 1 →
      g q ∈ f '' sphere 0 1)
    (hside : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < 1 → q 1 ^ 2 + q 2 ^ 2 < 1 →
      g q ∉ f '' closedBall 0 1) :
    ∀ᶠ m in 𝓝 (g p), m ∈ f '' ball 0 1 ∪ g '' {q | |q 0| ≤ 1 ∧ q 1 ^ 2 + q 2 ^ 2 < 1} := by
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hxc : x ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 := sphere_subset_closedBall hx
  have hfx : IsLocalDiffeomorphAt (𝓡 3) I ∞ f x := hf ⟨x, hxc⟩
  have hn : ‖x‖ = 1 := by simpa using hx
  have hinf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  -- the local inverses
  have hφx : hfx.localInverse (f x) = x := hfx.localInverse_eqOn_left hfx.localInverse_mem_target
  have hγp : hg.localInverse (g p) = p := hg.localInverse_eqOn_left hg.localInverse_mem_target
  have hgc : ContinuousAt g p := hg.contMDiffAt.continuousAt
  have hφd : ContMDiffAt I (𝓡 3) ∞ hfx.localInverse (g p) := hfg ▸ hfx.localInverse_contMDiffAt
  have hψd : ContDiffAt ℝ ∞ (hfx.localInverse ∘ g) p :=
    contMDiffAt_iff_contDiffAt.1 (hφd.comp p hg.contMDiffAt)
  have hψp : (hfx.localInverse ∘ g) p = x := by
    change hfx.localInverse (g p) = x
    rw [← hfg, hφx]
  have hhd : ContDiffAt ℝ ∞ (fun q => ‖(hfx.localInverse ∘ g) q‖ ^ 2 - 1) p :=
    (hψd.norm_sq ℝ).sub contDiffAt_const
  -- near `p` the map `g` takes values in the domain of the inverse of `f`
  have hsrc : ∀ᶠ q in 𝓝 p, g q ∈ hfx.localInverse.source := by
    refine hgc.eventually (hfx.localInverse_open_source.mem_nhds ?_)
    exact hfg ▸ hfx.localInverse_mem_source
  have hdisc : ∀ᶠ q in 𝓝 p, q 1 ^ 2 + q 2 ^ 2 < 1 := by
    have hc : Continuous fun q : EuclideanSpace ℝ (Fin 3) => q 1 ^ 2 + q 2 ^ 2 := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const hp'
  have hgt : ∀ᶠ q in 𝓝 p, -1 < σ * q 0 := by
    have hc : Continuous fun q : EuclideanSpace ℝ (Fin 3) => σ * q 0 := by fun_prop
    refine continuousAt_const.eventually_lt hc.continuousAt ?_
    rw [hp, hσσ]
    norm_num
  have habs : ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| = |σ * q 0| := fun q => by
    rcases hσ with rfl | rfl <;> simp
  -- points of the sphere that `g` reaches near `p` are near `x`
  have hnear : ∀ᶠ q in 𝓝 p, ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1, f y = g q →
      y ∈ hfx.localInverse.target := by
    have hcpt : IsCompact (f '' (closedBall 0 1 \ hfx.localInverse.target)) := by
      refine ((isCompact_closedBall _ _).diff hfx.localInverse.open_target).image_of_continuousOn ?_
      exact fun y hy => (hf ⟨y, hy.1⟩).contMDiffAt.continuousAt.continuousWithinAt
    have hnot : g p ∉ f '' (closedBall 0 1 \ hfx.localInverse.target) := by
      rintro ⟨y, ⟨hy, hy'⟩, h⟩
      exact hy' (hfi hy hxc (h.trans hfg.symm) ▸ hfx.localInverse_mem_target)
    filter_upwards [hgc.eventually (hcpt.isClosed.isOpen_compl.mem_nhds hnot)] with q h y hy hq
    by_contra hcon
    exact h ⟨y, ⟨hy, hcon⟩, hq⟩
  have hderiv : fderiv ℝ (fun q => ‖(hfx.localInverse ∘ g) q‖ ^ 2 - 1) p ≠ 0 := by
    intro h0
    have hθ : DifferentiableAt ℝ (hg.localInverse ∘ f) x := by
      have h1 : ContMDiffAt I (𝓡 3) ∞ hg.localInverse (f x) := hfg ▸ hg.localInverse_contMDiffAt
      exact (contMDiffAt_iff_contDiffAt.1 (h1.comp x hfx.contMDiffAt)).differentiableAt hinf
    have hline : HasDerivAt (fun t : ℝ => x + t • x) x 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const x).const_add x
    have hθx : (hg.localInverse ∘ f) x = p := by
      change hg.localInverse (f x) = p
      rw [hfg, hγp]
    have h1 : HasDerivAt (fun t : ℝ => (hg.localInverse ∘ f) (x + t • x))
        (fderiv ℝ (hg.localInverse ∘ f) x x) 0 := by
      have := (show HasFDerivAt (hg.localInverse ∘ f) (fderiv ℝ (hg.localInverse ∘ f) x)
        (x + (0 : ℝ) • x) by simpa using hθ.hasFDerivAt)
      exact this.comp_hasDerivAt (0 : ℝ) hline
    have h2 : HasDerivAt (fun t : ℝ => ‖(hfx.localInverse ∘ g)
        ((hg.localInverse ∘ f) (x + t • x))‖ ^ 2 - 1) 0 0 := by
      have h3 : HasFDerivAt (fun q => ‖(hfx.localInverse ∘ g) q‖ ^ 2 - 1)
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ((hg.localInverse ∘ f) (x + (0 : ℝ) • x)) := by
        rw [zero_smul, add_zero, hθx, ← h0]
        exact (hhd.differentiableAt hinf).hasFDerivAt
      exact h3.comp_hasDerivAt (0 : ℝ) h1
    have h3 : (fun t : ℝ => ‖(hfx.localInverse ∘ g) ((hg.localInverse ∘ f) (x + t • x))‖ ^ 2 - 1)
        =ᶠ[𝓝 0] fun t => (1 + t) ^ 2 - 1 := by
      have ht : Tendsto (fun t : ℝ => x + t • x) (𝓝 0) (𝓝 x) := by
        simpa using hline.continuousAt.tendsto
      have h4 : ∀ᶠ y in 𝓝 x, f y ∈ hg.localInverse.source :=
        hfx.contMDiffAt.continuousAt.eventually
          (hg.localInverse_open_source.mem_nhds (hfg ▸ hg.localInverse_mem_source))
      have h5 : ∀ᶠ y in 𝓝 x, y ∈ hfx.localInverse.target :=
        hfx.localInverse.open_target.mem_nhds hfx.localInverse_mem_target
      filter_upwards [ht.eventually h4, ht.eventually h5] with t h6 h7
      have h8 : (hfx.localInverse ∘ g) ((hg.localInverse ∘ f) (x + t • x)) = x + t • x := by
        change hfx.localInverse (g (hg.localInverse (f (x + t • x)))) = _
        rw [hg.localInverse_right_inv h6]
        exact hfx.localInverse_eqOn_left h7
      have h9 : x + t • x = (1 + t) • x := by rw [add_smul, one_smul]
      rw [h8, h9, norm_smul, hn, mul_one, Real.norm_eq_abs, sq_abs]
    have h4 : HasDerivAt (fun t : ℝ => (1 + t) ^ 2 - 1) 2 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_add 1).pow 2).sub_const 1
      simpa using this
    exact two_ne_zero (h4.unique (h2.congr_of_eventuallyEq h3.symm))
  -- the side of the sphere on which `g` lies
  have hmain := eventually_neg (ℓ := σ • EuclideanSpace.proj 0) (u := EuclideanSpace.single 0 σ)
    (ContDiffAt.hasStrictFDerivAt hhd hinf) hderiv (by simp [hσσ]) (by
      filter_upwards [hdisc, hnear] with q h1 h2 h3
      have h4 : q 0 = σ := by
        have h5 : σ * q 0 = σ * p 0 := by simpa using h3
        rw [hp] at h5
        rcases hσ with rfl | rfl <;> linarith
      obtain ⟨y, hy, hyq⟩ := hend q h4 h1
      have h6 : (hfx.localInverse ∘ g) q = y := by
        change hfx.localInverse (g q) = y
        rw [← hyq]
        exact hfx.localInverse_eqOn_left (h2 y (sphere_subset_closedBall hy) hyq)
      have h7 : ‖y‖ = 1 := by simpa using hy
      change ‖(hfx.localInverse ∘ g) q‖ ^ 2 - 1 = 0
      rw [h6, h7]
      norm_num) (by
      filter_upwards [hdisc, hsrc, hgt] with q h1 h2 h3 h4
      have h5 : σ * q 0 < 1 := by
        have h6 : σ * q 0 < σ * p 0 := by simpa using h4
        rwa [hp, hσσ] at h6
      by_contra hcon
      refine hside q ((habs q).trans_lt (abs_lt.2 ⟨h3, h5⟩)) h1
        ⟨(hfx.localInverse ∘ g) q, ?_, hfx.localInverse_right_inv h2⟩
      have h6 : ‖(hfx.localInverse ∘ g) q‖ ^ 2 - 1 ≤ 0 := not_lt.1 hcon
      rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg ((hfx.localInverse ∘ g) q)])
  have hall : ∀ᶠ q in 𝓝 p,
      g q ∈ f '' ball 0 1 ∪ g '' {q | |q 0| ≤ 1 ∧ q 1 ^ 2 + q 2 ^ 2 < 1} := by
    filter_upwards [hmain, hdisc, hsrc, hgt] with q h1 h2 h3 h4
    by_cases h5 : σ * q 0 ≤ 1
    · exact Or.inr ⟨q, ⟨(habs q).trans_le (abs_le.2 ⟨h4.le, h5⟩), h2⟩, rfl⟩
    · have h6 : ‖(hfx.localInverse ∘ g) q‖ ^ 2 - 1 < 0 := by
        refine h1 ?_
        have : σ * p 0 < σ * q 0 := by rw [hp, hσσ]; exact not_le.1 h5
        simpa using this
      refine Or.inl ⟨(hfx.localInverse ∘ g) q, ?_, hfx.localInverse_right_inv h3⟩
      rw [mem_ball_zero_iff]
      nlinarith [norm_nonneg ((hfx.localInverse ∘ g) q)]
  have hγc : Tendsto hg.localInverse (𝓝 (g p)) (𝓝 p) := by
    have := hg.localInverse_contMDiffAt.continuousAt.tendsto
    rwa [hγp] at this
  filter_upwards [hγc.eventually hall,
    hg.localInverse_open_source.mem_nhds hg.localInverse_mem_source] with m h1 h2
  rwa [hg.localInverse_right_inv h2] at h1

end Published2.Attach
