/-
Limits of vector valued functions with one simple pole.
-/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Limits of functions with one simple pole

Let functions of a disc be holomorphic off one point, where they have a simple pole and a part of
their coordinates has a limit.  If these points converge and the functions converge locally
uniformly off the limit point, then the limit has at most a simple pole there, and its residue and
the limit of the part of its coordinates are the limits of those of the functions.

## Main definitions

* `SymplecticKhovanov.HasSimplePole ℓ f a r b`: the function `f` has at most a simple pole at `a`,
  with the residue `r`, and `ℓ ∘ f` has the limit `b` there.

## Main results

* `SymplecticKhovanov.exists_tendstoUniformlyOn_closedBall`: holomorphic functions of a disc that
  converge uniformly on the boundary converge uniformly.
* `SymplecticKhovanov.exists_hasSimplePole_of_tendsto`: the limit has a simple pole.
-/

open Set Metric Filter Complex
open scoped Topology

noncomputable section

namespace SymplecticKhovanov

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F]

/-- Holomorphic functions of a disc that converge uniformly on the boundary converge uniformly. -/
theorem exists_tendstoUniformlyOn_closedBall [CompleteSpace E] {f : ℕ → ℂ → E} {g : ℂ → E} {c : ℂ}
    {r : ℝ} (hr : 0 < r) (hf : ∀ᶠ n in atTop, DiffContOnCl ℂ (f n) (ball c r))
    (hg : TendstoUniformlyOn f g atTop (sphere c r)) :
    ∃ h : ℂ → E, DiffContOnCl ℂ h (ball c r) ∧ TendstoUniformlyOn f h atTop (closedBall c r) := by
  have hcauchy : UniformCauchySeqOn f atTop (closedBall c r) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.1 hg.uniformCauchySeqOn (ε / 2) (half_pos hε)
    obtain ⟨N', hN'⟩ := eventually_atTop.1 hf
    refine ⟨max N N', fun m hm n hn z hz => ?_⟩
    rw [dist_eq_norm]
    refine (norm_le_of_forall_mem_frontier_norm_le (f := fun z => f m z - f n z) isBounded_ball
      ((hN' m ((le_max_right _ _).trans hm)).sub (hN' n ((le_max_right _ _).trans hn)))
      (C := ε / 2) (fun w hw => ?_) (by rwa [closure_ball c hr.ne'])).trans_lt (half_lt_self hε)
    rw [← dist_eq_norm]
    exact (hN m ((le_max_left _ _).trans hm) n ((le_max_left _ _).trans hn) w
      (by rwa [frontier_ball c hr.ne'] at hw)).le
  have hex : ∀ z ∈ closedBall c r, ∃ w, Tendsto (fun n => f n z) atTop (𝓝 w) := fun z hz =>
    cauchySeq_tendsto_of_complete (hcauchy.cauchySeq hz)
  choose! h hh using hex
  have hu := hcauchy.tendstoUniformlyOn_of_tendsto hh
  refine ⟨h, ⟨?_, ?_⟩, hu⟩
  · exact ((hu.mono ball_subset_closedBall).tendstoLocallyUniformlyOn).differentiableOn
      (hf.mono fun n hn => hn.differentiableOn) isOpen_ball
  · rw [closure_ball c hr.ne']
    refine hu.continuousOn (hf.mono fun n hn => ?_).frequently
    have := hn.continuousOn
    rwa [closure_ball c hr.ne'] at this

/-- The function `f` has at most a simple pole at `a`, with the residue `r`, and `ℓ ∘ f` has the
limit `b` there. -/
structure HasSimplePole (ℓ : E →L[ℂ] F) (f : ℂ → E) (a : ℂ) (r : E) (b : F) : Prop where
  residue : Tendsto (fun z => (z - a) • f z) (𝓝[≠] a) (𝓝 r)
  regular : Tendsto (fun z => ℓ (f z)) (𝓝[≠] a) (𝓝 b)

/-- Functions of a disc that are holomorphic off one point and have a limit there, and that converge
locally uniformly off the limit of these points: the limit function has a limit at this point, and
it is the limit of the limits. -/
theorem exists_tendsto_of_tendsto [CompleteSpace E] {f : ℕ → ℂ → E} {g : ℂ → E} {a : ℕ → ℂ} {c : ℂ}
    {ρ : ℝ} (hρ : 0 < ρ) (ha : Tendsto a atTop (𝓝 c))
    (hf : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (ball c ρ \ {a n})) {r : ℕ → E}
    (hr : ∀ n, Tendsto (f n) (𝓝[≠] a n) (𝓝 (r n)))
    (hg : TendstoLocallyUniformlyOn f g atTop (ball c ρ \ {c})) :
    ∃ b, Tendsto g (𝓝[≠] c) (𝓝 b) ∧ Tendsto r atTop (𝓝 b) := by
  have hρ2 : 0 < ρ / 2 := half_pos hρ
  have hsub : closedBall c (ρ / 2) ⊆ ball c ρ := closedBall_subset_ball (half_lt_self hρ)
  have hev : ∀ᶠ n in atTop, a n ∈ ball c (ρ / 2) := ha.eventually_mem (ball_mem_nhds c hρ2)
  set F : ℕ → ℂ → E := fun n => Function.update (f n) (a n) (r n) with hF
  have hFd : ∀ᶠ n in atTop, DiffContOnCl ℂ (F n) (ball c (ρ / 2)) := by
    filter_upwards [hf, hev] with n hn hna
    refine DifferentiableOn.diffContOnCl_ball (U := ball c ρ) ?_ hsub
    refine (differentiableOn_compl_singleton_and_continuousAt_iff
      (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hna)))).1 ⟨?_, ?_⟩
    · exact hn.congr fun z hz => Function.update_of_ne hz.2 _ _
    · exact continuousAt_update_same.2 (hr n)
  have hsphere : TendstoUniformlyOn F g atTop (sphere c (ρ / 2)) := by
    have h1 : TendstoUniformlyOn f g atTop (sphere c (ρ / 2)) := by
      refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
        (isCompact_sphere c (ρ / 2))).1 (hg.mono fun z hz =>
        ⟨hsub (sphere_subset_closedBall hz), ?_⟩)
      rintro rfl
      simp [hρ2.ne] at hz
    refine h1.congr ?_
    filter_upwards [hev] with n hn z hz
    refine (Function.update_of_ne ?_ _ _).symm
    rintro rfl
    exact (mem_ball.1 hn).ne (mem_sphere.1 hz)
  obtain ⟨h, hh, hlim⟩ := exists_tendstoUniformlyOn_closedBall hρ2 hFd hsphere
  have hnhds : closedBall c (ρ / 2) ∈ 𝓝 c := closedBall_mem_nhds c hρ2
  have hhc : ContinuousAt h c := by
    have := hh.continuousOn
    rw [closure_ball c hρ2.ne'] at this
    exact this.continuousAt hnhds
  refine ⟨h c, ?_, ?_⟩
  · refine (hhc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin] with z hz hzc
    refine tendsto_nhds_unique (hlim.tendsto_at hz) ((hg.tendsto_at ⟨hsub hz, hzc⟩).congr' ?_)
    filter_upwards [ha.eventually_ne (Ne.symm hzc)] with n hn
    exact (Function.update_of_ne (Ne.symm hn) _ _).symm
  · have h1 : Tendsto (fun n => F n (a n)) atTop (𝓝 (h c)) := by
      refine tendsto_comp_of_locally_uniform_limit hhc ha fun u hu => ⟨_, hnhds, ?_⟩
      exact hlim u hu
    simpa [hF] using h1

/-- **The limit has a simple pole.** -/
theorem exists_hasSimplePole_of_tendsto [CompleteSpace E] [CompleteSpace F] (ℓ : E →L[ℂ] F)
    {f : ℕ → ℂ → E} {g : ℂ → E} {a : ℕ → ℂ} {c : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (ha : Tendsto a atTop (𝓝 c))
    (hf : ∀ᶠ n in atTop, DifferentiableOn ℂ (f n) (ball c ρ \ {a n})) {r : ℕ → E} {b : ℕ → F}
    (hr : ∀ n, HasSimplePole ℓ (f n) (a n) (r n) (b n)) (hgc : ContinuousOn g (ball c ρ \ {c}))
    (hg : TendstoLocallyUniformlyOn f g atTop (ball c ρ \ {c})) :
    ∃ r' b', HasSimplePole ℓ g c r' b' ∧ Tendsto r atTop (𝓝 r') ∧ Tendsto b atTop (𝓝 b') := by
  have hsub : TendstoLocallyUniformlyOn (fun n z => z - a n) (fun z => z - c) atTop
      (ball c ρ \ {c}) := by
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn
      (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_)
    filter_upwards [Metric.tendsto_nhds.1 ha ε hε] with n hn z _
    rwa [dist_sub_left, dist_comm]
  obtain ⟨r', h1, h2⟩ := exists_tendsto_of_tendsto (f := fun n z => (z - a n) • f n z)
    (g := fun z => (z - c) • g z) hρ ha (hf.mono fun n hn => by fun_prop)
    (fun n => (hr n).residue) (hsub.smul₀ hg (by fun_prop) hgc)
  obtain ⟨b', h3, h4⟩ := exists_tendsto_of_tendsto (f := fun n z => ℓ (f n z))
    (g := fun z => ℓ (g z))
    hρ ha (hf.mono fun n hn => ℓ.differentiable.comp_differentiableOn hn) (fun n => (hr n).regular)
    (ℓ.uniformContinuous.comp_tendstoLocallyUniformlyOn hg)
  exact ⟨r', b', ⟨h1, h3⟩, h2, h4⟩

end SymplecticKhovanov
