/-
Paths in a level surface which avoid a point.
-/
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Paths in a surface which avoid a point

A connected open part of a regular level surface stays connected when a point is taken out, since a
plane does.

## Main results

* `FurtherProofs.KuperbergFramed.joinedIn_level_diff`
-/

open Set Filter Metric Function Manifold
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

/-- **A connected set stays path connected without one of its points**, if every point of the set
has a neighbourhood which is a plane. -/
theorem joinedIn_diff_singleton_of_plane {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) (hc : ∀ p ∈ S, ∃ c : ℂ → X, Continuous c ∧ Injective c ∧
      (∀ z, c z ∈ S) ∧ range c ∈ 𝓝[S] p) {x a b : X} (ha : a ∈ S \ {x}) (hb : b ∈ S \ {x}) :
    JoinedIn (S \ {x}) a b := by
  have h0 {c : ℂ → X} (hi : Injective c) : (c ⁻¹' {x}).Countable :=
    (subsingleton_singleton.preimage hi).countable
  -- the planes stay connected
  have h1 {c : ℂ → X} (hc : Continuous c) (hi : Injective c) (hS : ∀ z, c z ∈ S) {p q : X}
      (hp : p ∈ range c \ {x}) (hq : q ∈ range c \ {x}) : JoinedIn (S \ {x}) p q := by
    obtain ⟨⟨z, rfl⟩, hz⟩ := hp
    obtain ⟨⟨w, rfl⟩, hw⟩ := hq
    have h2 := (h0 hi).isPathConnected_compl_of_one_lt_rank (by
      rw [Complex.rank_real_complex]
      exact Cardinal.one_lt_two)
    refine ((h2.joinedIn z hz w hw).map hc).mono ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨hS v, hv⟩
  have h2 (p) (hp : p ∈ S) : (𝓝[S \ {x}] p).NeBot := by
    obtain ⟨c, hc, hi, hcS, hcp⟩ := hc p hp
    obtain ⟨z, rfl⟩ := mem_of_mem_nhdsWithin hp hcp
    exact mem_closure_iff_nhdsWithin_neBot.1
      (map_mem_closure hc ((h0 hi).dense_compl ℝ z) fun w hw => ⟨hcS w, hw⟩)
  have h3 : ∃ U ∈ 𝓝[S \ {x}] a, ∃ V ∈ 𝓝[S \ {x}] b, ∀ p ∈ U, ∀ q ∈ V, JoinedIn (S \ {x}) p q := by
    refine hS.induction₂ (fun p q => ∃ U ∈ 𝓝[S \ {x}] p, ∃ V ∈ 𝓝[S \ {x}] q,
      ∀ p' ∈ U, ∀ q' ∈ V, JoinedIn (S \ {x}) p' q') (fun p hp => ?_) (fun p q r _ hq _ => ?_)
      (fun p q _ _ => ?_) ha.1 hb.1
    · obtain ⟨c, hc, hi, hcS, hcp⟩ := hc p hp
      have h3 {q} (hq : range c ∈ 𝓝[S] q) : range c \ {x} ∈ 𝓝[S \ {x}] q :=
        inter_mem (nhdsWithin_mono q sdiff_subset hq)
          (mem_of_superset self_mem_nhdsWithin fun _ h => h.2)
      filter_upwards [eventually_eventually_nhdsWithin.2 hcp] with q hq
      exact ⟨_, h3 hcp, _, h3 hq, fun p' hp' q' hq' => h1 hc hi hcS hp' hq'⟩
    · rintro ⟨U, hU, V, hV, h⟩ ⟨U', hU', V', hV', h'⟩
      have := h2 q hq
      obtain ⟨w, hw, hw'⟩ := Filter.nonempty_of_mem (inter_mem hV hU')
      exact ⟨U, hU, V', hV', fun p' hp' r' hr' => (h p' hp' w hw).trans (h' w hw' r' hr')⟩
    · rintro ⟨U, hU, V, hV, h⟩
      exact ⟨V, hV, U, hU, fun p' hp' q' hq' => (h q' hq' p' hp').symm⟩
  obtain ⟨U, hU, V, hV, h⟩ := h3
  exact h a (mem_of_mem_nhdsWithin ha hU) b (mem_of_mem_nhdsWithin hb hV)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h : M → ℝ} {C : Set M} {x a b : M}

/-- A regular level surface is a plane near each of its points. -/
theorem exists_plane_level (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (hC : IsClosed C) {p : M}
    (hp : h p = 0) (hpC : p ∉ C) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) :
    ∃ c : ℂ → M, Continuous c ∧ Injective c ∧ (∀ z, c z ∈ {p | h p = 0} \ C) ∧
      range c ∈ 𝓝[{p | h p = 0} \ C] p := by
  obtain ⟨φ, -, hpφ, hφC, hφh⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero
    hC.isOpen_compl hpC hh.contMDiffOn hreg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ p) (φ.map_source hpφ)
  let u := OpenPartialHomeomorph.univBall (φ p) r
  have hu (v) : u v ∈ ball (φ p) r := by
    have := u.map_source (x := v) (by simp [u])
    rwa [OpenPartialHomeomorph.univBall_target (φ p) hr] at this
  have hut (v) : u v = φ p + (r * (√(1 + ‖v‖ ^ 2))⁻¹) • v := by
    simp [u, OpenPartialHomeomorph.univBall, dif_pos hr, OpenPartialHomeomorph.univUnitBall_apply,
      OpenPartialHomeomorph.unitBallBall, smul_smul, add_comm]
  have hu0 (v) : u v 0 = 0 ↔ v 0 = 0 := by
    rw [hut, PiLp.add_apply, PiLp.smul_apply, hφh p hpφ, hp, zero_add, smul_eq_mul, mul_eq_zero,
      or_iff_right (by positivity)]
  let ι : ℂ → EuclideanSpace ℝ (Fin 3) := fun z => !₂[0, z.re, z.im]
  have hι : Continuous ι := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
    fin_cases i
    exacts [continuous_const, Complex.continuous_re, Complex.continuous_im])
  refine ⟨fun z => φ.symm (u (ι z)), φ.continuousOn_symm.comp_continuous
    ((OpenPartialHomeomorph.continuous_univBall _ _).comp hι) fun z => hball (hu _),
    fun z w hzw => ?_, fun z => ⟨?_, ?_⟩, ?_⟩
  · have h1 : ι z = ι w := u.injOn (by simp [u]) (by simp [u])
      (φ.symm.injOn (hball (hu _)) (hball (hu _)) hzw)
    exact Complex.ext (congrArg (· 1) h1) (congrArg (· 2) h1)
  · have h1 := φ.map_target (hball (hu (ι z)))
    change h _ = 0
    rw [← hφh _ h1, φ.right_inv (hball (hu _)), hu0]
    rfl
  · exact hφC (φ.map_target (hball (hu (ι z))))
  · have h1 : ∀ᶠ q in 𝓝 p, q ∈ φ.source ∧ φ q ∈ ball (φ p) r :=
      (φ.open_source.eventually_mem hpφ).and
        ((φ.continuousAt hpφ).eventually_mem (ball_mem_nhds _ hr))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with q hq hq'
    have h2 : u (u.symm (φ q)) = φ q :=
      u.right_inv (by rw [OpenPartialHomeomorph.univBall_target _ hr]; exact hq.2)
    have h3 : u.symm (φ q) 0 = 0 := by rw [← hu0, h2, hφh q hq.1, hq'.1]
    refine ⟨⟨u.symm (φ q) 1, u.symm (φ q) 2⟩, ?_⟩
    have h4 : ι ⟨u.symm (φ q) 1, u.symm (φ q) 2⟩ = u.symm (φ q) := by
      ext i
      fin_cases i
      exacts [h3.symm, rfl, rfl]
    beta_reduce
    rw [h4, h2, φ.left_inv hq.1]

/-- **Points of a connected open part of a surface are joined by paths** which avoid a given
point. -/
theorem joinedIn_level_diff (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ p, h p = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h p ≠ 0) (hC : IsClosed C)
    (hconn : IsPreconnected ({p | h p = 0} \ C)) (ha : a ∈ {p | h p = 0} \ insert x C)
    (hb : b ∈ {p | h p = 0} \ insert x C) : JoinedIn ({p | h p = 0} \ insert x C) a b := by
  have h1 : {p | h p = 0} \ insert x C = ({p | h p = 0} \ C) \ {x} := by
    rw [sdiff_sdiff, union_singleton]
  rw [h1] at ha hb ⊢
  exact joinedIn_diff_singleton_of_plane hconn
    (fun p hp => exists_plane_level hh hC hp.1 hp.2 (hreg p hp.1)) ha hb

end FurtherProofs.KuperbergFramed
