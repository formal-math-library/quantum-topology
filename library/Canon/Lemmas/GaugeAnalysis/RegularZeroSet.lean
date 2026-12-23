/-
Every knot of the 3-sphere is the regular zero set of a smooth complex function.
-/
import Canon.Lemmas.GaugeAnalysis.SmoothAngle
import Canon.Lemmas.Knot.ComplementCircleMap
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Topology.BruschlinskySurgery

/-!
# A knot as regular zero set

The complement of a knot of the 3-sphere has a smooth map to the circle that turns once round the
meridian. In a tube its angle is that of the disc coordinate plus a multiple of the angle along
the knot plus a periodic function, and switching the last one off near the core caps the map off
to a smooth function on the sphere that is zero exactly on the knot and a submersion there.

## Main result

* `GaugeAnalysis.exists_regular_zeroSet_knot`: every knot of the 3-sphere is a regular zero set.
-/

open scoped Manifold ContDiff Real Topology
open Metric Set Filter Knot Complex

noncomputable section

namespace GaugeAnalysis

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- A continuous function that differs from a translate by a multiple of `2π` everywhere differs
from it by the same multiple everywhere. -/
theorem exists_int_add_period {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, Circle.exp (f x) = Circle.exp (g x)) (x₀ : X) :
    ∃ k : ℤ, (∀ x, f x = g x + k * (2 * π)) ∧ f x₀ = g x₀ + k * (2 * π) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (h x₀)
  obtain ⟨d, -, hd⟩ := Bruschlinsky.exists_sub_eq_of_isPreconnected (S := (univ : Set X))
    isPreconnected_univ (F := f) (G := g) hf.continuousOn hg.continuousOn fun x _ => h x
  refine ⟨k, fun x => ?_, hk⟩
  have h1 := hd x (mem_univ _)
  have h2 := hd x₀ (mem_univ _)
  linarith

/-- **Every knot of the 3-sphere is a regular zero set.** -/
theorem exists_regular_zeroSet_knot
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    ∃ f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f ∧
      (∀ x, f x = 0 ↔ x ∈ K.carrier) ∧
      ∀ x, f x = 0 → Function.Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) f x) := by
  classical
  obtain ⟨T, -, ho, -⟩ :=
    Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  obtain ⟨u, hu, hu1⟩ := K.exists_circle_map_complement
  -- the map in the coordinates of the tube cut open
  let P : C(ℝ × ℂ, ↥K.complement) :=
    ⟨fun p => ⟨T 0 (p.1, Complex.exp p.2), T.mem_complement 0 _ (Complex.exp_ne_zero _)⟩,
      ((T.contMDiff 0).continuous.comp (by fun_prop)).subtype_mk _⟩
  let v : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun x =>
    if h : x ∈ K.complement then (u ⟨x, h⟩ : ℂ) else 0
  have hvP : ∀ p, v (T 0 (p.1, Complex.exp p.2)) = (u (P p) : ℂ) := fun p => dif_pos _
  have hv : ∀ x ∈ K.complement, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ v x := fun x hx => by
    refine (contMDiffAt_subtype_iff (x := (⟨x, hx⟩ : K.complement))).1 ?_
    exact (hu ⟨x, hx⟩).congr_of_eventuallyEq (Eventually.of_forall fun y => dif_pos y.2)
  have hU : ContDiff ℝ ∞ fun p : ℝ × ℂ => (u (P p) : ℂ) := by
    rw [← funext hvP]
    refine contMDiff_iff_contDiff.1 fun p => ?_
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞
        (fun q : ℝ × ℂ => T 0 (q.1, Complex.exp q.2)) p :=
      ((T.contMDiff_self 0).comp
        (contDiff_fst.prodMk contDiff_snd.cexp).contMDiff).contMDiffAt
    exact ContMDiffAt.comp (g := v) p (hv _ (T.mem_complement 0 _ (Complex.exp_ne_zero _))) h1
  obtain ⟨g, hg, hgu⟩ := exists_contDiff_angle hU fun p => Circle.norm_coe _
  have hexp : ∀ p, Circle.exp (g p) = u (P p) := fun p => Subtype.ext <| by
    rw [Circle.coe_exp, ← hgu]
  -- the period round the meridian
  have hm : ∀ t w, g (t, w + 2 * π * I) = g (t, w) + 2 * π := by
    obtain ⟨k, hk, -⟩ := exists_int_add_period (f := fun p : ℝ × ℂ => g (p.1, p.2 + 2 * π * I))
      (g := g) (hg.continuous.comp (by fun_prop)) hg.continuous (fun p => by
        rw [hexp, hexp]
        congr 1
        exact Subtype.ext (by simp [P, Complex.exp_add])) 0
    have hpt : ∀ s : unitInterval, Circle.exp (g (0, (2 * π * (s : ℝ) : ℝ) * I)) =
        u (T.torusLoop 0 1 0 s) := fun s => (hexp _).trans (congrArg u (Subtype.ext (by
          simp [P, Knot.Tube.torusLoop])))
    have h1 := (Circle.fundamentalGroupEquiv_apply_eq_iff ((T.torusLoop 0 1 0).map u.continuous)
      ⟨fun s => g (0, (2 * π * (s : ℝ) : ℝ) * I), hg.continuous.comp (by fun_prop)⟩ hpt 1).1
      (hu1 (T.basePoint 0) (T.meridianClass 0)
        ⟨T, ho, Path.refl _, FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _⟩)
    have h2 : g (0, 2 * π * I) = g 0 + 2 * π := by simpa [Prod.mk_zero_zero] using h1
    have h3 := hk 0
    simp only [Prod.fst_zero, Prod.snd_zero, zero_add, h2] at h3
    intro t w
    rw [hk (t, w)]
    linarith
  -- the period along the knot
  obtain ⟨m, hm', -⟩ := exists_int_add_period (f := fun p : ℝ × ℂ => g (p.1 + 2 * π, p.2))
    (g := g) (hg.continuous.comp (by fun_prop)) hg.continuous (fun p => by
      rw [hexp, hexp]
      exact congrArg u (Subtype.ext (T.periodic 0 _ _))) 0
  obtain ⟨F, hF, hFper, hF0, hFd, hFg⟩ := exists_angle_cap hg hm fun t w => hm' (t, w)
  let f : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ := fun x =>
    if h : ∃ p : ℝ × ℂ, ‖p.2‖ < 2 ∧ T 0 p = x then F h.choose else v x
  have hfT : ∀ p : ℝ × ℂ, ‖p.2‖ < 2 → f (T 0 p) = F p := fun p hp => by
    have h : ∃ q : ℝ × ℂ, ‖q.2‖ < 2 ∧ T 0 q = T 0 p := ⟨p, hp, rfl⟩
    simp only [f, dif_pos h]
    obtain ⟨-, he⟩ := h.choose_spec
    generalize h.choose = q at he
    obtain ⟨s, w⟩ := q
    obtain ⟨t, w'⟩ := p
    obtain ⟨-, rfl, k, hk⟩ := T.injective he
    have hp' : Function.Periodic (fun r => F (r, w)) (2 * π) := fun r => hFper r w
    have := hp'.int_mul k t
    rwa [show t + k * (2 * π) = s from le_antisymm (le_sub_iff_add_le'.1 hk.ge)
        (sub_le_iff_le_add'.1 hk.le)] at this
  have hfv : ∀ x ∉ T.closedTube, f x = v x := fun x hx => by
    by_cases h : ∃ p : ℝ × ℂ, ‖p.2‖ < 2 ∧ T 0 p = x
    · obtain ⟨⟨t, w⟩, hp, rfl⟩ := h
      have h1 : 1 ≤ ‖w‖ := not_lt.1 fun hlt => hx (mem_iUnion.2
        ⟨0, (t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hlt.le⟩, rfl⟩)
      have hw : w ≠ 0 := fun e => by simp [e] at h1; exact h1.not_gt zero_lt_one
      have := hvP (t, Complex.log w)
      simp only [Complex.exp_log hw] at this
      rw [hfT (t, w) hp, hFg (t, w) h1, ← hgu, this]
    · simp only [f, dif_neg h]
  have hcases : ∀ x, (∃ p : ℝ × ℂ, ‖p.2‖ < 2 ∧ T 0 p = x) ∨ x ∉ T.closedTube := fun x => by
    refine or_iff_not_imp_right.2 fun hx => ?_
    obtain ⟨j, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 (not_not.1 hx)
    exact ⟨p, (mem_closedBall_zero_iff.1 hp).trans_lt (by norm_num), by
      rw [Subsingleton.elim (0 : Fin 1) j]⟩
  have hevT : ∀ p : ℝ × ℂ, ‖p.2‖ < 2 → f ∘ T 0 =ᶠ[𝓝 p] F := fun p hp =>
    ((isOpen_lt continuous_snd.norm continuous_const).eventually_mem hp).mono fun q hq => hfT q hq
  have hcarrier : K.carrier ⊆ T.closedTube := fun x hx => by
    obtain ⟨i, t, rfl⟩ := Link.mem_carrier.1 hx
    exact mem_iUnion.2 ⟨i, (t, 0), ⟨mem_univ _, mem_closedBall_self zero_le_one⟩, T.core i t⟩
  have hfs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f := fun x => by
    rcases hcases x with ⟨p, hp, rfl⟩ | hx
    · exact Manifold.contMDiffAt_of_comp_eventuallyEq (f' := F) (by simp)
        ((T.contMDiff_self 0) p) (T.mfderiv_self_bijective 0 p) hF.contMDiff.contMDiffAt
        (hevT p hp)
    · exact (hv x fun h => hx (hcarrier h)).congr_of_eventuallyEq
        ((T.isCompact_closedTube.isClosed.isOpen_compl.eventually_mem hx).mono
          fun y hy => hfv y hy)
  refine ⟨f, hfs, fun x => ?_, fun x hx => ?_⟩
  · rcases hcases x with ⟨⟨t, w⟩, hp, rfl⟩ | hxD
    · rw [hfT _ hp, hF0]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rw [show w = 0 from h, T.core]
        exact K.apply_mem_carrier 0 t
      · obtain ⟨i, t', ht'⟩ := Link.mem_carrier.1 h
        rw [← T.core, Subsingleton.elim i 0] at ht'
        exact (T.injective ht').2.1.symm
    · have hxc : x ∈ K.complement := fun h => hxD (hcarrier h)
      rw [hfv x hxD, show v x = u ⟨x, hxc⟩ from dif_pos hxc]
      exact iff_of_false (Circle.coe_ne_zero _) fun h => hxD (hcarrier h)
  · rcases hcases x with ⟨⟨t, w⟩, hp, rfl⟩ | hxD
    · rw [hfT _ hp, hF0] at hx
      obtain rfl : w = 0 := hx
      intro z
      obtain ⟨y, hy⟩ := hFd t z
      refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) (t, 0) y, ?_⟩
      have h := mfderiv_comp (t, 0) (hfs.mdifferentiableAt (by simp))
        ((T.contMDiff_self 0).mdifferentiableAt (by simp))
      rw [(hevT _ hp).mfderiv_eq, mfderiv_eq_fderiv] at h
      exact (congrArg (fun A : ℝ × ℂ →L[ℝ] ℂ => A y) h).symm.trans hy
    · have hxc : x ∈ K.complement := fun h => hxD (hcarrier h)
      rw [hfv x hxD, show v x = u ⟨x, hxc⟩ from dif_pos hxc] at hx
      exact absurd hx (Circle.coe_ne_zero _)

end GaugeAnalysis
