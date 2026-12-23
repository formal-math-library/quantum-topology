import Canon.Lemmas.Analysis.ThinTube
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.ModelSpaceOrientation
import Canon.Manifold3.OrientedSurgery
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Change of tube

Let `T` and `T'` be two tubes around a link `L` in an oriented 3-manifold `M`, both preserving
orientation, and fix a component `i`. A meridian of `T` is a loop `m` of the link complement with `m
s = T i (0, e^{2πis})`, a parallel a loop `l` with `l s = T i (2πs, 1)`; likewise `m'` and `l'` for
`T'`. The main result, `FurtherProofs.DInvariant.Knot.Tube.exists_path_meridian_parallel`, says
that one path `γ` of the complement, from the base point of `T'` to that of `T`, carries the class
of `m'` to the class of `m` and the class of `l'` to the class of `l` times a power of the class of
`m`: the meridian of a component and, up to meridians, its parallel do not depend on the tube.

The proof reads a thin part of `T'` in the coordinates of `T`.

* A thin enough part of `T'` lies in the image of `T i`
  (`FurtherProofs.DInvariant.Knot.Tube.exists_pos_forall_mem_range`), on which the circle
  coordinate (`FurtherProofs.DInvariant.Knot.Tube.angleCoord`) and the disc coordinate are
  continuous.
* A loop inside the image of `T i` and off the link is pushed radially onto the boundary torus of
  `T`, where its class is `l ^ d * m ^ e`, with `d` and `e` the winding numbers of its two
  coordinates (`FurtherProofs.DInvariant.Knot.Tube.exists_path_forall_transport_eq`).
* Along the thin meridian of `T'` the circle coordinate of `T` does not wind, because the meridian
  bounds a disc in the image of `T i`, and the disc coordinate winds once: it is the image of a
  circle under a map of the plane whose derivative at the centre has positive determinant, both
  tubes having the same core and preserving the same orientation
  (`FurtherProofs.DInvariant.Knot.Tube.exists_hasFDerivAt_transition`). Along the thin parallel of
  `T'` the circle coordinate winds once, because the parallel is homotopic to the core.

When the meridian has infinite order in the first homology of the complement of the component, as in
the 3-sphere, the power of the meridian is the difference of the framing numbers of the two tubes
(`FurtherProofs.DInvariant.Knot.Tube.exists_path_meridian_parallel_of_hasFraming`,
`FurtherProofs.DInvariant.Knot.Tube.exists_path_meridian_parallel_sphere`). In particular two
zero-framed tubes of a link of the 3-sphere that preserve the same orientation have, after one
change of base point, the same meridian and the same parallel
(`FurtherProofs.DInvariant.Knot.Tube.exists_path_meridian_parallel_of_isZeroFramed`). -/

open scoped Manifold ContDiff Topology

open Set unitInterval

namespace FurtherProofs.DInvariant.Knot.Tube

open _root_.Knot

open FurtherProofs.DInvariant

section Coordinates

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- Near a point of the core, a parametrization of a tube has a smooth local inverse. -/
theorem exists_localInverse (T : Tube L) (i : Fin n) :
    ∃ g : M → ℝ × ℂ, g (T i (0, 0)) = (0, 0) ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ g (T i (0, 0)) ∧
      (∀ᶠ y in 𝓝 (T i (0, 0)), T i (g y) = y) ∧
        ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℂ), g (T i p) = p := by
  obtain ⟨g, hg0, hg, hfg⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
    ((T.contMDiff_self i) (0, 0)) (T.mfderiv_self_bijective i (0, 0))
  refine ⟨g, hg0, hg, hfg, ?_⟩
  have hTc : ContinuousAt (T i) (0, 0) := (T.continuous i).continuousAt
  have hc : ContinuousAt (fun p => g (T i p)) (0, 0) := hg.continuousAt.comp hTc
  have h1 : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℂ), T i (g (T i p)) = T i p := hTc.eventually hfg
  have h2 : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℂ), |(g (T i p)).1| < Real.pi := by
    have h : ContinuousAt (fun p => |(g (T i p)).1|) (0, 0) :=
      continuous_abs.continuousAt.comp (continuous_fst.continuousAt.comp hc)
    have h0 : |(g (T i (0, 0))).1| < Real.pi := by
      rw [hg0]
      simpa using Real.pi_pos
    exact h.eventually (gt_mem_nhds h0)
  have h3 : ∀ᶠ p in 𝓝 ((0, 0) : ℝ × ℂ), |p.1| < Real.pi := by
    have h : ContinuousAt (fun p : ℝ × ℂ => |p.1|) (0, 0) := by fun_prop
    exact h.eventually (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
  obtain ⟨-, hw, k, hk⟩ := T.injective (s := (g (T i p)).1) (w := (g (T i p)).2) (t := p.1)
    (w' := p.2) hp1
  have hk0 : k = 0 := by
    by_contra hne
    have h4 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h5 : |(g (T i p)).1 - p.1| = |(k : ℝ)| * (2 * Real.pi) := by
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos]
    have h6 : |(g (T i p)).1 - p.1| < 2 * Real.pi := by
      calc |(g (T i p)).1 - p.1| ≤ |(g (T i p)).1| + |p.1| := abs_sub _ _
        _ < 2 * Real.pi := by linarith
    nlinarith [Real.pi_pos]
  rw [hk0] at hk
  refine Prod.ext ?_ hw
  simpa [sub_eq_zero] using hk

/-- A thin enough part of one tube lies in the image of another tube around the same link. -/
theorem exists_pos_forall_mem_range (T T' : Tube L) (i : Fin n) :
    ∃ ρ > 0, ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ ρ → T' i (t, w) ∈ Set.range (T i) := by
  have hU : IsOpen (Set.range (T i)) := (T.isOpenMap i).isOpen_range
  have hcore : ∀ t, T' i (t, 0) ∈ Set.range (T i) := fun t => ⟨(t, 0), by rw [T.core, T'.core]⟩
  by_contra hcon
  push Not at hcon
  have hbad : ∀ ε > 0, ∃ s ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∃ t ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
      ∃ x y : ℂ, ‖x‖ < ε ∧ ‖y‖ < ε ∧ T' i (s, x) ∉ Set.range (T i) := by
    intro ε hε
    obtain ⟨t, w, hw, hne⟩ := hcon (ε / 2) (by positivity)
    obtain ⟨t', ht', m, rfl⟩ := ThinTube.exists_mem_Ico_add_int_mul t
    refine ⟨t', ht', t', ht', w, w, by linarith, by linarith, ?_⟩
    rw [← T'.apply_add_int_mul i t' m w]
    exact hne
  obtain ⟨s₀, t₀, u, hu, hR⟩ :=
    ThinTube.exists_seq_tendsto (fun p _ => T' i p ∉ Set.range (T i)) hbad
  have h1 : Filter.Tendsto (fun k => T' i (u k).1) Filter.atTop (𝓝 (T' i (s₀, 0))) :=
    (((T'.continuous i).comp continuous_fst).tendsto _).comp hu
  obtain ⟨k, hk⟩ := (h1.eventually (hU.mem_nhds (hcore s₀))).exists
  exact hR k hk

end Coordinates

section Orientation

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- The disc coordinate of one tube read along a meridian disc of another tube with the same
orientation: near the centre it is a map of the plane that is differentiable at the centre, with
a derivative of positive determinant. -/
theorem exists_hasFDerivAt_transition (T T' : Tube L) {o : Manifold.Orientation (𝓡 3) M}
    (hT : T.PreservesOrientation o) (hT' : T'.PreservesOrientation o) (i : Fin n) :
    ∃ (φ : ℂ → ℂ) (A : ℂ →L[ℝ] ℂ), HasFDerivAt φ A 0 ∧
      0 < (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re ∧
      ∀ᶠ w in 𝓝 (0 : ℂ), ∃ t : ℝ, T' i (0, w) = T i (t, φ w) := by
  obtain ⟨g, hg0, hg, hfg, hgf⟩ := T.exists_localInverse i
  have h00 : T' i (0, 0) = T i (0, 0) := by rw [T'.core, T.core]
  set Φ : ℝ × ℂ → ℝ × ℂ := g ∘ T' i with hΦ
  have hΦs : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ Φ (0, 0) :=
    hg.comp_of_eq ((T'.contMDiff_self i) (0, 0)) h00
  have hΦd : DifferentiableAt ℝ Φ (0, 0) :=
    (contMDiffAt_iff_contDiffAt.1 hΦs).differentiableAt (by simp)
  set D : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := fderiv ℝ Φ (0, 0) with hD
  have hΦD : HasFDerivAt Φ D (0, 0) := hΦd.hasFDerivAt
  have hD1 : D (1, 0) = (1, 0) := by
    have hc : HasDerivAt (fun t : ℝ => ((t, 0) : ℝ × ℂ)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) (0 : ℂ))
    have h1 : HasDerivAt (fun t : ℝ => Φ (t, 0)) (D (1, 0)) 0 :=
      HasFDerivAt.comp_hasDerivAt (0 : ℝ) hΦD hc
    have h2 : (fun t : ℝ => ((t, 0) : ℝ × ℂ)) =ᶠ[𝓝 0] fun t : ℝ => Φ (t, 0) := by
      have hcont : ContinuousAt (fun t : ℝ => ((t, 0) : ℝ × ℂ)) 0 := by fun_prop
      have h3 := hcont.eventually hgf
      filter_upwards [h3] with t ht
      show (t, 0) = g (T' i (t, 0))
      rw [T'.core, ← T.core i t]
      exact ht.symm
    exact (h1.congr_of_eventuallyEq h2).unique hc
  have hdet : 0 < LinearMap.det (D : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) := by
    have hTd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (0, 0) :=
      ((T.contMDiff_self i) (0, 0)).mdifferentiableAt (by simp)
    have hT'd : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' i) (0, 0) :=
      ((T'.contMDiff_self i) (0, 0)).mdifferentiableAt (by simp)
    have hgd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) g (T i (0, 0)) :=
      hg.mdifferentiableAt (by simp)
    have hid : (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
        Manifold3.stdOrientationRealComplex).PreservesAt
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex)
        (g ∘ T i) (0, 0) := by
      refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
      filter_upwards [hgf] with p hp
      exact hp.symm
    have hgP := (hT i (0, 0)).of_comp_right hid hgd hTd
    rw [← h00] at hgP hgd
    have hΦP := hgP.comp (hT' i (0, 0)) hgd hT'd
    have key := (Manifold.exists_linearEquiv_mfderiv_map_eq_iff Φ (0, 0)
      Manifold3.stdOrientationRealComplex Manifold3.stdOrientationRealComplex).1 hΦP
    rcases key with ⟨h, -⟩ | ⟨-, h⟩
    · exact h
    · exact absurd h (Module.Ray.ne_neg_self _)
  set A : ℂ →L[ℝ] ℂ :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).comp (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) with hA
  have hA1 : ∀ w, A w = (D (0, w)).2 := fun w => rfl
  refine ⟨fun w => (Φ (0, w)).2, A, ?_, ?_, ?_⟩
  · have h1 : HasFDerivAt (fun w : ℂ => ((0, w) : ℝ × ℂ)) (ContinuousLinearMap.inr ℝ ℝ ℂ) 0 :=
      (ContinuousLinearMap.inr ℝ ℝ ℂ).hasFDerivAt
    have h2 : HasFDerivAt (fun w : ℂ => Φ (0, w)) (D.comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 :=
      HasFDerivAt.comp (0 : ℂ) hΦD h1
    exact h2.snd
  · rw [Manifold3.det_eq_det_matrix, Matrix.det_fin_three] at hdet
    simp only [Matrix.of_apply, Manifold3.realComplexBasis_zero, Manifold3.realComplexBasis_one,
      Manifold3.realComplexBasis_two, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two,
      ContinuousLinearMap.coe_coe, hD1] at hdet
    rw [hA1, hA1]
    simp only [Complex.zero_re, Complex.zero_im] at hdet
    linarith
  · have hcont : ContinuousAt (fun w : ℂ => T' i (0, w)) 0 :=
      ((T'.continuous i).comp (by fun_prop)).continuousAt
    have h3 : ∀ᶠ y in 𝓝 (T' i (0, 0)), T i (g y) = y := by
      rw [h00]
      exact hfg
    have h4 := hcont.eventually h3
    filter_upwards [h4] with w hw
    exact ⟨(Φ (0, w)).1, hw.symm⟩

end Orientation

end FurtherProofs.DInvariant.Knot.Tube
