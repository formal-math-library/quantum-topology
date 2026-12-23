/-
Images of tubes under diffeomorphisms.
-/
import Canon.Knot.Framing
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.Knot.FrameTwist
import Canon.Lemmas.Knot.RadialShrink
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Knot.TubePreservesOrientation
import Canon.Lemmas.Knot.TubeStraighten
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Knot.TubeTransfer
import Canon.Lemmas.Manifold.Orientation.DiffeomorphFamily
import Canon.Lemmas.Virtual.ThickenedBoundary.Basic

/-!
# Images of tubes under diffeomorphisms

* `Knot.Tube.fderiv_coe_injective`: the derivative of a tube in the 3-sphere, read in `ℝ⁴`, is
  injective.
* `Knot.Tube.mapDiffeo`: the image of a tube under a diffeomorphism of the ambient 3-manifolds: a
  tube of the image link.
* `Knot.Tube.PreservesOrientation.mapDiffeo`: the image of an orientation-preserving tube under an
  orientation-preserving diffeomorphism preserves orientation.
* `Knot.hasFDerivAt_radialShrink_zero`: the radial shrinking map of the plane has the identity as
  its derivative at the origin.
* `Knot.Tube.coreDet_pos_of_preservesOrientation`: the sign of a change of tube.
-/

open scoped Manifold ContDiff Topology
open Metric

noncomputable section

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The derivative of a tube in the 3-sphere, read in `ℝ⁴`, is injective. -/
theorem fderiv_coe_injective (T : Tube L) (i : Fin n) (x : ℝ × ℂ) :
    Function.Injective (fderiv ℝ (fun p => (T i p : EuclideanSpace ℝ (Fin 4))) x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hm : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) x :=
    ((T.contMDiff_self i) x).mdifferentiableAt (by simp)
  intro v w hvw
  rw [Manifold.fderiv_coe_sphere_comp hm v, Manifold.fderiv_coe_sphere_comp hm w] at hvw
  exact (T.mfderiv_self_bijective i x).1 (injective_mvfderiv_subtypeVal_sphere (T i x) hvw)

end Knot.Tube

/-! ### Tubes carried along a diffeomorphism -/

namespace Knot

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] {n : ℕ}
  {L : Link (𝓡 3) M n}

/-- The image of a tube under a diffeomorphism of the ambient 3-manifolds: a tube of the image
link. -/
def mapDiffeo [IsManifold (𝓡 3) ∞ M'] [T2Space M']
    (T : Tube L) (Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M') : Tube (L.mapDiffeo Φ) :=
  T.map Φ Φ.contMDiff Φ.injective fun x =>
    (Φ.mfderivToContinuousLinearEquiv (by simp) x).injective

/-- The image of an orientation-preserving tube under an orientation-preserving diffeomorphism
preserves orientation. -/
theorem PreservesOrientation.mapDiffeo [IsManifold (𝓡 3) ∞ M] [T2Space M'] [IsManifold (𝓡 3) ∞ M']
    {T : Tube L} {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
    (hT : T.PreservesOrientation o) {Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M'} (hΦ : o.Preserves o' Φ) :
    (T.mapDiffeo Φ).PreservesOrientation o' := fun i x =>
  Manifold.Orientation.PreservesAt.comp (f := T i) (g := Φ) (hΦ (T i x)) (hT i x)
    (Φ.mdifferentiable (by simp) _) (((T.contMDiff_self i) x).mdifferentiableAt (by simp))

end Tube

end Knot

/-! ### The preferred tube of a component -/

namespace Knot

/-- The radial shrinking map of the plane has the identity as its derivative at the origin. -/
theorem hasFDerivAt_radialShrink_zero (S : ℝ) :
    HasFDerivAt (radialShrink S) (ContinuousLinearMap.id ℝ ℂ) 0 := by
  have h1 : DifferentiableAt ℝ (fun w : ℂ => 1 + S * Complex.normSq w) 0 :=
    (differentiableAt_const _).add
      ((differentiableAt_const _).mul ((contDiff_normSq.differentiable (by simp)) 0))
  have h2 : (1 : ℝ) + S * Complex.normSq (0 : ℂ) ≠ 0 := by simp
  have h3 : √(1 + S * Complex.normSq (0 : ℂ)) ≠ 0 := by simp
  have hc := ((h1.sqrt h2).inv h3).hasFDerivAt
  have h : HasFDerivAt (radialShrink S) _ 0 := hc.smul (hasFDerivAt_id (0 : ℂ))
  refine h.congr_fderiv ?_
  ext v
  simp

namespace Tube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M n}

/-- **The sign of a change of tube.**  Let `A` and `B` be tubes of a link in an oriented
3-manifold that both preserve orientation, and let `G` be a map of the solid torus fixing the
core through which a shrunk copy of `B` factors, `A i ∘ G = B i ∘ (id × radialShrink S)`.  Then
the derivative of `G` across the core preserves the orientation of the discs: the determinant
`Knot.coreDet G t` is positive for every `t`. -/
theorem coreDet_pos_of_preservesOrientation {A B : Tube L} {o : Manifold.Orientation (𝓡 3) M}
    (hA : A.PreservesOrientation o) (hB : B.PreservesOrientation o) (i : Fin n) {S : ℝ}
    {G : ℝ × ℂ → ℝ × ℂ} (hG : IsCoreFamily fun _ : ℝ => G)
    (hAG : ∀ p : ℝ × ℂ, A i (G p) = B i (p.1, radialShrink S p.2)) (t : ℝ) :
    0 < coreDet G t := by
  have hGs : ContDiff ℝ ∞ G :=
    hG.contDiff.comp (contDiff_const (c := (0 : ℝ)).prodMk contDiff_id)
  -- positivity at `t = 0`, from the transition between the two tubes
  have h0 : 0 < coreDet G 0 := by
    obtain ⟨φ, A', hφ, hdet, hev⟩ := exists_hasFDerivAt_transition A B hA hB i
    have hσ := hasFDerivAt_radialShrink_zero S
    have hσ0 : radialShrink S 0 = 0 := radialShrink_zero S
    have hev' : ∀ᶠ w in 𝓝 (0 : ℂ), ∃ t : ℝ, B i (0, radialShrink S w) =
        A i (t, φ (radialShrink S w)) := by
      have hc : Filter.Tendsto (radialShrink S) (𝓝 0) (𝓝 0) := by
        have := hσ.continuousAt
        rwa [ContinuousAt, hσ0] at this
      exact hc.eventually hev
    have heq : (fun w : ℂ => (G (0, w)).2) =ᶠ[𝓝 0] fun w => φ (radialShrink S w) := by
      filter_upwards [hev'] with w ⟨t, ht⟩
      have h1 : A i (G (0, w)) = A i (t, φ (radialShrink S w)) := (hAG (0, w)).trans ht
      exact A.disc_eq_of_apply_eq (i := i) (s := (G (0, w)).1) (t := t) h1
    have hd1 : HasFDerivAt (fun w : ℂ => φ (radialShrink S w))
        (A'.comp (ContinuousLinearMap.id ℝ ℂ)) 0 := by
      have hφ' : HasFDerivAt φ A' (radialShrink S 0) := by rw [hσ0]; exact hφ
      exact hφ'.comp (0 : ℂ) hσ
    have hd2 : HasFDerivAt (fun w : ℂ => (G (0, w)).2)
        ((fderiv ℝ (fun q => (G q).2) (0, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 := by
      have hg : HasFDerivAt (fun q => (G q).2) (fderiv ℝ (fun q => (G q).2) (0, 0))
          ((ContinuousLinearMap.inr ℝ ℝ ℂ) 0) := by
        have : ((ContinuousLinearMap.inr ℝ ℝ ℂ) 0) = ((0 : ℝ), (0 : ℂ)) := by simp
        rw [this]
        exact ((hGs.snd.differentiable (by simp)) _).hasFDerivAt
      exact hg.comp (0 : ℂ) (ContinuousLinearMap.inr ℝ ℝ ℂ).hasFDerivAt
    have huniq := (hd1.congr_of_eventuallyEq heq).unique hd2
    have hv : ∀ v : ℂ, fderiv ℝ (fun q => (G q).2) (0, 0) (0, v) = A' v := fun v => by
      have := congrArg (fun ℓ : ℂ →L[ℝ] ℂ => ℓ v) huniq
      simpa using this.symm
    unfold coreDet
    rw [hv, hv, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    linarith
  -- the determinant never vanishes and depends continuously on `t`
  obtain ⟨-, a, b, -, -, ha, hb, -, -, hab, hne, -⟩ := exists_isCoreFamily_straighten hG
  have hcont : Continuous fun t => coreDet G t := by
    have : (fun t => coreDet G t) = fun t => ((starRingEnd ℂ) (a t) * b t).im :=
      funext fun t => (hab t).symm
    rw [this]
    exact Complex.continuous_im.comp ((Complex.continuous_conj.comp ha.continuous).mul hb.continuous)
  rcases forall_lt_or_forall_lt hcont continuous_const hne with h | h
  · exact h t
  · exact absurd h0 (not_lt.2 (h 0).le)

end Tube

end Knot
