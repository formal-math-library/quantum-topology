/-
Motions of space from motions of the sphere.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SpaceMap
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SpaceMotion
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.Moved
import Canon.Lemmas.Lasagna.GlTwo.SphereTheory

/-!
# Motions from diffeomorphisms

A smooth family of diffeomorphisms of the 3-sphere, seen through the inverse stereographic
projection, is a motion of open sets of space; the open set at a time is what does not go to the
pole.  A motion of all of space is one with every time and point.

## Main definitions and results

* `Lasagna.GlTwo.Motion.ofSpaceMotion`, `Motion.ofDiffeos`;
* `Motion.stereoInv_ofDiffeos`: it is the family in the coordinates of space;
* `Motion.spaceDet_ofDiffeos_pos`: a diffeomorphism that keeps the orientation keeps that of space.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Lasagna.GlTwo

/-- The determinant of a linear map of space is its determinant. -/
theorem spaceDet_eq_det (f : R3 →L[ℝ] R3) : spaceDet f = LinearMap.det (f : R3 →ₗ[ℝ] R3) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [spaceDet, planeDet, LinearMap.toMatrix_apply]
  ring

namespace Motion

/-- The differential in space is that of the motion at a fixed time. -/
theorem spaceDeriv_eq_fderiv (G : Motion) {u : ℝ} {y : R3} (h : (u, y) ∈ G.source) :
    G.spaceDeriv (u, y) = fderiv ℝ (fun y' => G.toFun (u, y')) y :=
  ((((G.contDiffOn'.contDiffAt (G.isOpen_source'.mem_nhds h)).differentiableAt
    (by simp)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right u y)).fderiv).symm

/-- A motion of all of space. -/
def ofSpaceMotion (G : SpaceMotion ℝ) : Motion where
  source := univ
  isOpen_source' := isOpen_univ
  toFun p := G.toFun p.1 p.2
  contDiffOn' := G.contDiff'.contDiffOn
  injOn' u := (G.injective' u).injOn
  injective_fderiv' p _ := by
    obtain ⟨u, y⟩ := p
    have h : HasFDerivAt (fun q : ℝ × R3 => G.toFun q.1 q.2)
        (fderiv ℝ (fun q : ℝ × R3 => G.toFun q.1 q.2) (u, y)) (u, y) :=
      (G.contDiff'.differentiable (by simp) _).hasFDerivAt
    have h' : HasFDerivAt (G.toFun u) _ y := h.comp y (hasFDerivAt_prodMk_right u y)
    have hi := G.fderiv_injective' u y
    rw [h'.fderiv] at hi
    exact fun a b e => hi e

section

variable (G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3)
  (hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2)

include hG

theorem contMDiff_read :
    ContMDiff 𝓘(ℝ, ℝ × R3) (𝓡 3) ∞ fun p : ℝ × R3 => G p.1 (Knot.stereoInv p.2) :=
  hG.comp (contDiff_fst.contMDiff.prodMk
    (Knot.contMDiff_stereoInv.comp contDiff_snd.contMDiff))

theorem isOpen_readSource :
    IsOpen {p : ℝ × R3 | G p.1 (Knot.stereoInv p.2) ≠ Knot.spherePole} :=
  isOpen_ne.preimage (contMDiff_read G hG).continuous

theorem contDiffOn_read :
    ContDiffOn ℝ ∞
      (fun p : ℝ × R3 => Knot.stereoProj (G p.1 (Knot.stereoInv p.2) : EuclideanSpace ℝ (Fin 4)))
      {p | G p.1 (Knot.stereoInv p.2) ≠ Knot.spherePole} :=
  contMDiffOn_iff_contDiffOn.1 (Knot.contMDiffOn_stereoProj_coe.comp
    (contMDiff_read G hG).contMDiffOn fun _ hp => hp)

omit hG

/-- A smooth family of diffeomorphisms of the 3-sphere read in space. -/
def ofDiffeos : Motion where
  source := {p | G p.1 (Knot.stereoInv p.2) ≠ Knot.spherePole}
  isOpen_source' := isOpen_readSource G hG
  toFun p := Knot.stereoProj (G p.1 (Knot.stereoInv p.2) : EuclideanSpace ℝ (Fin 4))
  contDiffOn' := contDiffOn_read G hG
  injOn' u := fun y hy y' hy' h => by
    refine Knot.stereoInv_injective ((G u).injective ?_)
    have hy₁ : G u (Knot.stereoInv y) ≠ Knot.spherePole := hy
    have hy₂ : G u (Knot.stereoInv y') ≠ Knot.spherePole := hy'
    exact (Knot.stereoInv_stereoProj_of_ne_spherePole hy₁).symm.trans
      ((congrArg Knot.stereoInv h).trans (Knot.stereoInv_stereoProj_of_ne_spherePole hy₂))
  injective_fderiv' p hp := by
    obtain ⟨u, y⟩ := p
    have hG' := (((contDiffOn_read G hG).contDiffAt
      ((isOpen_readSource G hG).mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    set x := Knot.stereoProj (G u (Knot.stereoInv y) : EuclideanSpace ℝ (Fin 4))
    set back : R3 → R3 := fun z =>
      Knot.stereoProj ((G u).symm (Knot.stereoInv z) : EuclideanSpace ℝ (Fin 4))
    have hne : (G u).symm (Knot.stereoInv x) ≠ Knot.spherePole := by
      rw [Knot.stereoInv_stereoProj_of_ne_spherePole hp, Diffeomorph.symm_apply_apply]
      exact Knot.stereoInv_ne_spherePole y
    have hc : ContMDiff 𝓘(ℝ, R3) (𝓡 3) ∞ fun z => (G u).symm (Knot.stereoInv z) :=
      (G u).symm.contMDiff.comp Knot.contMDiff_stereoInv
    have hb : DifferentiableAt ℝ back x :=
      ((contMDiffOn_iff_contDiffOn.1 (Knot.contMDiffOn_stereoProj_coe.comp hc.contMDiffOn
        (s := {z | (G u).symm (Knot.stereoInv z) ≠ Knot.spherePole}) fun _ hz => hz)).contDiffAt
          ((isOpen_ne.preimage hc.continuous).mem_nhds hne)).differentiableAt (by simp)
    have hev : (fun y' => back (Knot.stereoProj
        (G u (Knot.stereoInv y') : EuclideanSpace ℝ (Fin 4)))) =ᶠ[𝓝 y] id :=
      eventually_of_mem (((isOpen_readSource G hG).preimage
        (continuous_const.prodMk continuous_id)).mem_nhds hp) fun y' hy' => by
          have hy' : G u (Knot.stereoInv y') ≠ Knot.spherePole := hy'
          show back _ = y'
          simp only [back]
          rw [Knot.stereoInv_stereoProj_of_ne_spherePole hy', Diffeomorph.symm_apply_apply,
            Knot.stereoProj_stereoInv]
    have h1 := hb.hasFDerivAt.comp y (hG'.comp y (hasFDerivAt_prodMk_right u y))
    have h := h1.unique ((hasFDerivAt_id y).congr_of_eventuallyEq hev)
    intro a b e
    have ha := DFunLike.congr_fun h a
    have hb' := DFunLike.congr_fun h b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply] at ha hb'
    simp only at e
    rw [e] at ha
    exact ha.symm.trans hb'

end

variable {G : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
  {hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => G q.1 q.2}

/-- The points that do not go to the pole. -/
theorem mem_source_ofDiffeos {u : ℝ} {y : R3} :
    (u, y) ∈ (ofDiffeos G hG).source ↔ G u (Knot.stereoInv y) ≠ Knot.spherePole := Iff.rfl

/-- The motion is the family in coordinates of space. -/
theorem stereoInv_ofDiffeos {u : ℝ} {y : R3} (h : (u, y) ∈ (ofDiffeos G hG).source) :
    Knot.stereoInv ((ofDiffeos G hG).toFun (u, y)) = G u (Knot.stereoInv y) :=
  Knot.stereoInv_stereoProj_of_ne_spherePole h

/-- Where the family is at rest the motion is at rest. -/
theorem ofDiffeos_of_eq_self {u : ℝ} (h : ∀ z, G u z = z) (y : R3) :
    (ofDiffeos G hG).toFun (u, y) = y := by
  show Knot.stereoProj (G u (Knot.stereoInv y) : EuclideanSpace ℝ (Fin 4)) = y
  rw [h, Knot.stereoProj_stereoInv]

/-- A time at which the family keeps the orientation of the sphere keeps that of space. -/
theorem spaceDet_ofDiffeos_pos {u : ℝ}
    (hg : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) (G u)) {y : R3}
    (hy : (u, y) ∈ (ofDiffeos G hG).source) :
    0 < spaceDet ((ofDiffeos G hG).spaceDeriv (u, y)) := by
  rw [spaceDet_eq_det, spaceDeriv_eq_fderiv _ hy]
  refine det_fderiv_pos_of_preservesAt ?_
  let o₃ := Manifold.Orientation.euclidean 3
  let o := Manifold.sphereOrientation 3
  let ψ : S3 → R3 := fun z => Knot.stereoProj (z : EuclideanSpace ℝ (Fin 4))
  have hy' : G u (Knot.stereoInv y) ≠ Knot.spherePole := hy
  have hψ : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (G u (Knot.stereoInv y)) :=
    ((Knot.contMDiffOn_stereoProj_coe.contMDiffAt
      (isOpen_compl_singleton.mem_nhds hy')).mdifferentiableAt (by simp))
  obtain ⟨v, hv⟩ : ∃ v, Knot.stereoInv v = G u (Knot.stereoInv y) :=
    ⟨_, Knot.stereoInv_stereoProj_of_ne_spherePole hy'⟩
  have hid : o₃.PreservesAt o₃ (ψ ∘ Knot.stereoInv) v := by
    rw [show ψ ∘ Knot.stereoInv = id from funext Knot.stereoProj_stereoInv]
    exact Manifold.Orientation.preservesAt_id _ _
  have hψp : o.PreservesAt o₃ ψ (G u (Knot.stereoInv y)) :=
    hv ▸ (Knot.preserves_stereoInv v).of_comp_right hid (hv ▸ hψ)
      (Knot.contMDiff_stereoInv.mdifferentiable (by simp) v)
  have hk : o₃.PreservesAt o (fun z => G u (Knot.stereoInv z)) y :=
    Manifold.Orientation.PreservesAt.comp (hg _) (Knot.preserves_stereoInv y)
      ((G u).contMDiff.mdifferentiable (by simp) _)
      (Knot.contMDiff_stereoInv.mdifferentiable (by simp) _)
  exact Manifold.Orientation.PreservesAt.comp (f := fun z => G u (Knot.stereoInv z)) hψp hk hψ
    (((G u).contMDiff.comp Knot.contMDiff_stereoInv).mdifferentiable (by simp) y)

end Motion

end Lasagna.GlTwo

end
