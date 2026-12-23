/-
The orientation of the products of the interval and the ends of open handlebodies.
-/
import Canon.Lemmas.FloerAnalysis.Diag.SmoothDiagram
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Ends
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.PlanarDomain.Orientation
import Canon.Manifold.Orientation.Interval
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The orientation of the ends

The polar coordinates at a corner of the triangle preserve the orientation: the ray turns around the
corner and the time leads away from it.

## Main results

* `FloerAnalysis.TripleManifold.preserves_toPlane`
-/

open Set Module
open Manifold (lineOrientation)
open PlanarDomain (planeOrientation)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.TripleManifold

/-- The velocity of the polar coordinates along the parameter of the ray. -/
def rayVelocity (l : ℝ) : Fin 3 → ℂ := ![⟨-(1 + l), 1 + l⟩, ⟨1 + l, 0⟩, ⟨0, -(1 + l)⟩]

/-- The velocity of the polar coordinates along a ray. -/
def coordVelocity (r : ℝ) : Fin 3 → ℂ := ![⟨-r, -(1 - r)⟩, ⟨-(1 - r), 1⟩, ⟨1, -r⟩]

/-- The derivative of the polar coordinates in the parameter of the ray. -/
theorem hasDerivAt_polar_fst (i : Fin 3) (r l : ℝ) :
    HasDerivAt (fun r => polar i r l) (rayVelocity l i) r := by
  have h : (fun r => polar i r l) = fun r : ℝ => polar i 0 l + r • rayVelocity l i := by
    funext r
    fin_cases i <;> refine Complex.ext ?_ ?_ <;> simp [polar, rayVelocity] <;> ring
  rw [h]
  simpa using ((hasDerivAt_id r).smul_const (rayVelocity l i)).const_add (polar i 0 l)

/-- The derivative of the polar coordinates along a ray. -/
theorem hasDerivAt_polar_snd (i : Fin 3) (r l : ℝ) :
    HasDerivAt (fun l => polar i r l) (coordVelocity r i) l := by
  have h : (fun l => polar i r l) = fun l : ℝ => polar i r 0 + l • coordVelocity r i := by
    funext l
    fin_cases i <;> refine Complex.ext ?_ ?_ <;> simp [polar, coordVelocity] <;> ring
  rw [h]
  simpa using ((hasDerivAt_id l).smul_const (coordVelocity r i)).const_add (polar i r 0)

/-- The two velocities are a positive basis of the plane off the corner. -/
theorem im_conj_rayVelocity_mul (i : Fin 3) (r l : ℝ) :
    ((starRingEnd ℂ) (rayVelocity l i) * coordVelocity r i).im = 1 + l := by
  fin_cases i <;> simp [rayVelocity, coordVelocity]
  ring

/-- The polar coordinates with the time in place of the barycentric coordinate. -/
def timePolar (i : Fin 3) (x : ℝ × ℝ) : ℂ := polar i x.1 (Real.tanh x.2)

/-- These coordinates are smooth. -/
theorem contDiff_timePolar (i : Fin 3) : ContDiff ℝ ∞ (timePolar i) :=
  (contDiff_polar i).comp (contDiff_fst.prodMk (contDiff_tanh.comp contDiff_snd))

/-- The differential of the polar coordinates on the product of two lines. -/
theorem hasMFDerivAt_timePolar (i : Fin 3) (x : ℝ × ℝ) :
    HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℂ) (timePolar i) x (fderiv ℝ (timePolar i) x) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact ((contDiff_timePolar i).differentiable (by simp) x).hasFDerivAt.hasMFDerivAt

/-- The polar coordinates preserve the orientation of the plane. -/
theorem preserves_timePolar (i : Fin 3) :
    (lineOrientation.prod lineOrientation).Preserves planeOrientation (timePolar i) := fun x => by
  have hd := ((contDiff_timePolar i).differentiable (by simp) x).hasFDerivAt
  have h1 : fderiv ℝ (timePolar i) x (1, 0) = rayVelocity (Real.tanh x.2) i :=
    (HasFDerivAt.comp_hasDerivAt (f := fun r => (r, x.2)) x.1 hd
      (HasDerivAt.prodMk (hasDerivAt_id' x.1) (hasDerivAt_const x.1 x.2))).unique
      (hasDerivAt_polar_fst i x.1 (Real.tanh x.2))
  have h2 : fderiv ℝ (timePolar i) x (0, 1) = (1 - Real.tanh x.2 ^ 2) • coordVelocity x.1 i :=
    (HasFDerivAt.comp_hasDerivAt (f := fun t => (x.1, t)) x.2 hd
      (HasDerivAt.prodMk (hasDerivAt_const x.2 x.1) (hasDerivAt_id' x.2))).unique
      ((hasDerivAt_polar_snd i x.1 (Real.tanh x.2)).scomp x.2 (hasDerivAt_tanh x.2))
  refine Manifold.Orientation.preservesAt_of_basis_det_pos
    (by simp : finrank ℝ (ℝ × ℝ) = 2) Complex.finrank_real_complex (Basis.finTwoProd ℝ)
    Complex.basisOneI (_root_.Orientation.prod_singleton_orientation (R := ℝ))
    (PlanarDomain.planeOrientation_toFun _) ?_
  rw [(hasMFDerivAt_timePolar i x).mfderiv]
  have h4 := PlanarDomain.basisOneI_det fun j => fderiv ℝ (timePolar i) x (Basis.finTwoProd ℝ j)
  rw [Basis.finTwoProd_zero, Basis.finTwoProd_one, h1, h2, mul_smul_comm, Complex.smul_im,
    im_conj_rayVelocity_mul] at h4
  obtain ⟨h5, h6⟩ := tanh_mem_Ioo x.2
  exact lt_of_lt_of_eq (smul_pos (by nlinarith) (by linarith)) h4.symm

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]

omit [IsManifold 𝓘(ℝ, ℂ) ∞ S] in
/-- With the line in front of the surface the ends are differentiable. -/
theorem mdifferentiableAt_timePolar_prod (i : Fin 3) (q : ℝ × ℝ × S) :
    MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (fun q : ℝ × ℝ × S => (timePolar i (q.1, q.2.1), q.2.2)) q :=
  ((hasMFDerivAt_timePolar i _).mdifferentiableAt.comp q (mdifferentiableAt_fst.prodMk
    (mdifferentiableAt_fst.comp q mdifferentiableAt_snd))).prodMk
      (mdifferentiableAt_snd.comp q mdifferentiableAt_snd)

/-- With the line in front of the surface the ends preserve the orientation. -/
theorem preserves_timePolar_prod (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) (i : Fin 3) :
    (lineOrientation.prod (lineOrientation.prod oS)).Preserves (planeOrientation.prod oS)
      (fun q => (timePolar i (q.1, q.2.1), q.2.2)) := fun q =>
  (Manifold.Orientation.preserves_prodAssoc lineOrientation lineOrientation oS
    ((q.1, q.2.1), q.2.2)).of_comp_right
    (ψ := fun q : ℝ × ℝ × S => (timePolar i (q.1, q.2.1), q.2.2))
    (Manifold.Orientation.PreservesAt.prodMap (preserves_timePolar i _)
      (Manifold.Orientation.preservesAt_id oS q.2.2)
      (hasMFDerivAt_timePolar i _).mdifferentiableAt mdifferentiableAt_id)
    (mdifferentiableAt_timePolar_prod i q)
    ((mdifferentiableAt_fst.comp _ mdifferentiableAt_fst).prodMk
      ((mdifferentiableAt_snd.comp _ mdifferentiableAt_fst).prodMk mdifferentiableAt_snd))

/-- The map of the product of the interval and the end to the product of the plane and the surface
preserves the orientation. -/
theorem preserves_toPlane (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S) (i : Fin 3) :
    ((Manifold.Orientation.icc 0 1).prod (oS.prod Diag.lineOrientation)).Preserves
      (planeOrientation.prod oS) (toPlane i) := by
  have h0 : ∀ q : unitInterval × S × ℝ, (q.1 : ℝ) < 1 →
      ((Manifold.Orientation.icc 0 1).prod (oS.prod lineOrientation)).PreservesAt
        (planeOrientation.prod oS) (toPlane i) q := fun q hq => by
    have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : unitInterval → ℝ) q.1 :=
      (contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt (by simp)
    have hswap : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (Prod.swap : S × ℝ → ℝ × S) q.2 := mdifferentiableAt_snd.prodMk mdifferentiableAt_fst
    have h1 := (Manifold.Orientation.preservesAt_subtypeVal_icc hq).prodMap
      (Manifold.Orientation.preserves_prod_swap_of_even oS lineOrientation
        (by simp [Complex.finrank_real_complex]) q.2) hval hswap
    exact Manifold.Orientation.PreservesAt.comp (preserves_timePolar_prod oS i _) h1
      (mdifferentiableAt_timePolar_prod i _) (hval.prodMap hswap)
  intro q
  refine Manifold.Orientation.preservesAt_of_mem_closure
    ((contMDiff_toPlane i q).of_le (by simp)) (bijective_mfderiv_toPlane i q)
    (closure_mono (s := Iio 1 ×ˢ univ) (fun x hx => h0 x hx.1) ?_)
  rw [closure_prod_eq, closure_univ, closure_Iio' ⟨0, zero_lt_one⟩]
  exact ⟨q.1.2.2, trivial⟩

end FloerAnalysis.TripleManifold
