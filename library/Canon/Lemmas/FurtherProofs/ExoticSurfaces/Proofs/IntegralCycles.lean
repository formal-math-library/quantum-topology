/-
Integral chains of labelled states among those over the Gaussian integers.
-/
import Canon.Knot.BallSurface.Proofs.Khovanov.ChainTransfer

/-!
# Integral chains among Gaussian ones

Formal maps, dots and the differential have integral coefficients.  So a statement on homology over
the Gaussian integers holds for integral cycles over the integers.

## Main definitions and results

* `FurtherProofs.ExoticSurfaces.toGaussian`: an integral chain over the Gaussian integers;
* `FurtherProofs.ExoticSurfaces.mem_range_of_toGaussian_mem_range`.
-/

noncomputable section

open CategoryTheory
open Canon (LinkDiagram)
open Canon.LinkHomology
open Canon.VirtualTangleDiagram (ofLinkDiagram)
open TopologicalFour.BallSurfaces

attribute [local instance] Mat_.linear

namespace FurtherProofs.ExoticSurfaces

variable {D D' : LinkDiagram}

/-- An integral chain as one over the Gaussian integers. -/
def toGaussian : Chains ℤ D →+ Chains GaussianInt D where
  toFun v g := v g
  map_zero' := funext fun _ => Int.cast_zero
  map_add' _ _ := funext fun _ => Int.cast_add _ _

theorem formalChains_toGaussian {hD : (ofLinkDiagram D).IsPlanar}
    {hD' : (ofLinkDiagram D').IsPlanar}
    (φ : (ofLinkDiagram D).bracket ℤ hD ⟶ (ofLinkDiagram D').bracket ℤ hD') (v : Chains ℤ D) :
    formalChains GaussianInt φ (toGaussian v) = toGaussian (formalChains ℤ φ v) := by
  funext g'
  refine Eq.trans ?_ (Int.cast_sum _ _).symm
  exact Finset.sum_congr rfl fun g _ => (Int.cast_mul _ _).symm

theorem pointDot_toGaussian (p : MarkedPoint D.toUnorientedDiagram) (v : Chains ℤ D) :
    pointDot GaussianInt D p (toGaussian v) = toGaussian (pointDot ℤ D p v) := by
  funext ⟨B, y⟩
  show _ = ((pointDot ℤ D p v ⟨B, y⟩ : ℤ) : GaussianInt)
  rw [pointDot_apply, pointDot_apply]
  split_ifs
  · rfl
  · exact Int.cast_zero.symm

theorem khovanovDifferential_toGaussian (hP : D.IsPlanar) (hD : (ofLinkDiagram D).IsPlanar)
    (v : Chains ℤ D) : khovanovDifferential GaussianInt D (toGaussian v) =
      toGaussian (khovanovDifferential ℤ D v) := by
  rw [← familyChains_differential (hD := hD) hP, ← familyChains_differential (hD := hD) hP]
  funext g'
  refine Eq.trans ?_ (Int.cast_sum _ _).symm
  exact Finset.sum_congr rfl fun g _ => (Int.cast_mul _ _).symm

/-- An integral chain that bounds over the Gaussian integers bounds over the integers. -/
theorem mem_range_of_toGaussian_mem_range (hP : D.IsPlanar) (hD : (ofLinkDiagram D).IsPlanar)
    {v : Chains ℤ D}
    (h : toGaussian v ∈ LinearMap.range (khovanovDifferential GaussianInt D)) :
    v ∈ LinearMap.range (khovanovDifferential ℤ D) := by
  obtain ⟨w, hw⟩ := h
  refine ⟨fun g => (w g).re, ?_⟩
  have e := (re_im_familyChains ((ofLinkDiagram D).bracket ℤ hD).d w).1
  rw [familyChains_differential hP, familyChains_differential hP, hw] at e
  exact e.symm.trans (funext fun g => Zsqrtd.re_intCast _)

end FurtherProofs.ExoticSurfaces

end
