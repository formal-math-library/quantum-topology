/-
Lemmas only: the slope of a lens space surgery and the surgery on the mirror image.
-/
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.SphereLinkingClass
import Canon.Lemmas.Knot.SphereReflection
import Canon.Lemmas.Manifold3.LensSpace.Projection
import Canon.Lemmas.Manifold3.OrientedSurgeryMirror
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Manifold3.OrientedLensSpace

/-!
# The slope of a lens space surgery

The first homology of an integral surgery on a knot in the three-sphere has the size of the slope,
so a surgery that gives `L(n, q)` has slope `n` or `-n`.  With the orientation of the result
reversed it is the surgery of the opposite slope on the mirror image.

## Main results

* `FurtherProofs.LensSpaceIntegral.natAbs_eq_of_surgery`: the slope is `n` or `-n`;
* `FurtherProofs.LensSpaceIntegral.exists_surgery_mirror`: the surgery on the mirror image.
-/

open Metric Knot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

attribute [local instance] Manifold3.finrank_real_complexPlane_eq_three_add_one
attribute [local instance 50] instIsManifoldOfNatWithTopENatOfMinSmoothness
  instIsManifoldOfNatWithTopENatOfMinSmoothness_1 instIsManifoldMinSmoothnessOfNatWithTopENat
  instIsManifoldMinSmoothnessOfNatWithTopENat_1

variable {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Tube K}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- An integral surgery homeomorphic to a lens space `L(n, q)` has slope `n` or `-n`. -/
theorem natAbs_eq_of_surgery {L : Type} [TopologicalSpace L]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [IsManifold (𝓡 3) ∞ L]
    {oL : Manifold.Orientation (𝓡 3) L} (hT : T.IsZeroFramed) {p : ℤ}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![1] oM)
    {n : ℕ} {q : ℤ} (hL : Manifold3.IsOrientedLensSpace n q oL) (h : M ≃ₜ L) :
    p.natAbs = n := by
  obtain ⟨hn, π, hπ, -⟩ := hL
  let x : M := h.symm (π (Manifold3.complexCoordinates Manifold3.ComplexSphere.samplePoint))
  obtain ⟨e⟩ := hM.nonempty_abelianization_mulEquiv_zmod_sphereLinkingNumber x
  rw [(T.abelianization_parallel_eq_one_iff 0 (T.parallelLoop 0) fun _ => rfl).1 (hT 0), mul_zero,
    add_zero, Matrix.cons_val_zero] at e
  obtain ⟨f⟩ := hπ.nonempty_fundamentalGroup_mulEquiv hn (h x)
  let g : FundamentalGroup M x ≃* FundamentalGroup L (h x) :=
    MulEquiv.ofBijective _ (FundamentalGroup.map_homeomorph_bijective h x)
  have hc := Nat.card_congr (e.symm.trans ((g.trans f).abelianizationCongr.trans
    Abelianization.equivOfComm.symm)).toEquiv
  rwa [Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod,
    Nat.card_zmod] at hc

/-- With the orientation reversed, the surgery of slope `p / q` on a knot is the surgery of slope
`-p / q` on its mirror image. -/
theorem exists_surgery_mirror (hT : T.IsZeroFramed) {p q : ℤ}
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T ![p] ![q] oM) :
    ∃ T' : Tube (K.mapDiffeo Braid.reflectDiffeomorph), T'.IsZeroFramed ∧
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T' ![-p] ![q] (-oM) := by
  refine ⟨(T.mapDiffeo Braid.reflectDiffeomorph).conj, (Tube.isZeroFramed_conj_iff _).2
    ((Tube.isZeroFramed_mapDiffeo_iff T _).2 hT), ?_⟩
  have h := hM.mapDiffeo_conj Braid.reflectDiffeomorph_reverses
  rwa [show (fun i => -(![p] i)) = ![-p] from funext fun i => by fin_cases i; rfl] at h

end FurtherProofs.LensSpaceIntegral
