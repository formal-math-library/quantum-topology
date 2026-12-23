import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.PlanarDomain.Polar
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.MeridianSwap
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Geometry.Manifold.Sheaf.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.FindSyntax
import Mathlib.Tactic.Have

/-!
# `S² × D²` less a ball

`S² × D²` embeds in the interior of `D³ × S¹`: a shell times the circle is `S²` times an annulus,
and the annulus contains a disc.  Cutting `D³ × S¹` along the boundary of the embedded copy gives
`S² × D²` as a bordism from the empty manifold to `S² × S¹`, and removing a ball gives the
punctured `S² × D²` as a bordism from the three-sphere.
-/

open Set Function Filter Topology Metric Module FurtherProofs.DInvariant.Manifold.CircleSurgery

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.BordismB

namespace SphereDiscModel

/-- `(a, θ) ↦ (a / |a|, |a| θ)`. -/
def exchange (p : EuclideanSpace ℝ (Fin 3) × Circle) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) :=
  (Schoenflies.sphereRetraction 2 p.1, ‖p.1‖ • circleVector p.2)

/-- Its inverse off `w = 0`. -/
def exchangeInv (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) × Circle :=
  (‖q.2‖ • (q.1 : EuclideanSpace ℝ (Fin 3)),
    PlanarDomain.dir (Complex.orthonormalBasisOneI.repr.symm q.2))

theorem exchangeInv_fst_ne {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hq : q.2 ≠ 0) : (exchangeInv q).1 ≠ 0 :=
  smul_ne_zero (norm_ne_zero_iff.2 hq) (ne_zero_of_mem_unit_sphere q.1)

theorem norm_exchangeInv_fst (q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)) :
    ‖(exchangeInv q).1‖ = ‖q.2‖ := by
  simp [exchangeInv, norm_smul, norm_eq_of_mem_sphere]

theorem exchange_exchangeInv {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hq : q.2 ≠ 0) : exchange (exchangeInv q) = q := by
  refine Prod.ext (Subtype.ext ?_) ?_
  · show (Schoenflies.sphereRetraction 2 (exchangeInv q).1 : EuclideanSpace ℝ (Fin 3)) = q.1
    rw [Schoenflies.coe_sphereRetraction (exchangeInv_fst_ne hq), norm_exchangeInv_fst]
    simp [exchangeInv, smul_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq)]
  · show ‖(exchangeInv q).1‖ • circleVector (exchangeInv q).2 = q.2
    have hw : Complex.orthonormalBasisOneI.repr.symm q.2 ≠ 0 := fun e =>
      hq (Complex.orthonormalBasisOneI.repr.symm.injective (e.trans (map_zero _).symm))
    rw [norm_exchangeInv_fst]
    simp only [exchangeInv, circleVector, PlanarDomain.coe_dir hw, LinearIsometryEquiv.norm_map]
    rw [div_eq_inv_mul, ← Complex.ofReal_inv, ← Complex.real_smul, map_smul,
      LinearIsometryEquiv.apply_symm_apply, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.2 hq), one_smul]

theorem injOn_exchange : InjOn exchange {p | p.1 ≠ 0} := fun p hp q hq e => by
  obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
  dsimp only [exchange] at e1 e2
  have hn : ‖p.1‖ = ‖q.1‖ := by
    simpa [norm_smul, norm_circleVector] using congrArg norm e2
  rw [hn] at e2
  have e3 := smul_right_injective (EuclideanSpace ℝ (Fin 2)) (norm_ne_zero_iff.2 hq) e2
  refine Prod.ext ?_ (Circle.ext (Complex.orthonormalBasisOneI.repr.injective e3))
  have e4 := congrArg Subtype.val e1
  rw [Schoenflies.coe_sphereRetraction hp, Schoenflies.coe_sphereRetraction hq, hn] at e4
  exact smul_right_injective (EuclideanSpace ℝ (Fin 3))
    (inv_ne_zero (norm_ne_zero_iff.2 hq)) e4

theorem contMDiffAt_exchange {p : EuclideanSpace ℝ (Fin 3) × Circle} (hp : p.1 ≠ 0) :
    ContMDiffAt ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) ∞ exchange p :=
  ((Manifold.contMDiffAt_sphereRetraction hp).comp p contMDiffAt_fst).prodMk
    ((((contDiffAt_norm ℝ hp).contMDiffAt).comp p contMDiffAt_fst).smul
      (contMDiff_circleVector.contMDiffAt.comp p contMDiffAt_snd))

theorem isLocalDiffeomorphAt_exchange {p : EuclideanSpace ℝ (Fin 3) × Circle} (hp : p.1 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) ∞ exchange p := by
  obtain ⟨A, hA, -⟩ := Manifold.preservesAt_meridianSwap hp
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [(isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp] with y hy
    exact contMDiffAt_exchange hy
  · rw [show (mfderiv ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) exchange p : _ → _) = A from
      funext fun v => (hA v).symm]
    exact A.bijective

/-- The inverse of the exchange is a local diffeomorphism which preserves orientation. -/
theorem exchangeInv_spec {q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2)}
    (hq : q.2 ≠ 0) :
    IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 1)) ∞ exchangeInv q ∧
      ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).PreservesAt
        ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation) exchangeInv q := by
  have hL := isLocalDiffeomorphAt_exchange (exchangeInv_fst_ne hq)
  have hsrc : q ∈ hL.localInverse.source := by
    have := hL.localInverse_mem_source
    rwa [exchange_exchangeInv hq] at this
  have hleft : hL.localInverse q = exchangeInv q := by
    have := hL.localInverse_left_inv hL.localInverse_mem_target
    rwa [exchange_exchangeInv hq] at this
  have hLi : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 1)) ∞ hL.localInverse q := by
    have := hL.localInverse_isLocalDiffeomorphAt
    rwa [exchange_exchangeInv hq] at this
  have hne : ∀ᶠ y in 𝓝 q, hL.localInverse y = exchangeInv y := by
    filter_upwards [hL.localInverse.open_source.mem_nhds hsrc,
      (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hq,
      hLi.contMDiffAt.continuousAt.preimage_mem_nhds ((isOpen_ne_fun continuous_fst
        continuous_const).mem_nhds (show (hL.localInverse q).1 ≠ 0 from
          hleft.symm ▸ exchangeInv_fst_ne hq))] with y h1 h2 h3
    exact injOn_exchange h3 (exchangeInv_fst_ne h2)
      ((hL.localInverse_right_inv h1).trans (exchange_exchangeInv h2).symm)
  have hd : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 3).prod (𝓡 1)) ∞ exchangeInv q :=
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq hLi hne
  refine ⟨hd, Manifold.Orientation.PreservesAt.of_comp_left
    (Manifold.preservesAt_meridianSwap (exchangeInv_fst_ne hq)) ?_
    ((contMDiffAt_exchange (exchangeInv_fst_ne hq)).mdifferentiableAt (by simp))
    (hd.contMDiffAt.mdifferentiableAt (by simp))⟩
  refine (Manifold.Orientation.preservesAt_id _ q).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne_fun continuous_snd continuous_const).mem_nhds hq] with y hy
  exact (exchange_exchangeInv hy).symm

/-- A point of the plane of norm `1 / 2`. -/
def discCentre : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 (1 / 2)

/-- Translation by the centre after scaling by `1 / 8`. -/
def discMap (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  discCentre + (1 / 8 : ℝ) • v

theorem discMap_spec (v : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ discMap v ∧
      (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2) discMap v := by
  have hf : fderiv ℝ discMap v = (1 / 8 : ℝ) • ContinuousLinearMap.id ℝ _ :=
    (((hasFDerivAt_id v).const_smul (1 / 8 : ℝ)).const_add discCentre).fderiv
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun y =>
      ((contDiff_const.add (contDiff_id.const_smul (1 / 8 : ℝ))).contMDiff).contMDiffAt) ?_,
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_⟩
  · rw [mfderiv_eq_fderiv, hf]
    exact (LinearEquiv.smulOfNeZero ℝ (EuclideanSpace ℝ (Fin 2)) (1 / 8) (by norm_num)).bijective
  · rw [hf]
    show 0 < LinearMap.det ((1 / 8 : ℝ) • (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] _))
    rw [LinearMap.det_smul, LinearMap.det_id]
    positivity

end SphereDiscModel

end FurtherProofs.DInvariant.BordismB
