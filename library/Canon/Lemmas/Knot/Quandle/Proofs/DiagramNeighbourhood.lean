/-
An oriented neighbourhood of a knot, with the Wirtinger group of a diagram.
-/
import Canon.Bridge.Proofs.Knot.Link
import Canon.Bridge.Proofs.Knot.Sphere
import Canon.Lemmas.Braid.ClosedBraidTube.Core
import Canon.Lemmas.Knot.Quandle.PeripheralAugmentation
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.VolumeConjecture.KashaevExpansion.Proofs.Orientation.ParallelTube

/-!
# The neighbourhood of a knot framed by a diagram

A knot of space with a diagram has a tube framed by the vertical.  Carried to the 3-sphere it is an
oriented neighbourhood of the knot, and an isomorphism of the group of the knot with the Wirtinger
group of the diagram takes its meridian and its parallel to words in the arcs.

## Main results

* `Knot.exists_isOrientedNeighbourhood_of_visits`: this neighbourhood.
* `Knot.exists_tube_of_periodOne`: a tube of a knot from its map in a parameter of period one.
-/

open Metric Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot

open Canon VolumeConjecture.Expansion.Orientation

variable {D : LinkDiagram} {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- A smooth tube of a knot of space from its map in a parameter of period one. -/
theorem exists_tube_of_periodOne {G : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} (hG : ContDiff ℝ ∞ G)
    (hbij : ∀ a, Function.Bijective (fderiv ℝ G a)) (hJ : ∀ a, 0 < tubeJacobian G a)
    (hper : ∀ s t w w', G (s, w) = G (t, w') ↔ w = w' ∧ ∃ k : ℤ, s = t + k) {t₀ : ℝ}
    (hcore : ∀ s, G (s, 0) = K 0 (2 * Real.pi * (t₀ + s))) :
    ∃ T : Tube K, T.toSphere.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ s w, T 0 (2 * Real.pi * (t₀ + s), w) = G (s, w) := by
  let A : ℝ × ℂ → ℝ × ℂ := fun p => ((2 * Real.pi)⁻¹ * p.1 - t₀, p.2)
  let A' : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hA : ∀ p, HasFDerivAt A A' p := fun p =>
    ((hasFDerivAt_fst.const_mul _).sub_const t₀).prodMk hasFDerivAt_snd
  have hAc : ContDiff ℝ ∞ A := by fun_prop
  have hGA : ∀ p, fderiv ℝ (G ∘ A) p = (fderiv ℝ G (A p)).comp A' := fun p =>
    (((hG.differentiable (by simp)) (A p)).hasFDerivAt.comp p (hA p)).fderiv
  let T : Tube K :=
    { toFun := fun _ => G ∘ A
      contMDiff' := fun _ => Tube.contMDiff_of_contDiff (hG.comp hAc)
      periodic' := fun _ t w => by
        refine (hper _ _ _ _).2 ⟨rfl, 1, ?_⟩
        simp only [mul_add]
        rw [inv_mul_cancel₀ (by positivity)]
        push_cast
        ring
      mfderiv_injective' := fun _ p => by
        rw [Tube.mfderiv_eq_fderiv_of_euclidean, hGA]
        refine (hbij _).1.comp fun v w h => ?_
        have h1 : (A' v).1 = (A' w).1 := congrArg Prod.fst h
        have h2 : (A' v).2 = (A' w).2 := congrArg Prod.snd h
        exact Prod.ext (mul_left_cancel₀ (by positivity : (2 * Real.pi)⁻¹ ≠ 0) h1) h2
      injective' := fun i j s t w w' h => by
        obtain ⟨hw, k, hk⟩ := (hper _ _ _ _).1 h
        refine ⟨Subsingleton.elim _ _, hw, k, ?_⟩
        have h2 : (2 * Real.pi)⁻¹ * s = (2 * Real.pi)⁻¹ * t + k := by linarith
        field_simp at h2
        linarith
      core' := fun i t => by
        obtain rfl := Subsingleton.elim i 0
        refine (hcore _).trans (congrArg (K 0) ?_)
        field_simp
        ring }
  refine ⟨T, Tube.preservesOrientation_toSphere T fun i => ⟨(0, 0), ?_⟩, fun s w => ?_⟩
  · refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3)
      Manifold3.finrank_real_prod_complex (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3))
      (Manifold3.realComplexBasis : Module.Basis (Fin 3) ℝ (ℝ × ℂ))
      ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis :
        Module.Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))) Manifold3.stdOrientationRealComplex_eq
      (Module.Basis.orientation_reindex ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).symm ?_
    rw [mfderiv_eq_fderiv]
    show 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i : Fin 3 =>
      fderiv ℝ (G ∘ A) (0, 0) (Manifold3.realComplexBasis i)
    have h1 : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun i : Fin 3 =>
        fderiv ℝ (G ∘ A) (0, 0) (Manifold3.realComplexBasis i)) =
        (2 * Real.pi)⁻¹ * tubeJacobian G (A (0, 0)) := by
      have h0 : A' (1, 0) = (2 * Real.pi)⁻¹ • ((1, 0) : ℝ × ℂ) := by simp [A']
      have h1 : A' (0, 1) = (0, 1) := by simp [A']
      have h2 : A' (0, Complex.I) = (0, Complex.I) := by simp [A']
      rw [Module.Basis.det_apply, Matrix.det_fin_three, tubeJacobian, Matrix.det_fin_three]
      simp only [Module.Basis.toMatrix_apply, Manifold3.realComplexBasis_zero,
        Manifold3.realComplexBasis_one, Manifold3.realComplexBasis_two, hGA,
        ContinuousLinearMap.comp_apply, h0, h1, h2, map_smul]
      simp
      ring
    rw [h1]
    have := hJ (A (0, 0))
    positivity
  · show G (A _) = _
    refine congrArg G (Prod.ext ?_ rfl)
    show (2 * Real.pi)⁻¹ * (2 * Real.pi * (t₀ + s)) - t₀ = s
    field_simp
    ring

/-- **The neighbourhood of a knot framed by a diagram.**  A knot of space with a diagram has in the
3-sphere an oriented neighbourhood for which the group of the knot is the Wirtinger group of the
diagram, the meridian being the generator of the arc after a given visit and the parallel the
product of the upper arcs along the knot. -/
theorem exists_isOrientedNeighbourhood_of_visits (V : D.Visits K.toPeriodOne)
    (v : Fin D.numCrossings × Bool) :
    ∃ (ν : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (t₀ : ℝ)
      (h : IsOrientedNeighbourhood (fun z => ν (z, 0)) ν)
      (e : FundamentalGroup ↥(range fun z : Circle => ν (z, 0))ᶜ (h.isTube.boundaryTorus (1, 1)) ≃*
        D.WirtingerGroup),
      (∀ t, ν (Circle.exp t, 0) = K.toSphere 0 (t + t₀)) ∧
      e (h.isTube.meridian (1, 1)) = D.arcGen (v.1, D.outSlot v.1 v.2) ∧
      e (h.isTube.parallel (1, 1)) =
        D.upperProduct D.arcGen v (Function.minimalPeriod D.nextVisit v) := by
  obtain ⟨G, Φ, s₀, hτ, hΦ, hG, hbij, hJ, hΦG, hcore, -, e, hem, hel⟩ :=
    exists_parallelEmbedding V rfl v
  have hcore' : ∀ s, G (s, 0) = K 0 (2 * Real.pi * (s₀ + s)) := fun s => (hcore s).trans
    (congrArg (fun i : Fin 1 => K i (2 * Real.pi * (s₀ + s))) (Subsingleton.elim (α := Fin 1) _ _))
  have hper : ∀ s t w w', G (s, w) = G (t, w') ↔ w = w' ∧ ∃ k : ℤ, s = t + k := fun s t w w' => by
    rw [← isOpenEmbedding_toSphereThree.injective.eq_iff, ← hΦG, ← hΦG, hΦ.injective.eq_iff,
      Prod.mk_inj, and_comm, Circle.exp_eq_exp]
    refine and_congr_right fun _ => exists_congr fun k => ?_
    rw [mul_comm (k : ℝ), ← mul_add, mul_right_inj' (by positivity)]
  obtain ⟨T, hT, hTG⟩ := exists_tube_of_periodOne hG hbij hJ hper hcore'
  have hΦT : ∀ t w, Φ (Circle.exp t, w) = T.toSphere 0 (t + 2 * Real.pi * s₀, w) := fun t w => by
    have h1 : t = 2 * Real.pi * (t / (2 * Real.pi)) := by field_simp
    rw [h1, hΦG, ← hTG, toSphereThree_eq_stereoInv, add_comm, ← mul_add]
    rfl
  have hν : PreservesOrientation fun p : Circle × closedBall (0 : ℂ) 1 => Φ (p.1, (p.2 : ℂ)) := by
    intro u hu0 hu1
    let a : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 (2 * Real.pi * s₀)
    have h1 := (Tube.preservesOrientation_sphere_iff_cone T.toSphere).1 hT 0 (u + a)
      (by simpa [a] using hu0) (by simpa [a] using hu1)
    refine (IsOrientationPreservingAt.comp (g := fun y => y + a) h1
      (isOrientationPreservingAt_add_right a u)).congr ?_
    have hopen : IsOpen {v : EuclideanSpace ℝ (Fin 4) | v 2 ^ 2 + v 3 ^ 2 < 1} :=
      isOpen_lt (by fun_prop) continuous_const
    filter_upwards [hopen.mem_nhds hu1] with v hv
    have h2 : ‖(⟨v 2, v 3⟩ : ℂ)‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), Complex.sq_norm, Complex.normSq_mk]
      nlinarith [hv]
    have h3 : (discPoint ⟨v 2, v 3⟩ : ℂ) = ⟨v 2, v 3⟩ := by simp [discPoint, max_eq_left h2]
    show T.toSphere.cone 0 (v + a) = v 0 • (Φ (Circle.exp (v 1), discPoint ⟨v 2, v 3⟩)).1
    rw [h3, hΦT]
    simp [Tube.cone, a]
  have h : IsOrientedNeighbourhood (fun z => Φ (z, 0)) Φ := ⟨hΦ, fun _ => rfl, hν⟩
  refine ⟨Φ, 2 * Real.pi * s₀, h, e, fun t => (hΦT t 0).trans (T.toSphere.core 0 _), ?_, ?_⟩
  · rw [← hem]
    refine congrArg e (congrArg (fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (Path.ext (funext fun t => Subtype.ext ?_)))
    show Φ (1, ((1 * Circle.exp (2 * Real.pi * t) : Circle) : ℂ)) =
      Φ (1, ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ))
    rw [one_mul]
  · rw [← hel]
    refine congrArg e (congrArg (fun γ => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
      (Path.ext (funext fun t => Subtype.ext ?_)))
    show Φ (1 * Circle.exp (2 * Real.pi * t), ((1 : Circle) : ℂ)) =
      Φ (Circle.exp (2 * Real.pi * t), ((1 : Circle) : ℂ))
    rw [one_mul]

end Knot

end
