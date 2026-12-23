/-
Perturbations of the complex structure of ℂ³ at the disc on the toric brane.
-/
import Canon.Lemmas.FurtherProofs.SkeinCount.ConstantPerturbation
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Curve
import Canon.Lemmas.FurtherProofs.SkeinCount.ToricDisc.Tame
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Perturbations at the disc on the toric brane

The structure `i` of `ℂ³`, changed near the centre of the disc, is an almost complex structure for
which the disc is not holomorphic.

## Main definitions and results

* `SkeinCount.ToricDisc.bent`: the changed structures.
* `SkeinCount.ToricDisc.isHolomorphic_bareDisc_bent_iff`: the disc is not holomorphic for them.
* `SkeinCount.ToricDisc.bentBranches`: perturbations with such branches.
-/

open Canon.Models.CayleyDisc Set SkeinsOnBranes
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace SkeinCount.ToricDisc

/-- A bump function about the centre of the disc. -/
def bump : ContDiffBump (0 : ℂ × ℂ × ℂ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- The complex structure, changed near the centre of the disc by a small number that vanishes
only for `c = 0`. -/
def bent (c : ℝ) (x : ℂ × ℂ × ℂ) :
    TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ × ℂ × ℂ) x :=
  structureMap (1 / 2) (c / (1 + |c|) * bump x : ℝ)

/-- The changed structure is an almost complex structure. -/
theorem isAlmostComplexStructure_bent (c : ℝ) : IsAlmostComplexStructure (bent c) where
  comp_self x := by
    ext1 v
    exact structureMap_structureMap (1 / 2) _ v
  contMDiff x₀ := (contMDiffAt_endSection_model_iff _ x₀).2
    ((contDiff_structureMap (1 / 2)).comp
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul bump.contDiff))).contDiffAt

/-- The changed structure is tame. -/
theorem isTamed_bent (c : ℝ) : symplectic.IsTamed (bent c) := by
  refine ⟨isAlmostComplexStructure_bent c, fun x v hv => form_structureMap_pos ?_ hv⟩
  rw [Complex.norm_real, norm_mul, norm_div, Real.norm_of_nonneg bump.nonneg, Real.norm_eq_abs,
    Real.norm_of_nonneg (by positivity : 0 ≤ 1 + |c|), abs_of_pos one_half_pos]
  refine mul_le_of_le_one_right one_half_pos.le (mul_le_one₀ ?_ bump.nonneg bump.le_one)
  exact (div_le_one (by positivity)).2 (lt_one_add |c|).le

/-- Away from the centre of the disc nothing is changed. -/
theorem bent_of_notMem (c : ℝ) {x : ℂ × ℂ × ℂ} (hx : x ∉ Metric.closedBall 0 (1 / 2)) :
    bent c x = acs 0 x := by
  have h : bump x = 0 := bump.zero_of_le_dist (not_le.1 hx).le
  ext1 v
  refine (structureMap_apply _ _ _).trans (Eq.trans ?_ (structureMap_apply _ _ _).symm)
  simp [h]

/-- For the parameter zero nothing is changed. -/
theorem bent_zero : bent 0 = acs 0 := by
  funext x
  ext1 v
  refine (structureMap_apply _ _ _).trans (Eq.trans ?_ (structureMap_apply _ _ _).symm)
  simp

/-- The disc is not holomorphic for the changed structures. -/
theorem isHolomorphic_bareDisc_bent_iff {c : ℝ} :
    bareDisc.IsHolomorphic (fun _ => bent c) ↔ c = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ bent_zero ▸ isHolomorphic_bareDisc 0⟩
  have h1 := (mfderiv_disc Disc.middle (EuclideanSpace.single 0 1)).symm.trans
    ((h.2 Disc.middle).trans (congrArg (bent c (disc Disc.middle))
      (mfderiv_disc Disc.middle (EuclideanSpace.single 1 1))))
  have h2 : velocity Disc.middle (EuclideanSpace.single 1 1) ≠ 0 := fun h => by
    simpa using congrArg (fun v => v 1) (eq_zero_of_velocity_eq_zero h)
  have h3 : bump (disc Disc.middle) = 1 := by
    rw [disc, Disc.val_middle]
    exact bump.one_of_mem_closedBall (Metric.mem_closedBall_self bump.rIn_pos.le)
  have h4 := congrArg (fun b : ℂ × ℂ × ℂ => b.2.1) (h1.trans (structureMap_apply _ _ _))
  have h5 : (1 + |c| : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 0 < 1 + |c|).ne'
  simpa [h2, h3, h5] using h4

/-- The ball about the centre of the disc misses the brane. -/
theorem disjoint_closedBall_torus : Disjoint (Metric.closedBall 0 (1 / 2)) (range torus) := by
  refine disjoint_left.2 fun b hb => ?_
  rintro ⟨m, rfl⟩
  have h1 : ‖horizontal m.1 / ‖horizontal m.1‖ * √(1 + ‖level m.1‖ ^ 2)‖ ≤ 1 / 2 :=
    (norm_fst_le (torus m)).trans (mem_closedBall_zero_iff.1 hb)
  rw [norm_mul, norm_div, Complex.norm_real, norm_norm, Complex.norm_real, div_self
    (norm_ne_zero_iff.2 (mem_thickening_punctured.1 m.2)), one_mul] at h1
  have h2 : 1 ≤ √(1 + ‖level m.1‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith)
  linarith [Real.le_norm_self √(1 + ‖level m.1‖ ^ 2)]

/-- A perturbation with the branches `bent (c k)`. -/
def bentBranches {N : ℕ} (hN : 0 < N) (c : Fin N → ℝ) :
    Perturbation symplectic (acs 0) (range torus) :=
  .ofBranches (isAlmostComplexStructure_acs 0) isTamed_acs_zero hN
    (fun k => isAlmostComplexStructure_bent (c k)) (fun k => isTamed_bent (c k))
    (isCompact_closedBall 0 (1 / 2)) disjoint_closedBall_torus fun k _ => bent_of_notMem (c k)

end SkeinCount.ToricDisc
