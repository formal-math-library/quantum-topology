/-
Complex volume forms on the suspension.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Grading
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.JoinedTangent
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Setting
import Mathlib.LinearAlgebra.Transvection.Basic

/-!
# Volume forms on the suspension

A complex volume form on a manifold and the standard one of the planes give one on the suspension.
Its value is expanded by the coordinates of the planes.  So its phase on vectors with parts of given
phases is the product of the phases, a shear over the planes does not change it, and it is
continuous in the charts.

## Main definitions

* `SeidelSmith.suspendedVolume ν`: the volume form on `ℂ^{d+2}`.

## Main results

* `SeidelSmith.suspendedVolume_shear`: shears over the planes.
* `SeidelSmith.exists_suspendedVolume_eq`: the phases.
* `SeidelSmith.continuousOn_volumeInChart_suspendedVolume`: continuity in the charts.
-/

open FarFloer.Signs FloerAnalysis.Orientation HeegaardFloer Set
open SeidelSmith.StripIndex (volumeInChart)
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

variable {d : ℕ} (ν : (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ)

/-- The complex volume form on `ℂ^{d+2}` given by `ν` and the standard form. -/
def suspendedVolume : (Fin (d + (1 + 1)) → ℂ) [⋀^Fin (d + (1 + 1))]→ₗ[ℂ] ℂ :=
  ν (fun i => Pi.single i 1) • (Pi.basisFun ℂ (Fin (d + (1 + 1)))).det

/-- A complex volume form as a determinant. -/
theorem eq_mul_det (w : Fin d → Fin d → ℂ) :
    ν w = ν (fun i => Pi.single i 1) * (Matrix.of w).det := by
  conv_lhs => rw [ν.eq_smul_basis_det (Pi.basisFun ℂ (Fin d))]
  rw [AlternatingMap.smul_apply, Pi.basisFun_det_apply, smul_eq_mul,
    show ⇑(Pi.basisFun ℂ (Fin d)) = fun i => Pi.single i 1 from
      funext (Pi.basisFun_apply ℂ (Fin d))]

variable {ν} in
/-- The suspended form does not vanish. -/
theorem suspendedVolume_ne_zero (hν : ν ≠ 0) : suspendedVolume ν ≠ 0 := by
  refine smul_ne_zero (fun h => hν (AlternatingMap.ext fun w => ?_)) (Module.Basis.det_ne_zero _)
  rw [eq_mul_det, h, zero_mul, AlternatingMap.zero_apply]

/-- The expansion by the last two coordinates. -/
theorem suspendedVolume_apply (w : Fin (d + (1 + 1)) → Fin d → ℂ)
    (t : Fin (d + (1 + 1)) → Fin (1 + 1) → ℂ) :
    suspendedVolume ν (fun i => joinEquiv d (1 + 1) (w i, t i)) =
      ∑ i : Fin (d + 1 + 1), ∑ j : Fin (d + 1),
        (-1) ^ (i + (d + 1) : ℕ) * t i 1 * ((-1) ^ (j + d : ℕ) * t (i.succAbove j) 0 *
          ν fun k => w (i.succAbove (j.succAbove k))) := by
  set A := Matrix.of fun i => joinEquiv d (1 + 1) (w i, t i)
  rw [suspendedVolume, AlternatingMap.smul_apply, Pi.basisFun_det_apply, smul_eq_mul]
  refine (congrArg _ (Matrix.det_succ_column (n := d + 1) A (Fin.last (d + 1)))).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.det_succ_column _ (Fin.last d), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : (A.submatrix i.succAbove (Fin.last (d + 1)).succAbove).submatrix j.succAbove
      (Fin.last d).succAbove = Matrix.of fun k => w (i.succAbove (j.succAbove k)) := by
    ext k l
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.succAbove_last, Fin.succAbove_last]
    exact joinEquiv_castAdd _ l
  have e1 : A i (Fin.last (d + 1)) = t i 1 := joinEquiv_natAdd (w i, t i) 1
  have e2 : A (i.succAbove j) (Fin.last d).castSucc = t (i.succAbove j) 0 :=
    joinEquiv_natAdd (w (i.succAbove j), t (i.succAbove j)) 0
  rw [e, Matrix.submatrix_apply, Fin.succAbove_last, e1, e2,
    eq_mul_det ν fun k => w (i.succAbove (j.succAbove k))]
  simp only [Fin.val_last]
  ring

/-- A shear over the last two coordinates does not change the volume. -/
theorem suspendedVolume_shear (X : Fin d → ℂ) (f : (Fin (1 + 1) → ℂ) →ₗ[ℂ] ℂ)
    (w : Fin (d + (1 + 1)) → Fin d → ℂ) (t : Fin (d + (1 + 1)) → Fin (1 + 1) → ℂ) :
    suspendedVolume ν (fun i => joinEquiv d (1 + 1) (w i + f (t i) • X, t i)) =
      suspendedVolume ν (fun i => joinEquiv d (1 + 1) (w i, t i)) := by
  have hf : ∀ v, (f ∘ₗ LinearMap.funLeft ℂ ℂ (Fin.natAdd d)) (joinEquiv d (1 + 1) v) = f v.2 :=
    fun v => congrArg f (funext (joinEquiv_natAdd v))
  set S := LinearMap.transvection (f ∘ₗ LinearMap.funLeft ℂ ℂ (Fin.natAdd d))
    (joinEquiv d (1 + 1) (X, 0))
  have hS : (fun i => joinEquiv d (1 + 1) (w i + f (t i) • X, t i)) =
      S ∘ fun i => joinEquiv d (1 + 1) (w i, t i) := funext fun i => by
    rw [Function.comp_apply, LinearMap.transvection.apply, hf, ← joinEquiv_smul, ← map_add]
    simp
  rw [suspendedVolume, AlternatingMap.smul_apply, AlternatingMap.smul_apply, hS,
    Module.Basis.det_comp, LinearMap.transvection.det, hf, map_zero, add_zero, one_mul]

/-- The volume of vectors whose parts have given phases. -/
theorem exists_suspendedVolume_eq (u : ℂ) (e : Fin (1 + 1) → ℂ)
    {w : Fin (d + (1 + 1)) → Fin d → ℂ} (x : Fin (d + (1 + 1)) → Fin (1 + 1) → ℝ)
    (h : ∀ k : Fin d → Fin (d + (1 + 1)), ∃ c : ℝ, ν (fun i => w (k i)) = c * u) :
    ∃ c : ℝ, suspendedVolume ν (fun i => joinEquiv d (1 + 1) (w i, fun j => x i j * e j)) =
      c * (u * (e 0 * e 1)) := by
  choose c hc using h
  refine ⟨∑ i : Fin (d + 1 + 1), ∑ j : Fin (d + 1), (-1) ^ (i + (d + 1) : ℕ) * x i 1 *
    ((-1) ^ (j + d : ℕ) * x (i.succAbove j) 0 * c fun k => i.succAbove (j.succAbove k)), ?_⟩
  rw [suspendedVolume_apply]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hc fun k => i.succAbove (j.succAbove k)]
  ring

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-- The charts of the plane without `-i` have the derivative one. -/
theorem hasMFDerivAt_extChartAt_plane (x ζ : puncturedPlane) :
    HasMFDerivAt 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, Fin 1 → ℂ) (extChartAt 𝓘(ℝ, Fin 1 → ℂ) x) ζ
      (1 : (Fin 1 → ℂ) →L[ℝ] Fin 1 → ℂ) := by
  have h := (contMDiff_subtype_val (I := 𝓘(ℝ, Fin 1 → ℂ)) (n := ∞) ζ).mdifferentiableAt
    (by simp) |>.hasMFDerivAt
  rw [FarFloer.Sutured.mfderiv_opens_val] at h
  exact h.congr_of_eventuallyEq (.of_forall (FarFloer.Sutured.extChartAt_opens_apply _ x))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- The derivative of a chart of the suspension. -/
theorem chartDeriv_suspension {z q : M × PlanePair}
    (hq : q.1 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z.1).source) : chartDeriv (d := d + (1 + 1)) z q =
      blockMap (joinSplitting d (1 + 1)) (chartDeriv z.1 q.1) 1 := by
  have h := hasMFDerivAt_extChartAt_join (hasMFDerivAt_extChartAt_plane z.2.1 q.2.1)
    (hasMFDerivAt_extChartAt_plane z.2.2 q.2.2)
  rw [blockMap_one] at h
  exact (hasMFDerivAt_extChartAt_join ((contMDiffAt_extChartAt' (n := ∞)
    (by rwa [extChartAt_source] at hq)).mdifferentiableAt (by simp)).hasMFDerivAt h).mfderiv

/-- Suspended volume forms are continuous in the charts. -/
theorem continuousOn_volumeInChart_suspendedVolume {ν : M → (Fin d → ℂ) [⋀^Fin d]→ₗ[ℂ] ℂ}
    (hν : ∀ z : M,
      ContinuousOn (volumeInChart ν z) ((extChartAt 𝓘(ℝ, Fin d → ℂ) z).target ×ˢ univ))
    (z : M × PlanePair) : ContinuousOn (volumeInChart (fun p => suspendedVolume (ν p.1)) z)
      ((extChartAt 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) z).target ×ˢ univ) := by
  have hq : ∀ a ∈ (extChartAt 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) z).target,
      ((extChartAt 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) z).symm a).1 ∈
        (extChartAt 𝓘(ℝ, Fin d → ℂ) z.1).source := fun a ha =>
    (mem_extChartAt_source_join.1 ((extChartAt _ z).map_target ha)).1
  have e : EqOn (volumeInChart (fun p => suspendedVolume (ν p.1)) z)
      (fun a => ∑ i : Fin (d + 1 + 1), ∑ j : Fin (d + 1),
        (-1) ^ (i + (d + 1) : ℕ) * (joinSplitting d (1 + 1)).snd (a.2 i) 1 *
          ((-1) ^ (j + d : ℕ) * (joinSplitting d (1 + 1)).snd (a.2 (i.succAbove j)) 0 *
            volumeInChart ν z.1 ((joinSplitting d (1 + 1)).fst a.1,
              fun k => (joinSplitting d (1 + 1)).fst (a.2 (i.succAbove (j.succAbove k))))))
      ((extChartAt 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) z).target ×ˢ univ) := by
    rintro ⟨a, v⟩ ⟨ha, -⟩
    have h := (inverse_blockMap (isUnit_chartDeriv (hq a ha))
      (isUnit_one (M := (Fin (1 + 1) → ℂ) →L[ℝ] _))).2
    rw [Ring.inverse_one, ← chartDeriv_suspension (hq a ha)] at h
    simp only [volumeInChart]
    rw [h]
    simp only [blockMap_eq_join]
    exact suspendedVolume_apply _ _ _
  refine ContinuousOn.congr (continuousOn_finsetSum _ fun i _ =>
    continuousOn_finsetSum _ fun j _ => ?_) e
  refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) (ContinuousOn.mul
    (Continuous.continuousOn (by fun_prop))
    ((hν z.1).comp (Continuous.continuousOn (by fun_prop)) ?_))
  rintro a ⟨ha, -⟩
  have h := congrArg (joinSplitting d (1 + 1)).fst ((extChartAt _ z).right_inv ha)
  exact ⟨mem_of_eq_of_mem (h.symm.trans (congrArg Prod.fst ((joinEquiv _ _).symm_apply_apply _)))
    ((extChartAt 𝓘(ℝ, Fin d → ℂ) z.1).map_source (hq a.1 ha)), mem_univ _⟩

end SeidelSmith
