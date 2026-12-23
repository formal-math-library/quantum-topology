/-
The interpolation of a stretched stabilisation from the complex structure to a path.
-/
import Canon.HeegaardFloer.Holomorphic.AnalyticDiagram
import Canon.Lemmas.FloerAnalysis.Stab.SplitPath
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# The interpolation in the neck

A nearly symmetric path on the symmetric product of a diagram, scaled towards the complex
structure by a smooth step in the radius `r`, is a family of nearly symmetric paths, smooth
jointly in `r`, which is the complex structure for `r ≤ 1/2` and the path for `r ≥ 1`.

## Main definitions

* `FloerTheory.StageEdges.radiusStep`: the step in the radius.
* `FloerTheory.StageEdges.interpolation`: the family of paths.

## Main results

* `FloerTheory.StageEdges.contMDiffOn_interpolation`: it is smooth.
* `FloerTheory.StageEdges.isNearlySymmetricPathFor_interpolation`: its members are nearly
  symmetric.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.StageEdges

/-- A smooth step in the radius, zero up to `1/2` and one from `1` on. -/
def radiusStep (r : ℝ) : ℝ := Real.smoothTransition (2 * r - 1)

theorem radiusStep_mem_Icc (r : ℝ) : radiusStep r ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem radiusStep_of_le_half {r : ℝ} (h : r ≤ 1 / 2) : radiusStep r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem radiusStep_of_one_le {r : ℝ} (h : 1 ≤ r) : radiusStep r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem contDiff_radiusStep : ContDiff ℝ ∞ radiusStep :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o)

/-- The metric of a diagram is Hermitian and its open set contains the tuples with a repeated
point. -/
theorem diag_subset_and_hermitian :
    SymmetricProductSpace.mk '' {p : Fin (D.genus + 1 - 1) → D.Surface |
        ¬ Function.Injective p} ⊆ D.nearDiagonal ∧
      ∀ (p : D.Surface) (v w : ℂ),
        D.metric.inner p (Complex.I * v) (Complex.I * w) = D.metric.inner p v w := by
  obtain ⟨_, ⟨_, _, _, hdiag, _, _, hg⟩, _⟩ := D.exists_isNearlySymmetric
  exact ⟨hdiag, hg⟩

variable (J : D.StructurePath)

/-- The path scaled towards the complex structure by the step in the radius. -/
def interpolation (r : ℝ) : D.StructurePath :=
  Scaling.scaledPath (fun _ _ => radiusStep r) J

variable {D J} (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
include hJ

/-- Every member of the family is nearly symmetric. -/
theorem isNearlySymmetricPathFor_interpolation (r : ℝ) :
    IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric
      (interpolation D J r) :=
  Scaling.isNearlySymmetricPathFor_scaledPath (diag_subset_and_hermitian D).1
    (diag_subset_and_hermitian D).2 hJ contMDiff_const.contMDiffOn fun _ _ _ => radiusStep_mem_Icc r

/-- The units which the scaling needs. -/
theorem isUnit_interpolation {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (x : D.SymProduct) :
    IsUnit (Scaling.modelMap (J s x) + Scaling.mulI (Fin (D.genus + 1 - 1) → ℂ)) ∧
      IsUnit (1 + t • Scaling.deviation (Scaling.modelMap (J s x))) :=
  Stab.isUnit_scaling (diag_subset_and_hermitian D).1 (diag_subset_and_hermitian D).2 hJ hs ht x

/-- The family is smooth jointly in the radius, the parameter and the point. -/
theorem contMDiffOn_interpolation :
    ContMDiffOn ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ).tangent)
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ).tangent ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
          (SymmetricProductSpace D.Surface (D.genus + 1 - 1)) =>
        (⟨a.2.1, interpolation D J a.1.1 a.1.2 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
            (SymmetricProductSpace D.Surface (D.genus + 1 - 1))))
      ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ univ) := by
  have hswap : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞
      (fun p : ℝ × ℝ => (p.2, radiusStep p.1)) :=
    contMDiff_snd.prodMk_space (contDiff_radiusStep.contMDiff.comp contMDiff_fst)
  have hmap : ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ).tangent)
      (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ).tangent) ∞
      (fun a : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
          (SymmetricProductSpace D.Surface (D.genus + 1 - 1)) =>
        ((a.1.2, radiusStep a.1.1), a.2)) :=
    (hswap.comp contMDiff_fst).prodMk contMDiff_snd
  exact (Stab.contMDiffOn_scaleToI hJ.1 fun s hs t ht x => isUnit_interpolation hJ hs ht x).comp
    hmap.contMDiffOn fun a ha => ⟨⟨ha.1.2, radiusStep_mem_Icc _⟩, mem_univ _⟩

/-- From the radius one on the family is the path. -/
theorem interpolation_of_one_le {r : ℝ} (hr : 1 ≤ r) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    interpolation D J r s = J s := by
  funext x
  refine Eq.trans ?_ (Scaling.scaleToI_one (E := Fin (D.genus + 1 - 1) → ℂ)
    (J := Scaling.modelMap (J s x))
    (ContinuousLinearMap.ext fun v => hJ.1.1 s hs x v)
    (isUnit_interpolation hJ hs (left_mem_Icc.2 zero_le_one) x).1)
  exact congrArg (fun t => Scaling.scaleToI t (Scaling.modelMap (J s x))) (radiusStep_of_one_le hr)

omit hJ in
/-- Up to the radius one half the family is the complex structure. -/
theorem interpolation_of_le_half {r : ℝ} (hr : r ≤ 1 / 2) (s : ℝ) :
    interpolation D J r s = complexStructure D.SymProduct := by
  funext x
  refine Eq.trans ?_ (Scaling.scaleToI_zero (Scaling.modelMap (J s x)))
  exact congrArg (fun t => Scaling.scaleToI t (Scaling.modelMap (J s x)))
    (radiusStep_of_le_half hr)

end FloerTheory.StageEdges

end
