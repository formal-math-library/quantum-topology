/-
Complex manifolds that extend a complex manifold.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeBasic
import Canon.Lemmas.FurtherProofs.SeidelSmith.Section.DiscsInSubmanifold
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.OpenExtension
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic

/-!
# Complex extensions

The coordinates of a smooth manifold with charts in `ℂ^d` give a complex structure on each tangent
space.  If the derivatives of all charts are complex linear for it, the manifold is complex.  So a
complex manifold that is glued to a complex manifold by a complex linear map extends it to a complex
manifold.

## Main results

* `Manifold.isManifold_complex_of_mfderiv`: smooth manifolds with complex linear charts.
* `Manifold.OpenGluing.isManifold_complex_extension`: extensions.
-/

open Set HeegaardFloer FloerAnalysis.Orientation
open scoped Manifold ContDiff

namespace Manifold

/-- **A smooth manifold with complex linear charts** is a complex manifold. -/
theorem isManifold_complex_of_mfderiv {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    (h : ∀ e ∈ atlas (Fin d → ℂ) X, ∀ q ∈ e.source,
      let D : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e q
      ∀ v, D (Complex.I • v) = Complex.I • D v) : IsManifold 𝓘(ℂ, Fin d → ℂ) ω X := by
  refine isManifold_of_contDiffOn 𝓘(ℂ, Fin d → ℂ) ω X fun e e' he he' => ?_
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id, range_id, inter_univ]
  set U := (e.symm.trans e').source
  have hU : IsOpen U := (e.symm.trans e').open_source
  suffices hd : DifferentiableOn ℂ (e' ∘ e.symm) U from
    (StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn hU hd).contDiffOn hU.uniqueDiffOn
  intro z hz
  have hz1 : z ∈ e.target := hz.1
  have hq : e.symm z ∈ e.source := e.map_target hz1
  have hq' : e.symm z ∈ e'.source := hz.2
  have hm := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) he
  have hm' := IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, Fin d → ℂ)) (n := ∞) he'
  have d1 := ((contMDiffOn_symm_of_mem_maximalAtlas hm).contMDiffAt
    (e.open_target.mem_nhds hz1)).mdifferentiableAt (by simp)
  have d2 := (contMDiffAt_of_mem_maximalAtlas hm hq).mdifferentiableAt (by simp)
  have d3 := (contMDiffAt_of_mem_maximalAtlas hm' hq').mdifferentiableAt (by simp)
  let A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e.symm z
  let B : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e (e.symm z)
  let C : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
    mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e' (e.symm z)
  have hBA : B.comp A = .id ℝ (Fin d → ℂ) :=
    hasMFDerivAt_unique (HasMFDerivAt.comp z d2.hasMFDerivAt d1.hasMFDerivAt)
      ((hasMFDerivAt_id z).congr_of_eventuallyEq (e.eventually_right_inverse hz1))
  have hAB : ∀ v, A (B v) = v := LinearMap.congr_fun
    (mul_eq_one_comm.1 (congrArg ContinuousLinearMap.toLinearMap hBA))
  have hA : ∀ v, A (Complex.I • v) = Complex.I • A v := fun v => by
    have h1 := h e he _ hq (A v)
    rw [← hAB (Complex.I • A v)]
    exact congrArg A ((congrArg (Complex.I • ·) (DFunLike.congr_fun hBA v)).symm.trans h1.symm)
  have hCA : HasFDerivAt (e' ∘ e.symm) (C.comp A) z :=
    (HasMFDerivAt.comp z d3.hasMFDerivAt d1.hasMFDerivAt).hasFDerivAt
  let L : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) := LinearMap.toContinuousLinearMap
    { toFun := C.comp A
      map_add' := map_add _
      map_smul' := fun c v => by
        have h1 : ∀ w : Fin d → ℂ, c • w = c.re • w + c.im • Complex.I • w := fun w => by
          ext i
          simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul, ← mul_assoc,
            ← add_mul, Complex.re_add_im]
        have h2 : C (Complex.I • A v) = Complex.I • C (A v) := h e' he' _ hq' (A v)
        rw [RingHom.id_apply, h1, h1, map_add, map_smul, map_smul]
        exact congrArg (fun w => _ + c.im • w) ((congrArg C (hA v)).trans h2) }
  exact (hasFDerivAt_of_restrictScalars ℝ (f' := L) hCA rfl).differentiableAt.differentiableWithinAt

namespace OpenGluing

variable {d : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (Fin d → ℂ) M] [ChartedSpace (Fin d → ℂ) N] {D : OpenGluing M N}
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ N]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω N]

/-- **An extension of a complex manifold** by a complex manifold is complex. -/
theorem isManifold_complex_extension (hD : D.IsSmooth 𝓘(ℝ, Fin d → ℂ) ∞)
    (h : SeidelSmith.IntertwinesPaths D.extendRight (complexStructurePath (d := d) N)
      (complexStructurePath (d := d) D.Extension)) :
    IsManifold 𝓘(ℂ, Fin d → ℂ) ω D.Extension := by
  have := D.isManifold_extension hD
  have hd : ∀ e ∈ atlas (Fin d → ℂ) D.Extension, ∀ q ∈ e.source,
      MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) e q := fun e he q hq =>
    (contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (n := ∞) he)
      hq).mdifferentiableAt (by simp)
  refine isManifold_complex_of_mfderiv ?_
  rintro e (⟨x, rfl⟩ | ⟨y, rfl⟩) q hq - v
  · have hdq := hd _ (.inl ⟨x, rfl⟩) q hq
    obtain ⟨m, hm, rfl⟩ := hq
    have h1 := D.isChartExtension.mfderiv_comp hdq
    rw [show D.leftChart (Fin d → ℂ) x ∘ D.extend = chartAt (Fin d → ℂ) x from funext fun z =>
      (chartAt (Fin d → ℂ) x).lift_openEmbedding_apply D.isOpenEmbedding_extend] at h1
    have h2 := fun w : Fin d → ℂ => (DFunLike.congr_fun h1 w).symm
    exact (h2 _).trans ((chartDeriv_smul_I (z := x) (q := m) (by rwa [extChartAt_source]) v).trans
      (congrArg (Complex.I • ·) (h2 v).symm))
  · have hdq := hd _ (.inr ⟨y, rfl⟩) q hq
    obtain ⟨m, hm, rfl⟩ := hq
    let T : (Fin d → ℂ) ≃L[ℝ] (Fin d → ℂ) :=
      (D.isLocalDiffeomorph_extendRight hD m).mfderivToContinuousLinearEquiv (by simp)
    have h1 := mfderiv_comp m hdq
      ((D.isLocalDiffeomorph_extendRight hD m).mdifferentiableAt (by simp))
    rw [show D.rightChart (Fin d → ℂ) y ∘ D.extendRight = chartAt (Fin d → ℂ) y from
      funext fun z => (chartAt (Fin d → ℂ) y).lift_openEmbedding_apply
        D.isOpenEmbedding_extendRight] at h1
    have h2 : ∀ w : Fin d → ℂ, T (Complex.I • w) = Complex.I • T w := h 0 (by simp) m
    obtain ⟨w, rfl⟩ := T.surjective v
    have h3 := fun w : Fin d → ℂ => (DFunLike.congr_fun h1 w).symm
    have h4 := chartDeriv_smul_I (z := y) (q := m) (by rwa [extChartAt_source]) w
    exact (congrArg _ (h2 w).symm).trans ((h3 (Complex.I • w)).trans (h4.trans
      (congrArg (Complex.I • ·) (h3 w).symm)))

end OpenGluing

end Manifold
