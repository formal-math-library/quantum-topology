/-
Flat charts at the points of a surface.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.KnotBends
import Canon.Lemmas.Manifold.AdaptedChart

/-!
# Flat charts

Near a point of a surface there is a chart onto the space in which the surface is the level of the
function into which a bend is put.

## Main results

* `exists_flatChart`: the chart.
-/

open Set Canon.BirthModel
open scoped Manifold ContDiff Topology

namespace FurtherProofs.KuperbergFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {h : M → ℝ}

/-- **A flat chart at a point of a surface.** -/
theorem exists_flatChart (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) {w : M} (hw : h w = 0)
    (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h w ≠ 0) {U : Set M} (hU : U ∈ 𝓝 w) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ψ.target = univ ∧ ψ.source ⊆ U ∧ ψ.symm 0 = w ∧
      ∀ y, SignType.sign (h (ψ.symm y)) = SignType.sign (flat 1 (-1) y) := by
  obtain ⟨φ, hφ, hwφ, hφU, hφh⟩ := Manifold.exists_mem_maximalAtlas_of_mfderiv_ne_zero
    isOpen_interior (mem_interior_iff_mem_nhds.2 hU) hh.contMDiffOn hreg
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 φ.open_target (φ w) (φ.map_source hwφ)
  let u := OpenPartialHomeomorph.univBall (φ w) r
  let F := (flatCoord 1 (-1)).toOpenPartialHomeomorph
  have hu : ∀ v, u v ∈ φ.target := fun v => hball (by
    have := u.map_source (x := v) (by simp [u])
    rwa [OpenPartialHomeomorph.univBall_target (φ w) hr] at this)
  have hut : ∀ v, u v = φ w + (r * (√(1 + ‖v‖ ^ 2))⁻¹) • v := fun v => by
    simp [u, OpenPartialHomeomorph.univBall, dif_pos hr, OpenPartialHomeomorph.univUnitBall_apply,
      OpenPartialHomeomorph.unitBallBall, smul_smul, add_comm]
  have hmem : u.symm ≫ₕ F.symm ∈ contDiffGroupoid ∞ (𝓡 3) := by
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid]
    refine ⟨?_, ?_⟩
    · have h1 : ContDiffOn ℝ ∞ u.symm (Metric.ball (φ w) r) :=
        OpenPartialHomeomorph.contDiffOn_univBall_symm
      exact ((contDiff_flatCoord_symm 1 (-1)).comp_contDiffOn h1).mono (by
        rintro x ⟨⟨hx, -⟩, -⟩
        exact (OpenPartialHomeomorph.univBall_target (φ w) hr) ▸ hx)
    · have h1 : ContDiff ℝ ∞ u := OpenPartialHomeomorph.contDiff_univBall
      exact (h1.comp (contDiff_flatCoord 1 (-1))).contDiffOn
  refine ⟨φ ≫ₕ (u.symm ≫ₕ F.symm), StructureGroupoid.trans_mem_maximalAtlas hφ hmem, ?_, ?_, ?_,
    fun y => ?_⟩
  · refine eq_univ_of_forall fun y => ⟨⟨trivial, ?_⟩, hu _⟩
    simp [u]
  · exact fun x hx => interior_subset (hφU hx.1)
  · have h1 : u 0 = φ w := by simp [hut]
    change φ.symm (u (flatCoord 1 (-1) 0)) = w
    rw [flatCoord_zero, h1, φ.left_inv hwφ]
  · change SignType.sign (h (φ.symm (u (flatCoord 1 (-1) y)))) = _
    rw [← hφh _ (φ.map_target (hu _)), φ.right_inv (hu _), hut, PiLp.add_apply, hφh w hwφ, hw,
      zero_add, PiLp.smul_apply, smul_eq_mul, sign_mul, sign_pos (by positivity), one_mul,
      flatCoord_apply_zero]

end FurtherProofs.KuperbergFramed
