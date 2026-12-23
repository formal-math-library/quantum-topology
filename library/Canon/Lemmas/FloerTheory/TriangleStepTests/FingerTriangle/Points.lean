/-
Points of the torus as points of its first symmetric product.
-/
import Canon.Lemmas.FloerAnalysis.Diag.AnalyticDataExists
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.HeegaardFloer.ModuliTransport
import Canon.Lemmas.HeegaardFloer.TorusModel
import Mathlib.Tactic

/-!
# Points of the first symmetric product of the torus

## Main definitions

* `FloerTheory.FingerTriangle.single`, `FloerTheory.FingerTriangle.coord`: the identification.

## Main results

* `FloerTheory.FingerTriangle.mem_torus_iff`: the torus of one circle.
* `FloerTheory.FingerTriangle.contMDiff_proj`: the projection of the plane is holomorphic.
* `FloerTheory.FingerTriangle.differentiableOn_lift`: lifts of holomorphic triangles are holomorphic.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter HeegaardFloer

noncomputable section

namespace FloerTheory.FingerTriangle

/-- A point of the torus as a point of its first symmetric product. -/
def single (q : AngleTorus) : SymmetricProductSpace AngleTorus 1 :=
  SymmetricProductSpace.mk fun _ => q

/-- The point of a point of the first symmetric product. -/
def coord (p : SymmetricProductSpace AngleTorus 1) : AngleTorus :=
  TorusModel.symmDiffeomorph.symm p 0

theorem coord_single (q : AngleTorus) : coord (single q) = q := by
  rw [coord, single, ← TorusModel.symmDiffeomorph_apply, Diffeomorph.symm_apply_apply]

theorem single_coord (p : SymmetricProductSpace AngleTorus 1) : single (coord p) = p := by
  have e : (fun _ : Fin 1 => coord p) = TorusModel.symmDiffeomorph.symm p :=
    funext fun i => by rw [Subsingleton.elim i 0]; rfl
  rw [single, e, ← TorusModel.symmDiffeomorph_apply, Diffeomorph.apply_symm_apply]

theorem mem_torus_iff (γ : Fin 1 → Set AngleTorus) (p : SymmetricProductSpace AngleTorus 1) :
    p ∈ torus γ ↔ coord p ∈ γ 0 := by
  refine ⟨?_, fun h => ⟨fun _ => coord p, fun k => by rwa [Subsingleton.elim k 0], single_coord p⟩⟩
  rintro ⟨q, hq, rfl⟩
  rw [← TorusModel.symmDiffeomorph_apply, coord, Diffeomorph.symm_apply_apply]
  exact hq 0

/-! ### Smoothness -/

/-- The projection of the plane is holomorphic. -/
theorem contMDiff_proj : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω AngleTorus.proj := fun z => by
  rw [contMDiffAt_iff]
  refine ⟨AngleTorus.continuous_proj.continuousAt, ?_⟩
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (AngleTorus.proj z) z (mem_chart_source ℂ _)
  simp only [extChartAt, OpenPartialHomeomorph.extend, modelWithCornersSelf_partialEquiv,
    PartialEquiv.trans_refl, chartAt_self_eq, OpenPartialHomeomorph.refl_partialEquiv,
    PartialEquiv.refl_symm, PartialEquiv.refl_coe, modelWithCornersSelf_coe, Function.comp_id,
    range_id, id_eq, OpenPartialHomeomorph.toFun_eq_coe]
  exact ((contDiff_id.add contDiff_const).contDiffAt.congr_of_eventuallyEq hc).contDiffWithinAt

/-- The point of a point of the symmetric product depends smoothly on it. -/
theorem contMDiff_coord : ContMDiff 𝓘(ℝ, Fin 1 → ℂ) 𝓘(ℝ, ℂ) ∞ coord := fun p =>
  ⟨((TorusModel.contMDiff_eval.comp TorusModel.symmDiffeomorph.symm.contMDiff) p).1,
    (((TorusModel.contMDiff_eval.comp TorusModel.symmDiffeomorph.symm.contMDiff)
      p).2.restrict_scalars ℝ).of_le le_top⟩

/-- A lift of a triangle of the complex structure to the plane is holomorphic inside. -/
theorem differentiableOn_lift {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI u)
    {w : C(closedBall (0 : ℂ) 1, ℂ)} (hw : ∀ z, AngleTorus.proj (w z) = coord (u z)) :
    DifferentiableOn ℂ (diskExtension w) (ball 0 1) := fun z hz => by
  refine DifferentiableAt.differentiableWithinAt ?_
  have hnhds : closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hext : ∀ ζ, AngleTorus.proj (diskExtension w ζ) = coord (diskExtension u ζ) := fun ζ => by
    unfold diskExtension
    split_ifs <;> exact hw _
  have hcont : ∀ {T : Type} [TopologicalSpace T] (f : C(closedBall (0 : ℂ) 1, T)),
      ContinuousAt (diskExtension f) z := fun {T} _ f => by
    refine ContinuousOn.continuousAt (s := closedBall (0 : ℂ) 1) ?_ hnhds
    rw [continuousOn_iff_continuous_domRestrict]
    exact f.continuous.congr fun ζ => by simp [Set.domRestrict_apply, diskExtension, ζ.2]
  have hm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin 1 → ℂ) (diskExtension u) z :=
    mdifferentiableAt_iff_target.2 ⟨hcont u, mdifferentiableAt_iff_differentiableAt.2
      (StandardDisk.differentiableAt_chartAt_comp hu hz (mem_chart_source _ _))⟩
  have hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun ζ => coord (diskExtension u ζ)) z :=
    (((TorusModel.contMDiff_eval.comp TorusModel.symmDiffeomorph.symm.contMDiff)
      (diskExtension u z)).mdifferentiableAt (by simp)).comp z hm
  obtain ⟨c, hc⟩ := AngleTorus.eventually_chartAt_proj (coord (diskExtension u z))
    (diskExtension w z) (by rw [hext]; exact mem_chart_source ℂ _)
  have hd : DifferentiableAt ℂ
      (fun ζ => chartAt ℂ (coord (diskExtension u z)) (coord (diskExtension u ζ))) z := by
    have := hf.2
    simp only [DifferentiableWithinAtProp,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, chartAt_self_eq,
      OpenPartialHomeomorph.refl_apply, OpenPartialHomeomorph.refl_symm, Function.comp_id,
      Function.id_comp, range_id, preimage_univ, inter_univ, differentiableWithinAt_univ,
      id] at this
    exact this
  refine (hd.sub_const c).congr_of_eventuallyEq ?_
  filter_upwards [(hcont w).eventually hc] with ζ hζ
  rw [← hext ζ, hζ]
  ring

end FloerTheory.FingerTriangle

end
