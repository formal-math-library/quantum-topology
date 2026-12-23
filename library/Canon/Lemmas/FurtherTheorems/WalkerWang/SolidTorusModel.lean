/-
The solid torus in three-space.
-/
import Canon.Lemmas.Jordan.CurveIsotopy
import Canon.Lemmas.Topology.LowSpheres
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The solid torus in three-space

The plane times a circle is an open subset of three-space, so a solid torus is a compact domain in
it, whose frontier is a torus.

## Main results

* `FurtherTheorems.WalkerWang.exists_solidTorus`: the domain.
-/

open Metric Set Topology

namespace FurtherTheorems.WalkerWang

/-- The plane times a circle, wound round an axis in three-space. -/
noncomputable def windPlane (x : EuclideanSpace ℝ (Fin 2) × Circle) : ℂ × ℝ :=
  ((Real.exp (x.1 0) : ℂ) * x.2, x.1 1)

/-- It is an open subset. -/
theorem isOpenEmbedding_windPlane : IsOpenEmbedding windPlane := by
  have hc : Continuous windPlane := by
    unfold windPlane
    fun_prop
  have hne : ∀ x, (windPlane x).1 ≠ 0 := fun x =>
    mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') (Circle.coe_ne_zero _)
  let back : ℂ × ℝ → EuclideanSpace ℝ (Fin 2) × Circle := fun y =>
    (!₂[Real.log ‖y.1‖, y.2], Jordan.dir y.1)
  have hback : ∀ x, back (windPlane x) = x := fun x => by
    refine Prod.ext (PiLp.ext fun i => ?_) (Jordan.dir_ofReal_mul (Real.exp_pos _) _)
    fin_cases i <;> simp [back, windPlane, Circle.norm_coe]
  have hwind : ∀ y : ℂ × ℝ, y.1 ≠ 0 → windPlane (back y) = y := fun y hy => by
    refine Prod.ext ?_ (by simp [back, windPlane])
    change ((Real.exp ((!₂[Real.log ‖y.1‖, y.2] : EuclideanSpace ℝ (Fin 2)) 0) : ℝ) : ℂ) *
      Jordan.dir y.1 = y.1
    simp only [Matrix.cons_val_zero]
    rw [Real.exp_log (norm_pos_iff.2 hy), Jordan.norm_mul_dir hy]
  have hU : IsOpen {y : ℂ × ℝ | y.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
  have hbackc : ContinuousOn back {y : ℂ × ℝ | y.1 ≠ 0} := by
    refine ContinuousOn.prodMk ?_ (Jordan.continuousOn_dir.comp continuousOn_fst fun y hy => hy)
    have hlog : ContinuousOn (fun y : ℂ × ℝ => Real.log ‖y.1‖) {y | y.1 ≠ 0} :=
      ContinuousOn.log (by fun_prop) fun y hy => norm_ne_zero_iff.2 hy
    refine (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 fun i => ?_)
    fin_cases i
    · exact hlog
    · exact continuousOn_snd
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hc
    (Function.LeftInverse.injective hback) fun O hO => ?_
  have h : windPlane '' O = {y : ℂ × ℝ | y.1 ≠ 0} ∩ back ⁻¹' O := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hne x, by rwa [mem_preimage, hback]⟩
    · rintro ⟨hy, hx⟩
      exact ⟨_, hx, hwind y hy⟩
  rw [h]
  exact hbackc.isOpen_inter_preimage hU hO

/-- **The solid torus in three-space.**  It is a compact domain, the closure of its interior, and
its frontier is a torus. -/
theorem exists_solidTorus : ∃ A : Set (ℂ × ℝ),
    Nonempty (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Circle ≃ₜ A) ∧ IsCompact A ∧
      A ⊆ closure (interior A) ∧ Nonempty (Circle × Circle ≃ₜ frontier A) := by
  let B : Set (EuclideanSpace ℝ (Fin 2) × Circle) := closedBall 0 1 ×ˢ univ
  have hw := isOpenEmbedding_windPlane
  have hB : IsCompact B := (isCompact_closedBall _ _).prod isCompact_univ
  have hA : IsCompact (windPlane '' B) := hB.image hw.continuous
  have hint : interior B = ball 0 1 ×ˢ univ := by
    rw [interior_prod_eq, interior_closedBall _ one_ne_zero, interior_univ]
  have hintA : interior (windPlane '' B) = windPlane '' interior B := by
    refine subset_antisymm (fun y hy => ?_)
      (interior_maximal (image_mono interior_subset) (hw.isOpenMap _ isOpen_interior))
    obtain ⟨x, hx, rfl⟩ := interior_subset hy
    exact ⟨x, interior_maximal (s := B) (t := windPlane ⁻¹' interior (windPlane '' B))
      (fun z hz => by
        obtain ⟨z', hz', h⟩ := interior_subset hz
        exact hw.injective h ▸ hz') (isOpen_interior.preimage hw.continuous) hy, rfl⟩
  have hfr : frontier (windPlane '' B) = windPlane '' (sphere 0 1 ×ˢ univ) := by
    rw [hA.isClosed.frontier_eq, hintA, ← image_sdiff hw.injective, hint]
    congr 1
    ext x
    simp only [B, mem_sdiff, mem_prod, mem_univ, and_true, mem_closedBall, mem_ball, mem_sphere,
      not_lt]
    exact ⟨fun h => le_antisymm h.1 h.2, fun h => ⟨h.le, h.ge⟩⟩
  refine ⟨windPlane '' B, ⟨?_⟩, hA, ?_, ⟨?_⟩⟩
  · exact (((Homeomorph.Set.prod _ _).trans
      ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ _))).symm).trans
      (hw.isEmbedding.homeomorphImage B)
  · rw [hintA, hint]
    refine (image_mono ?_).trans (image_closure_subset_closure_image hw.continuous)
    rw [closure_prod_eq, closure_ball _ one_ne_zero, closure_univ]
  · refine Homeomorph.trans ?_ (Homeomorph.setCongr hfr.symm)
    refine Homeomorph.trans ?_ (hw.isEmbedding.homeomorphImage _)
    exact (Circle.homeomorphSphere.prodCongr (Homeomorph.refl _)).trans
      (((Homeomorph.Set.prod _ _).trans
      ((Homeomorph.refl _).prodCongr (Homeomorph.Set.univ _))).symm)

end FurtherTheorems.WalkerWang
