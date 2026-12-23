/-
A ring round all strands of a ribbon diagram at one height.
-/
import Canon.Lemmas.Kirby.DiskValue.Core
import Canon.Lemmas.FurtherNotions.KirbyValue.HeightChange

/-!
# A ring round all strands at one height

At some height a ribbon diagram of strands lies inside a window, where it is a row of vertical
strands.  A ring round these strands acts on the value of the diagram as a ring round all its bottom
points does.

## Main results

* `Kirby.DiskValue.presentedVal_eq_ring_comp`: the case of the middle plane.
* `Kirby.DiskValue.IsWindow.presentedVal_eq_ring_comp`: the values.
-/

open CategoryTheory Set Filter RibbonGraphB
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.CubeReplace
open FurtherNotions.KirbyValue
open scoped ContDiff Topology

universe w

noncomputable section

namespace Kirby.DiskValue

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B Y : Boundary E.Obj} {D R : Diagram A B}
  {F : Diagram Y Y}

/-- **A ring in the middle plane.**  The diagram `D` of strands meets the middle plane only in a
cube, where it is a row of vertical strands.  With a ring round these strands its value is composed
with the ring round the bottom points. -/
theorem presentedVal_eq_ring_comp (hA : A.IsCentred) (hB : B.IsCentred) (hY : Y.IsCentred)
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hinj : InjOn Φ (Icc 0 1))
    (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ x ∈ openCube)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1)))
    (hplane : ∀ᶠ x in 𝓝ˢ (Icc (0 : ℝ × ℝ × ℝ) 1), (Φ x).2.2 = 1 / 2 ↔ x.2.2 = 1 / 2)
    (hup : 0 < (fderiv ℝ Φ middle (0, 0, 1)).2.2) (hD : D.figure.2 = ∅)
    (hin : MeetsIn D.figure Φ Y.cylinder)
    (hoff : ∀ z ∈ D.figure.1, z.1.2.2 = 1 / 2 → z.1 ∈ Φ '' openCube)
    (hout : outside (Φ '' Icc 0 1) R.figure = outside (Φ '' Icc 0 1) D.figure)
    (hR : MeetsIn R.figure Φ F.figure)
    (hF : F.presentedVal (E.isRibbon_twistIso isRibbon_twist) hY hY = E.rings.ring Y.evalObj) :
    R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB =
      E.rings.ring A.evalObj ≫ D.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB := by
  rw [← Boundary.figure_cylinderDiagram] at hin
  obtain ⟨a, b, hab⟩ := exists_presentedVal_eq_comp (E.isRibbon_twistIso isRibbon_twist) hΦ hinj
    hmem hdet hplane hup hA hB hY hY (0 : Fin 2) ![D, R] ![Y.cylinderDiagram, F] (by
      rw [Fin.forall_fin_two]
      exact ⟨hin, hR⟩) (by
      simp only [Fin.forall_fin_two]
      exact ⟨⟨trivial, hout.symm⟩, hout, trivial⟩) (by
      rw [Fin.forall_fin_two]
      refine ⟨fun w hw => absurd (show w ∈ D.figure.2 from hw) (hD ▸ notMem_empty w),
        fun w hw => not_disjoint_iff_nonempty_inter.1 fun h => ?_⟩
      have h1 : w ∈ (outside (Φ '' Icc 0 1) R.figure).2 := ⟨hw, h⟩
      rw [hout] at h1
      exact absurd h1.1 (hD ▸ notMem_empty w)) (by
      rw [Fin.forall_fin_two]
      refine ⟨hoff, fun z hz h => ?_⟩
      by_cases hz' : z.1 ∈ Φ '' Icc 0 1
      · obtain ⟨y, hy, rfl⟩ := hR.1.le ⟨hz, hz'⟩
        refine mem_image_of_mem _ ?_
        have h2 := F.mem_Icc_of_mem_figure.1 y hy
        have h3 := (eventually_nhdsSet_iff_forall.1 hplane _ h2).self_of_nhds.1 h
        refine (F.mem_openCube_or_vertical_of_mem_figure hy).resolve_right fun h4 => ?_
        rcases h4.2.1 with h4 | h4 <;> rw [h4] at h3 <;> norm_num at h3
      · exact hoff z (hout.le.1 ⟨hz, hz'⟩).1 h)
  have e0 := hab 0
  have e1 := hab 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e0 e1
  rw [(isCentredEvaluation_presentedVal _).vertical hY (Boundary.isVertical_cylinderDiagram _),
    Category.id_comp] at e0
  rw [e1, hF, e0, ← Category.assoc, E.rings.naturality a, Category.assoc]

/-- **A ring round all strands at one height.**  The diagram `D` of strands has a window, and at the
height of the middle of the window it lies inside the window.  With a ring round the strands in the
window its value is composed with the ring round the bottom points. -/
theorem IsWindow.presentedVal_eq_ring_comp (hA : A.IsCentred) (hB : B.IsCentred)
    {Δ : Set (ℝ × ℝ × ℝ)} {Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΩ : IsWindow D.figure Δ Ω Y)
    (hD : D.figure.2 = ∅)
    (hoff : ∀ z ∈ D.figure.1, z.1.2.2 = (Ω middle).2.2 → z.1 ∈ Ω '' openCube)
    (hout : outside (Ω '' Icc 0 1) R.figure = outside (Ω '' Icc 0 1) D.figure)
    (hR : MeetsIn R.figure Ω F.figure)
    (hF : F.presentedVal (E.isRibbon_twistIso isRibbon_twist) hΩ.isCentred hΩ.isCentred =
      E.rings.ring Y.evalObj) :
    R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB =
      E.rings.ring A.evalObj ≫ D.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB := by
  obtain ⟨l, r, hr, hlr⟩ := hΩ.level
  have hm := (hΩ.mem_openCube middle middle_mem).2
  obtain ⟨w, hw, hw0, hw1⟩ := TangleB.exists_isIncrDiffeo_map_eq [(Ω middle).2.2, 1] [1 / 2, 1] 0
    rfl (by simpa using ⟨hm.1, hm.2⟩) (by norm_num)
  replace hw0 := hw0 0 le_rfl
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hw1
  obtain ⟨hwm, hw1⟩ := hw1
  have hwd := hw.contDiff.differentiable (by simp)
  have hwi := heightMap_injective hw.strictMono.injective
  have hws := contDiff_heightMap hw.contDiff
  have hΩd := hΩ.contDiff.differentiable (by simp)
  have himage : ∀ S, (heightMap w ∘ Ω) '' S = heightMap w '' (Ω '' S) := image_comp _ _
  have hheight : ∀ T : Figure E.Obj,
      (∀ z ∈ T.1, z.1 ∈ univ) ∧ ∀ w ∈ T.2, ∀ q, w.1 q ∈ (univ : Set (ℝ × ℝ × ℝ)) := fun T =>
    ⟨fun _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩
  rw [(isDeformableTo_mapHeight D hw.contDiff hw.deriv_pos hw0 hw1).presentedVal_eq _ hA hB,
    (isDeformableTo_mapHeight R hw.contDiff hw.deriv_pos hw0 hw1).presentedVal_eq _ hA hB]
  refine Kirby.DiskValue.presentedVal_eq_ring_comp hA hB hΩ.isCentred (Φ := heightMap w ∘ Ω)
    (hws.comp hΩ.contDiff) (hwi.comp_injOn hΩ.injOn)
    (fun x hx => heightMap_mem_openCube hw.strictMono hw0 hw1 (hΩ.mem_openCube x hx))
    (fun x hx => det3_comp_pos (hΩd x) (hws.differentiable (by simp) _) (hΩ.det_pos x hx) ?_)
    (Eventually.of_forall fun x => ?_) ?_ ?_ ?_ ?_ ?_ ?_ hF
  · simp [fderiv_heightMap (hwd _), heightLin_apply, det3, hw.deriv_pos]
  · have h : (Ω x).2.2 = (Ω middle).2.2 ↔ x.2.2 = 1 / 2 := by
      rw [hlr, hlr]
      exact ⟨fun h => mul_left_cancel₀ hr.ne' (add_left_cancel h), fun h => by rw [h]; rfl⟩
    exact ⟨fun e => h.1 (hw.strictMono.injective (e.trans hwm.symm)),
      fun e => (congrArg w (h.2 e)).trans hwm⟩
  · have h := fderiv_heightMap_comp (hwd _) (hΩd middle) (0, 0, 1)
    have h' := fderiv_height (hΩd middle) differentiableAt_id (Eventually.of_forall hlr) (0, 0, 1)
    show 0 < (fderiv ℝ (fun y => heightMap w (Ω y)) middle (0, 0, 1)).2.2
    rw [h, heightLin_apply, h']
    simp [hw.deriv_pos, hr]
  · rw [Diagram.figure_mapHeight]
    simp [Figure.map, hD]
  · rw [Diagram.figure_mapHeight]
    exact hΩ.meetsIn.map hΩd (hws.differentiable (by simp)) hwi
  · rw [Diagram.figure_mapHeight, himage]
    rintro _ ⟨z, hz, rfl⟩ h
    exact mem_image_of_mem _ (hoff z hz (hw.strictMono.injective (h.trans hwm.symm)))
  · rw [Diagram.figure_mapHeight, Diagram.figure_mapHeight, himage, outside_map hwi.injOn
      (subset_univ _) (hheight _), outside_map hwi.injOn (subset_univ _) (hheight _), hout]
  · rw [Diagram.figure_mapHeight]
    exact hR.map hΩd (hws.differentiable (by simp)) hwi

end Kirby.DiskValue

end
