/-
A triangulation of class `C¹` becomes smooth at the centres of its tetrahedra.
-/
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Cells
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Germ
import Canon.Lemmas.FurtherNotions.Proofs.DualGraph.Along.Moved

/-!
# Smooth centres

The coordinates of the tetrahedra of a `C¹` triangulation of a smooth three-manifold can be changed
inside the tetrahedra so that they are smooth near the centres.

## Main results

* `FurtherNotions.DualGraph.exists_homeomorph_smooth`: the new triangulation.
* `FurtherNotions.DualGraph.exists_isMove_smooth`: the same for a triangulated bordism.
* `FurtherNotions.DualGraph.IsMove.exists_cellPoint`: moves inside the tetrahedra can follow.
-/

open Set Filter Function AbstractSimplicialComplex FieldTheoryResults.Orbifold.Dual
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.DualGraph

/-- The centre is inside the tetrahedron. -/
theorem centre_mem_openCell : centre ∈ openCell :=
  fun j => by fin_cases j <;> norm_num [bary_apply, centre]

variable {M : Type} [TopologicalSpace M] {T : TriangulationB M}
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
  [T2Space M] [CompactSpace M]

/-- A tetrahedron becomes smooth at its centre. -/
theorem exists_isCellMove_contMDiffOn (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) (s : T.Simplex 3) :
    ∃ e, IsCellMove e ∧ ∃ ρ > 0, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (fun z => cellPoint T s (e z)) (Metric.ball centre ρ) := by
  set x := cellPoint T s centre
  have hx : x ∈ cellInterior s := cellPoint_mem_cellInterior s centre_mem_openCell
  have hxi : (𝓡∂ (2 + 1)).IsInteriorPoint x := cellInterior_subset_interior hT s hx
  have hcx : cellCoord T s x = centre := cellCoord_cellPoint s (openCell_subset centre_mem_openCell)
  set κ := extChartAt (𝓡∂ (2 + 1)) x
  have hκ : κ.target ∈ 𝓝 (κ x) := mem_interior_iff_mem_nhds.1
    (ModelWithCorners.isInteriorPoint_iff.1 hxi)
  -- the parametrisation and its inverse in the chart
  let F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun z => κ (cellPoint T s z)
  let G : EuclideanSpace ℝ (Fin (2 + 1)) → ℝ × ℝ × ℝ := fun y => cellCoord T s (κ.symm y)
  have hcell : closedCell ∈ 𝓝 centre :=
    mem_of_superset (isOpen_openCell.mem_nhds centre_mem_openCell) openCell_subset
  have hP : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) 1 (cellPoint T s) centre :=
    (contMDiffOn_cellPoint hT s).1.contMDiffAt hcell
  have hxκ : κ.symm (κ x) = x := κ.left_inv (mem_extChartAt_source x)
  have hF : ContDiffAt ℝ 1 F centre :=
    (contMDiffAt_extChartAt.comp centre hP).contDiffAt
  have hsymm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 1))) (𝓡∂ (2 + 1)) ∞ κ.symm κ.target :=
    contMDiffOn_extChartAt_symm x
  have hG : ContDiffAt ℝ 1 G (κ x) :=
    (ContMDiffAt.comp (κ x) (hxκ.symm ▸ contMDiffAt_cellCoord hT hx)
      ((hsymm.contMDiffAt hκ).of_le (by simp))).contDiffAt
  have hGF : G ∘ F =ᶠ[𝓝 centre] id := by
    filter_upwards [hcell, hP.continuousAt.preimage_mem_nhds
      (extChartAt_source_mem_nhds (I := 𝓡∂ (2 + 1)) x)]
      with z hz hzx
    show cellCoord T s (κ.symm (κ (cellPoint T s z))) = z
    rw [κ.left_inv hzx, cellCoord_cellPoint s hz]
  let A := fderiv ℝ F centre
  let a : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin (2 + 1)) := fun z => κ x + A (z - centre)
  have hac : a centre = κ x := by simp [a]
  have haC : ContDiff ℝ ∞ a := contDiff_const.add (A.contDiff.comp (contDiff_id.sub contDiff_const))
  have ha : HasFDerivAt a A centre :=
    (A.hasFDerivAt.comp centre ((hasFDerivAt_id centre).sub_const centre)).const_add (κ x)
  have hGa : ContDiffAt ℝ 1 (fun z => G (a z)) centre :=
    ContDiffAt.comp (g := G) (f := a) centre (hac.symm ▸ hG)
      (haC.contDiffAt.of_le (mod_cast le_top))
  have hd : fderiv ℝ (fun z => G (a z)) centre = ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
    have h1 := (hG.differentiableAt one_ne_zero).hasFDerivAt
    have h2 : HasFDerivAt (G ∘ F) ((fderiv ℝ G (κ x)).comp A) centre :=
      HasFDerivAt.comp centre h1 (hF.differentiableAt one_ne_zero).hasFDerivAt
    have h3 : HasFDerivAt (G ∘ a) ((fderiv ℝ G (κ x)).comp A) centre :=
      HasFDerivAt.comp centre (hac.symm ▸ h1) ha
    exact h3.fderiv.trans (h2.unique ((hasFDerivAt_id centre).congr_of_eventuallyEq hGF))
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_openCell _ centre_mem_openCell
  obtain ⟨e, he, heb, hed, he0, hea⟩ := exists_contDiff_eventuallyEq hGa
    (by show cellCoord T s (κ.symm (a centre)) = centre; rw [hac, hxκ, hcx]) hd hr
  refine ⟨e, isCellMove_of_bijective he.contDiffOn heb (fun z hz => he0 z fun h => hz (hrs h))
    fun z hz => ?_, ?_⟩
  · rw [(he.differentiable one_ne_zero z).fderivWithin (uniqueDiffOn_closedCell z hz)]
    exact hed z
  have h1 : ∀ᶠ z in 𝓝 centre, κ.target ∈ 𝓝 (a z) :=
    haC.continuous.continuousAt.eventually (eventually_eventually_nhds.2 (hac.symm ▸ hκ))
  have h2 : ∀ᶠ z in 𝓝 centre, κ.symm (a z) ∈ cellInterior s := by
    have h3 : ContinuousAt (κ.symm ∘ a) centre := ContinuousAt.comp
      (hac.symm ▸ (hsymm.contMDiffAt hκ).continuousAt) haC.continuous.continuousAt
    exact h3.preimage_mem_nhds ((isOpen_cellInterior s).mem_nhds
      (by show κ.symm (a centre) ∈ _; rwa [hac, hxκ]))
  obtain ⟨ρ, hρ, hρa⟩ := Metric.eventually_nhds_iff_ball.1 (hea.and (h1.and h2))
  refine ⟨ρ, hρ, ContMDiffOn.congr (f := κ.symm ∘ a) (fun z hz => ?_) fun z hz => ?_⟩
  · exact (ContMDiffAt.comp z (hsymm.contMDiffAt (hρa z hz).2.1)
      haC.contMDiff.contMDiffAt).contMDiffWithinAt
  · rw [(hρa z hz).1]
    exact cellPoint_cellCoord (cellInterior_subset s (hρa z hz).2.2)

/-- **Smooth centres.** -/
theorem exists_homeomorph_smooth (hT : T.IsOfClass (𝓡∂ (2 + 1)) 1) :
    ∃ φ : T.complex.stdRealization ≃ₜ M,
      ((TriangulationB.ofHomeomorph T.complex φ).IsOfClass (𝓡∂ (2 + 1)) 1 ∧
        ∀ (F : T.Simplex 2) (y : T.complex.stdRealization),
          (y : Fin T.numVertices → ℝ) ∈ closedFace F.1 → φ y = T.toHomeomorph y) ∧
      ∃ ρ > 0, ∀ s : T.Simplex 3, ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (cellPoint (TriangulationB.ofHomeomorph T.complex φ) s) (Metric.ball centre ρ) := by
  choose e he ρ hρ hs using exists_isCellMove_contMDiffOn hT
  obtain ⟨φ, hφ, hφT, hφe⟩ := exists_homeomorph_cellPoint hT he
  obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 isOpen_openCell _ centre_mem_openCell
  have h : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < r ∧ ∀ s, δ < ρ s :=
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)).and
      (eventually_all.2 fun s => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hρ s)))
  obtain ⟨δ, ⟨hδr, hδ⟩, hδ0⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨φ, ⟨hφ, hφT⟩, δ, hδ0, fun s => ((hs s).mono (Metric.ball_subset_ball (hδ s).le)).congr
    fun z hz => hφe s z (openCell_subset (hrs (Metric.ball_subset_ball hδr.le hz)))⟩

variable {X Y : BordismB.ClosedOrientedManifold 2} {W : BordismB X Y}
  {τ : DefectTQFT.OrderedTriangulation X} {τ' : DefectTQFT.OrderedTriangulation Y}
  {t : DefectTQFT.BordismTriangulation W τ τ'}

/-- A move of a triangulated bordism can be followed by moves inside the tetrahedra. -/
theorem IsMove.exists_cellPoint {φ : t.toTriangulation.complex.stdRealization ≃ₜ W.carrier}
    (h : IsMove t φ) {e : t.toTriangulation.Simplex 3 → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (he : ∀ s, IsCellMove (e s)) :
    ∃ φ', IsMove t φ' ∧ ∀ s : t.toTriangulation.Simplex 3, ∀ z ∈ closedCell,
      cellPoint (TriangulationB.ofHomeomorph t.toTriangulation.complex φ') s z =
        cellPoint (TriangulationB.ofHomeomorph t.toTriangulation.complex φ) s (e s z) := by
  obtain ⟨φ', h1, h2, h3⟩ := exists_homeomorph_cellPoint h.1 he
  exact ⟨φ', ⟨h1, fun F y hy => (h2 F y hy).trans (h.2 F y hy)⟩, h3⟩

/-- **Smooth centres** in a triangulated bordism. -/
theorem exists_isMove_smooth (t : DefectTQFT.BordismTriangulation W τ τ') :
    ∃ φ, IsMove t φ ∧ ∃ ρ > 0, ∀ s : t.toTriangulation.Simplex 3,
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
        (cellPoint (TriangulationB.ofHomeomorph t.toTriangulation.complex φ) s)
        (Metric.ball centre ρ) :=
  exists_homeomorph_smooth t.isOfClass

end FurtherNotions.DualGraph

end
