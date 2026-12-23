/-
The straight lines of the boxes at the middles of the edges, and the probe of a state.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Relation
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutBoxes
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.CutFigures
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Evaluation.Straightened

/-!
# Lines in the boxes at the middles of the edges

A curve of the cube that a box map straightens onto the line of a layer goes to the middle of
the edge in that layer. So half edges of one layer and the straight lines in their boxes give the
whole layer; for the upper layer this is the probe of a state, with coupons to the unit.

## Main definitions

* `LatticeConjectures.Skein.boxLength`: the length in a band of a height in a box.
* `LatticeConjectures.Skein.ThickGraph.probeGraph`: the probe.

## Main results

* `LatticeConjectures.Skein.ThickGraph.map_edgeBox_eq_midFigure`: lines in the boxes.
* `LatticeConjectures.Skein.ThickGraph.figure_probeGraph`: the figure of the probe.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set Function RibbonGraphB Filter
open scoped ContDiff Topology Manifold

noncomputable section

universe u v w

namespace LatticeConjectures.Skein

/-- The length in a band of the height `T` in a box of direction `up`. -/
def boxLength (up : Bool) (T : ℝ) : ℝ :=
  bif up then 3 / 8 + T / 4 else 1 - (3 / 8 + T / 4)

/-- A box covers the middle of its band. -/
theorem image_boxLength (up : Bool) : boxLength up '' Icc 0 1 = Icc (3 / 8) (5 / 8) := by
  ext x
  cases up <;> simp only [boxLength, cond_true, cond_false, mem_image, mem_Icc]
  · refine ⟨?_, fun hx => ⟨4 * (5 / 8 - x), ⟨by linarith, by linarith⟩, by ring⟩⟩
    rintro ⟨T, hT, rfl⟩
    constructor <;> linarith
  · refine ⟨?_, fun hx => ⟨4 * (x - 3 / 8), ⟨by linarith, by linarith⟩, by ring⟩⟩
    rintro ⟨T, hT, rfl⟩
    constructor <;> linarith

namespace ThickGraph

variable {D : Type u} [Finite D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} {G : ThickGraph Γ} [Fintype E] {up : E → Bool}
  {ρ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
  (hρ : ∀ q, (ρ q).1 = 3 / 8 + q.2.2 / 4 ∧ (ρ q).2.1 ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
    (ρ q).2.2 ∈ Ioo (-(1 / 4) : ℝ) (7 / 8))

section Lines

variable {C : Type w} [Category.{v} C]

include hρ in
/-- **A curve that the box map straightens onto the line of a layer gives the middle of the
edge in that layer.** -/
theorem map_edgeBox_eq_midFigure (hs : ContDiff ℝ ∞ ρ) (hσ : IsBoxes (G.edgeBox up ρ))
    {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : Differentiable ℝ γ) {probe : Bool} (e : E) (X : C)
    (hline : ∀ T, (γ T).2.2 = T ∧ (ν T).2.2 = 0 ∧
      ρ (γ T) = (3 / 8 + T / 4, 0, layerHeight probe) ∧
      ∃ b > (0 : ℝ), fderiv ℝ ρ (γ T) (ν T) = b • (0, 0, layerFraming probe)) :
    (curveFigure γ ν (outward (!probe)) X).map (G.edgeBox up ρ (Fintype.equivFin E e)) =
      G.midFigure up e probe X := by
  rw [curveFigure, curveFigureOn_map (hσ.differentiable _) hγ]
  have hpt : ∀ T ∈ Ioo (-(1 / 8) : ℝ) (9 / 8), satPoint (γ T) = γ T ∧
      bandOrient (up e) (ρ (γ T)) = (boxLength (up e) T, 0, layerHeight probe) := fun T hT => by
    obtain ⟨h1, -, h3, -⟩ := hline T
    refine ⟨?_, ?_⟩
    · simp only [satPoint, h1, (heightSat_values T).2 (Ioo_subset_Icc_self hT)]
      exact Prod.ext rfl (Prod.ext rfl h1.symm)
    · rw [h3]
      cases up e <;> simp [bandOrient, boxLength]
  refine curveFigureOn_eq_of_change (image_boxLength (up e)) X fun T hT => ?_
  have hT' : T ∈ Ioo (-(1 / 8) : ℝ) (9 / 8) := ⟨by linarith [hT.1], by linarith [hT.2]⟩
  have hev : G.edgeBox up ρ (Fintype.equivFin E e) ∘ γ =ᶠ[𝓝 T]
      (fun x => G.bandMap e (x, 0, layerHeight probe)) ∘ boxLength (up e) := by
    filter_upwards [Ioo_mem_nhds hT'.1 hT'.2] with x hx
    simp [edgeBox, (hpt x hx).1, (hpt x hx).2]
  refine ⟨hev.self_of_nhds, ⟨bif up e then 1 / 4 else -(1 / 4), ?_, ?_⟩, ?_⟩
  · cases probe <;> cases up e <;> norm_num [outward]
  · have hl : HasDerivAt (boxLength (up e)) (bif up e then 1 / 4 else -(1 / 4)) T := by
      have h := ((hasDerivAt_id T).div_const 4).const_add (3 / 8 : ℝ)
      cases up e
      · exact (h.const_sub 1).congr_deriv (by norm_num)
      · exact h.congr_deriv (by norm_num)
    have hmem : ((boxLength (up e) T, 0, layerHeight probe) : ℝ × ℝ × ℝ) ∈ bandDom := by
      refine ⟨?_, by norm_num, ?_⟩
      · cases up e <;> simp only [boxLength, cond_true, cond_false, mem_Ioo] <;>
          constructor <;> linarith [hT.1, hT.2]
      · cases probe <;> norm_num [layerHeight]
    have hd : DifferentiableAt ℝ (fun x : ℝ => G.bandMap e (x, 0, layerHeight probe))
        (boxLength (up e) T) :=
      (((G.bandMap_positive e).contDiffOn.contDiffAt
        (isOpen_bandDom.mem_nhds hmem)).differentiableAt (by simp)).comp (boxLength (up e) T)
          (by fun_prop)
    rw [hev.deriv_eq, (hd.hasDerivAt.scomp T hl).deriv]
  · obtain ⟨-, hν, h3, b, hb, h4⟩ := hline T
    obtain ⟨δ, -, A, B, hd, -, hz, hB⟩ :=
      exists_hasFDerivAt_edgeBox (G := G) (up := up) hρ hs (Fintype.equivFin E e) (γ T)
    refine ⟨b, hb, ?_⟩
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, Equiv.symm_apply_apply, (hpt T hT').1,
      (hpt T hT').2]
    rw [show B (ν T) = ν T by rw [hB, hν, mul_zero]; exact Prod.ext rfl (Prod.ext rfl hν.symm), h4,
      map_smul, hz, map_smul]

end Lines

variable [Fintype D] [Fintype V] {C : Type w} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] (G) (hΓ : Γ.IsTrivalent) (up) (col : E → C)
  (ψ : ∀ v, G.coupColour up col v ⟶ 𝟙_ C)

omit [Fintype D] [Fintype V] in
/-- The line boxes are crossed straight by their layer. -/
theorem isCutBoxes_lineBox (probe : Bool) :
    IsCutBoxes G up (fun _ : Unit => probe) (fun _ => 1 / 2) (G.edgeBox up (lineBox probe)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lineBox_spec probe
  exact isCutBoxes_edgeBox h4 h1 h2 h3 fun _ _ => Eventually.of_forall h5

omit [Fintype D] [Fintype V] [MonoidalCategory C] [RightRigidCategory C] [Category.{v} C] in
/-- The boundaries of the boxes of the probe. -/
theorem pts_probe (e : E) :
    (RibbonDiagramB.boundary
      (FreeMonoidalCategory.of
        (col ((Fintype.equivFin E).symm (Fintype.equivFin E e)), false))).pts =
      range fun _ : Unit => ((1 / 2, (1 / 2 : ℝ)), ((1 : ℝ), (0 : ℝ)), col e, !true) := by
  rw [range_const, Equiv.symm_apply_apply]
  rfl

/-- **The probe**: the layer above the state, facing down, through all edges. -/
def probeGraph : InManifold C spaceManifoldOrientation :=
  boxGraph (N := univ) isSpaceChart_id (isCutBoxes_lineBox G up true).boxes
    (fun _ => subset_univ _)
    (isOuter_halfShape hΓ (ly := fun _ : Unit => true) (col := fun _ => col)
      (Function.injective_of_subsingleton _) (isCutBoxes_lineBox G up true)
      (pts_probe col) fun v _ => ψ v)
    (subset_univ _)
    fun j => RibbonDiagramB.id
      (FreeMonoidalCategory.of (col ((Fintype.equivFin E).symm j), false))

/-- **The figure of the probe.** -/
theorem figure_probeGraph :
    (G.probeGraph up hΓ col ψ).figure = Figure.image 𝓘(ℝ, ℝ × ℝ × ℝ) id
      (G.layerFigure up true col (fun v => Arrow.mk (ψ v)) ⊔
        ⨆ e, G.midFigure up e true (col e)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := lineBox_spec true
  rw [probeGraph, figure_boxGraph,
    shapeFigure_halfShape (G := G) (fun _ : Unit => true) (fun _ => col) up hΓ fun v _ => ψ v,
    iSup_unique]
  congr 2
  refine ((Fintype.equivFin E).symm.iSup_congr fun j => ?_)
  obtain ⟨e, rfl⟩ := (Fintype.equivFin E).surjective j
  simp only [Equiv.symm_apply_apply]
  rw [RibbonDiagramB.figure, Boundary.cylinder_eq_iSup_curveFigure]
  simp only [RibbonDiagramB.boundary, RibbonDiagramB.point, mem_singleton_iff, iSup_iSup_eq_left,
    Equiv.symm_apply_apply]
  exact (map_edgeBox_eq_midFigure (probe := true) h4 h1 (isCutBoxes_lineBox G up true).boxes
    (by fun_prop) e (col e) fun T => ⟨rfl, rfl, (h5 T).1, 1, one_pos,
      (h5 T).2.trans (one_smul ℝ _).symm⟩).symm

end ThickGraph

end LatticeConjectures.Skein
