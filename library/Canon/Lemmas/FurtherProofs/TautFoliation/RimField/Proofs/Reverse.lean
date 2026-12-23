/-
The reversed flow with its boxes.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Convergence

/-!
# Running the flow backwards

Turned upside down the boxes of a flow are boxes of the reversed flow, the model turning the other
way, and the changed field of the one is the opposite of that of the other.

## Main definitions

* `RimField.FlowDiscs.reverse`, `RimField.FlowBoxes.reverse`: the reversed flow.

## Main results

* `RimField.FlowBoxes.newField_reverse`: its changed field.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- Three-space turned upside down. -/
def flip : Space ≃L[ℝ] Space :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => !₂[y 0, y 1, -y 2]
      invFun := fun y => !₂[y 0, y 1, -y 2]
      map_add' := fun y z => by ext l; fin_cases l <;> simp [add_comm]
      map_smul' := fun a y => by ext l; fin_cases l <;> simp
      left_inv := fun y => by ext l; fin_cases l <;> simp
      right_inv := fun y => by ext l; fin_cases l <;> simp }

theorem flip_ofModel (r δ : ℝ) (p : ℂ × ℝ) : flip (ofModel r δ p) = ofModel r δ (p.1, -p.2) := by
  ext l
  fin_cases l <;> simp [flip, ofModel]

theorem toModel_flip (r δ : ℝ) (y : Space) :
    toModel r δ (flip y) = ((toModel r δ y).1, -(toModel r δ y).2) := by
  refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [flip, toModel]

section Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M]

/-- A chart turned upside down. -/
def flipChart (e : OpenPartialHomeomorph M Space) : OpenPartialHomeomorph M Space :=
  e.transHomeomorph flip.toHomeomorph

theorem differential_flipChart {e : OpenPartialHomeomorph M Space}
    (he : e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {x : M} (hx : x ∈ e.source) (v : Space) :
    differential (𝓡 3) (𝓡 3) (flipChart e) x v = flip (differential (𝓡 3) (𝓡 3) e x v) := by
  have hx' : MDifferentiableAt (𝓡 3) (𝓡 3) e x :=
    (contMDiffAt_of_mem_maximalAtlas he hx).mdifferentiableAt (by simp)
  change mfderiv (𝓡 3) (𝓡 3) (flip ∘ e) x v = _
  rw [mfderiv_comp x flip.differentiableAt.mdifferentiableAt hx', mfderiv_eq_fderiv, flip.fderiv]
  rfl

end Chart

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}

/-- The reversed flow with the discs turned upside down. -/
def FlowDiscs.reverse (D : FlowDiscs M N) : FlowDiscs M N where
  field x := -D.field x
  flow t := D.flow (-t)
  chart i := flipChart (D.chart i)
  halfHeight := D.halfHeight
  isFlow := D.isFlow.reverse
  contMDiff_field := D.contMDiff_field.neg_section
  chart_mem i := (flipChart (D.chart i)).mem_maximalAtlas_of_contMDiffOn
    (flip.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas (D.chart_mem i)))
    ((contMDiffOn_symm_of_mem_maximalAtlas (D.chart_mem i)).comp
      flip.symm.contDiff.contMDiff.contMDiffOn fun _ hy => hy)
  disjoint := D.disjoint
  vertical i x hx := by
    rw [differential_flipChart (D.chart_mem i) hx, map_neg, D.vertical i x hx]
    ext l
    fin_cases l <;> simp [flip]
  halfHeight_pos := D.halfHeight_pos
  disc_subset i y hy := D.disc_subset i (a := flip y) ⟨hy.1, (abs_neg (y 2)).trans_le hy.2⟩

namespace FlowBoxes

variable (B : FlowBoxes M N)

/-- **The reversed flow** with the boxes turned upside down. -/
def reverse : FlowBoxes M N where
  toFlowDiscs := B.toFlowDiscs.reverse
  turning i z := -B.turning i z
  thickness := B.thickness
  radius := B.radius
  isTurning i := (B.isTurning i).neg
  thickness_pos := B.thickness_pos
  thickness_le_one := B.thickness_le_one
  isThreshold := B.isThreshold

theorem coord_reverse (i : Fin N) (x : M) :
    B.reverse.coord i x = ((B.coord i x).1, -(B.coord i x).2) := toModel_flip _ _ _

theorem point_reverse (i : Fin N) (p : ℂ × ℝ) :
    B.reverse.point i p = B.point i (p.1, -p.2) :=
  congrArg (B.chart i).symm (flip_ofModel _ _ p)

/-- The reversed flow is changed to the opposite field. -/
theorem newField_reverse (x : M) : B.reverse.newField x = -B.newField x := by
  by_cases h : ∃ i, x ∈ (B.chart i).source
  · obtain ⟨i, hi⟩ := h
    have h1 := B.reverse.differential_newField i hi
    have h2 : differential (𝓡 3) (𝓡 3) (flipChart (B.chart i)) x (-B.newField x) =
        -ofModel B.radius B.halfHeight ((spaceField B.thickness (2 / B.halfHeight) (B.turning i)
          (B.coord i x)).1, -(spaceField B.thickness (2 / B.halfHeight) (B.turning i)
            (B.coord i x)).2) := by
      rw [map_neg, differential_flipChart (B.chart_mem i) hi, B.differential_newField i hi,
        flip_ofModel]
    have h3 : spaceField B.thickness (2 / B.halfHeight) (fun z => -B.turning i z)
        (B.reverse.coord i x) =
          (-(spaceField B.thickness (2 / B.halfHeight) (B.turning i) (B.coord i x)).1,
            (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (B.coord i x)).2) := by
      have h4 : toPlane (B.reverse.coord i x) = ((toPlane (B.coord i x)).1,
          -(toPlane (B.coord i x)).2) := by rw [coord_reverse]; rfl
      have h5 : level (toPlane (B.reverse.coord i x)) = level (toPlane (B.coord i x)) := by
        rw [h4]
        simp [level]
      refine Prod.ext ?_ ?_ <;> simp only [spaceField, h5]
      rw [coord_reverse]
      push_cast
      ring
    have h6 : differential (𝓡 3) (𝓡 3) (flipChart (B.chart i)) x (B.reverse.newField x) =
        differential (𝓡 3) (𝓡 3) (flipChart (B.chart i)) x (-B.newField x) := by
      rw [h2]
      refine h1.trans ?_
      change ofModel B.radius B.halfHeight (spaceField B.thickness (2 / B.halfHeight)
        (fun z => -B.turning i z) (B.reverse.coord i x)) = _
      rw [h3, ← map_neg, Prod.neg_mk, neg_neg]
    have hm : flipChart (B.chart i) ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M := B.reverse.chart_mem i
    exact (mfderiv_symm_differential hm hi _).symm.trans ((congrArg (differential (𝓡 3) (𝓡 3)
      (flipChart (B.chart i)).symm (flipChart (B.chart i) x)) h6).trans
        (mfderiv_symm_differential hm hi _))
  · push Not at h
    have h1 : x ∉ B.boxes := fun h' => by
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 h'
      exact h i ((B.chart i).map_target (B.subset_target i hy))
    have h2 : x ∉ B.reverse.boxes := fun h' => by
      obtain ⟨i, y, hy, rfl⟩ := mem_iUnion.1 h'
      exact h i ((B.reverse.chart i).map_target (B.reverse.subset_target i hy))
    rw [B.newField_eq h1, B.reverse.newField_eq h2]
    rfl

end FlowBoxes

end FurtherProofs.TautFoliation.RimField

end
