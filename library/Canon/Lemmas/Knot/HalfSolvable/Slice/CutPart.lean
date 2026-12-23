/-
The seam of the half-solution on the side of the handlebody.
-/
import Canon.Lemmas.Surface.StandardCut
import Canon.Lemmas.Surface.StandardSurface
import Canon.Lemmas.TopManifold.FlatSide
import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.Knot.HalfSolvable.Slice.BoundaryModel
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The cut surface times an arc

In the product of the standard surface with the circle, the product of the cut surface with the
arc of arguments at most `π / 4` has a flat frontier, so it is a manifold with boundary.

## Main definitions and results

* `Knot.SliceBoundary.isOpenEmbedding_arcPoint`: the arc is openly embedded.
* `Knot.HalfSolvable.isFlatSideAt_cutPart`: the frontier is flat.
* `Knot.HalfSolvable.isTopologicalManifold_cutPiece`: the manifold.
-/

open Set Metric Topology Surface.StandardCut

noncomputable section

/-- The parametrisation of the arc is an open embedding of the line. -/
theorem Knot.SliceBoundary.isOpenEmbedding_arcPoint : IsOpenEmbedding arcPoint := by
  have h : IsOpenEmbedding Real.arctan :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding
  refine (isLocalHomeomorph_circleExp.comp h.isLocalHomeomorph).isOpenEmbedding_of_injective
    fun a b hab => Real.arctan_injective ?_
  exact Circle.exp_injOn_Ioc (a := -Real.pi) (b := Real.pi) (by linarith)
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan a, Real.pi_pos],
      by linarith [Real.arctan_lt_pi_div_two a, Real.pi_pos]⟩
    ⟨by linarith [Real.neg_pi_div_two_lt_arctan b, Real.pi_pos],
      by linarith [Real.arctan_lt_pi_div_two b, Real.pi_pos]⟩ hab

namespace Knot.HalfSolvable

open SliceBoundary (isOpenEmbedding_arcPoint)

/-- The cut surface inside the standard surface. -/
def cutSide (g : ℕ) : Set (Surface.standard g) :=
  {q | (q : EuclideanSpace ℝ (Fin 3)) 0 ≤ level g}

/-- The cut surface is closed in the standard surface. -/
theorem isClosed_cutSide (g : ℕ) : IsClosed (cutSide g) :=
  isClosed_le ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)
    continuous_const

/-- The cut surface is flat at the level circle. -/
theorem isFlatSideAt_cutSide (g : ℕ) :
    ∀ x ∈ frontier (cutSide g), TopManifold.IsFlatSideAt 1 (cutSide g) x := by
  obtain ⟨D, hD, hball, -, hsph⟩ := exists_isOpenEmbedding_cap g
  have hpre : D ⁻¹' cutSide g = (ball 0 1)ᶜ := by
    ext v
    have h := Set.ext_iff.1 hball (D v)
    rw [hD.injective.mem_set_image] at h
    rw [mem_compl_iff, h]
    exact (not_lt (a := level g) (b := (D v : EuclideanSpace ℝ (Fin 3)) 0)).symm
  intro x hx
  have hx0 : (x : EuclideanSpace ℝ (Fin 3)) 0 = level g :=
    frontier_le_subset_eq ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)
      continuous_const hx
  obtain ⟨v, -, rfl⟩ := hsph.symm.subset hx0
  refine TopManifold.IsFlatSideAt.of_isOpenEmbedding hD ?_
  rw [hpre]
  refine TopManifold.isFlatSideAt_compl_ball 1 v ?_
  rw [← hpre, ← hD.isOpenMap.preimage_frontier_eq_frontier_preimage hD.continuous]
  exact hx

/-- The charts of the standard surface. -/
theorem exists_chart_standard (g : ℕ) (x : Surface.standard g) :
    ∃ φ : OpenPartialHomeomorph (Surface.standard g) (EuclideanSpace ℝ (Fin 2)), x ∈ φ.source :=
  Surface.StandardModel.exists_chart g x

/-- The charts of the line. -/
theorem exists_chart_line (t : ℝ) :
    ∃ ψ : OpenPartialHomeomorph ℝ (EuclideanSpace ℝ (Fin 1)), t ∈ ψ.source :=
  ⟨TopManifold.euclideanLine.symm.toOpenPartialHomeomorph, mem_univ _⟩

/-- The cut surface times the arc, in the standard surface times the circle. -/
def cutPart (g : ℕ) : Set (Surface.standard g × Circle) :=
  cutSide g ×ˢ (SliceBoundary.arcPoint '' Icc (-1) 1)

/-- **The cut surface times the arc has a flat frontier.** -/
theorem isFlatSideAt_cutPart (g : ℕ) :
    ∀ z ∈ frontier (cutPart g), TopManifold.IsFlatSideAt 2 (cutPart g) z :=
  TopManifold.isFlatSideAt_prod (exists_chart_standard g) TopManifold.exists_chart_circle
    (isClosed_cutSide g) ((isCompact_Icc.image isOpenEmbedding_arcPoint.continuous).isClosed)
    (isFlatSideAt_cutSide g) (TopManifold.isFlatSideAt_image isOpenEmbedding_arcPoint
      (isCompact_Icc.image isOpenEmbedding_arcPoint.continuous).isClosed
      (TopManifold.isFlatSideAt_Icc (by norm_num)))

/-- **The cut surface times the interval is a compact 3-manifold.** -/
theorem isTopologicalManifold_cutPiece (g : ℕ) :
    TopManifold.IsTopologicalManifold 3 (carrier g × Icc (-1 : ℝ) 1) := by
  have hN : ∀ z : Surface.standard g × ℝ, ∃ φ : OpenPartialHomeomorph (Surface.standard g × ℝ)
      (EuclideanSpace ℝ (Fin 3)), z ∈ φ.source := fun z =>
    TopManifold.exists_chart_prod (exists_chart_standard g z.1) (exists_chart_line z.2)
  refine (TopManifold.isTopologicalManifold_of_flatSide hN
    (TopManifold.isFlatSideAt_prod (exists_chart_standard g) exists_chart_line
      (isClosed_cutSide g) (isClosed_Icc (a := (-1 : ℝ)) (b := 1)) (isFlatSideAt_cutSide g)
      (TopManifold.isFlatSideAt_Icc (by norm_num)))).of_homeomorph ?_
  exact {
    toFun := fun z => (⟨z.1.1.1, z.1.1.2, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
    invFun := fun w => ⟨(⟨w.1.1, w.1.2.1⟩, w.2.1), w.1.2.2, w.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

end Knot.HalfSolvable

end
