import Canon.Geometry.Hyperbolic.FigureEightGluingEquations
import Canon.Lemmas.Hyperbolic.FigureEightEdgeClasses
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FigureEight.Shapes.Holonomy

/-!
# Positive shapes of the two tetrahedra of the figure-eight knot complement

In the proofs the shapes of the two ideal tetrahedra are computed from Riley's parameters, and the
parameters are positive when both shapes lie in the upper half plane.  This holds exactly when the
two shapes are the first shape parameters of the two tetrahedra of an official shaped triangulation,
and every official shaped triangulation arises in this way.

## Main results

* `Published2.Links.FigureEight.isPositive_iff`: positive parameters and shaped triangulations.
* `Published2.Links.FigureEight.exists_isPositive`: every shaped triangulation has such parameters.
-/

open FigureEightKnot TuraevViro
open Canon.UpperHalfSpace3.FigureEight (Parameters)

namespace Published2.Links.FigureEight

/-- The first gluing equation of a shaped triangulation, in the two first parameters. -/
theorem shape_equation (T : ShapedIdealTriangulation) :
    T.shape 0 0 * (T.shape 0 0 - 1) * (T.shape 1 0 * (T.shape 1 0 - 1)) = 1 := by
  classical
  have h0 : ∀ t i, T.shape t i ≠ 0 := fun t i h => (T.im_pos t i).ne' (by rw [h, Complex.zero_im])
  have hs : ∀ t, T.shape t 0 - 1 = T.shape t 0 * T.shape t 1 := fun t => by
    rw [show T.shape t 1 = 1 - 1 / T.shape t 0 from T.shape_succ t 0, mul_sub, mul_one,
      mul_one_div_cancel (h0 t 0)]
  have h := T.edge_prod (gluing.edge 0 0 1)
  rw [prod_edge_zero_one] at h
  rw [hs, hs, ← h]
  have hl : edgeLabel 0 (tetrahedronEdge 0 1) = 0 ∧ edgeLabel 0 (tetrahedronEdge 2 3) = 0 ∧
      edgeLabel 0 (tetrahedronEdge 1 2) = 1 ∧ edgeLabel 1 (tetrahedronEdge 0 3) = 0 ∧
      edgeLabel 1 (tetrahedronEdge 1 2) = 0 ∧ edgeLabel 1 (tetrahedronEdge 1 3) = 1 := by decide
  simp only [hl]
  ring

/-- The three shape parameters of an ideal tetrahedron of shape `z`. -/
private noncomputable def triple (z : ℂ) : Fin 3 → ℂ := ![z, 1 - 1 / z, 1 / (1 - z)]

/-- Shapes in the upper half plane that satisfy the gluing equation give a shaped triangulation. -/
theorem exists_shapedIdealTriangulation {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h : z * (z - 1) * (w * (w - 1)) = 1) :
    ∃ T : ShapedIdealTriangulation, T.shape 0 0 = z ∧ T.shape 1 0 = w := by
  classical
  have h0 : ∀ {z : ℂ}, 0 < z.im → z ≠ 0 ∧ 1 - z ≠ 0 ∧ z - 1 ≠ 0 := fun {z} hz =>
    have h1 : z - 1 ≠ 0 := fun e => hz.ne' (by rw [sub_eq_zero.1 e, Complex.one_im])
    ⟨fun e => hz.ne' (by rw [e, Complex.zero_im]), fun e => h1 (by rw [← neg_sub, e, neg_zero]), h1⟩
  have him : ∀ {z : ℂ}, 0 < z.im → ∀ i, 0 < (triple z i).im := by
    intro z hz i
    obtain ⟨a, b, -⟩ := h0 hz
    fin_cases i
    · exact hz
    · have := div_pos hz (Complex.normSq_pos.2 a)
      simpa [triple, neg_div] using this
    · have := div_pos hz (Complex.normSq_pos.2 b)
      simpa [triple] using this
  have hsucc : ∀ {z : ℂ}, 0 < z.im → ∀ i, triple z (i + 1) = 1 - 1 / triple z i := by
    intro z hz i
    obtain ⟨a, b, c⟩ := h0 hz
    fin_cases i
    · rfl
    · show 1 / (1 - z) = 1 - 1 / (1 - 1 / z)
      have : 1 - 1 / z = (z - 1) / z := by field_simp
      rw [this]
      field_simp
      ring
    · show z = 1 - 1 / (1 / (1 - z))
      rw [one_div_one_div, sub_sub_cancel]
  have hl : (edgeLabel 0 (tetrahedronEdge 0 1) = 0 ∧ edgeLabel 0 (tetrahedronEdge 2 3) = 0 ∧
      edgeLabel 0 (tetrahedronEdge 1 2) = 1 ∧ edgeLabel 1 (tetrahedronEdge 0 3) = 0 ∧
      edgeLabel 1 (tetrahedronEdge 1 2) = 0 ∧ edgeLabel 1 (tetrahedronEdge 1 3) = 1) ∧
      edgeLabel 0 (tetrahedronEdge 0 2) = 2 ∧ edgeLabel 0 (tetrahedronEdge 1 3) = 2 ∧
      edgeLabel 0 (tetrahedronEdge 0 3) = 1 ∧ edgeLabel 1 (tetrahedronEdge 0 1) = 2 ∧
      edgeLabel 1 (tetrahedronEdge 2 3) = 2 ∧ edgeLabel 1 (tetrahedronEdge 0 2) = 1 := by decide
  obtain ⟨z0, z1, z1'⟩ := h0 hz
  obtain ⟨w0, w1, w1'⟩ := h0 hw
  refine ⟨⟨![triple z, triple w], fun t i => ?_, fun t i => ?_, fun e => ?_⟩, rfl, rfl⟩
  · fin_cases t
    exacts [him hz i, him hw i]
  · fin_cases t
    exacts [hsucc hz i, hsucc hw i]
  · rcases edge_eq_or e with rfl | rfl
    · rw [prod_edge_zero_one]
      simp only [hl]
      simp [triple]
      field_simp
      linear_combination h
    · rw [prod_edge_zero_two]
      simp only [hl]
      simp [triple]
      field_simp
      linear_combination (-(z - 1) * (w - 1)) * h

/-- **Positive parameters are the shaped triangulations**: Riley's parameters are positive if and
only if the two shapes computed from them are the first shape parameters of the two tetrahedra of an
official shaped triangulation. -/
theorem isPositive_iff (P : Parameters) : P.IsPositive ↔ P.IsRiley ∧
    ∃ T : ShapedIdealTriangulation, T.shape 0 0 = P.firstShape ∧ T.shape 1 0 = P.secondShape :=
  ⟨fun h => ⟨h.toIsRiley, exists_shapedIdealTriangulation h.im_firstShape_pos h.im_secondShape_pos
      h.shape_equation⟩,
    fun ⟨h, T, h1, h2⟩ => ⟨h, h1 ▸ T.im_pos 0 0, h2 ▸ T.im_pos 1 0⟩⟩

/-- Every official shaped triangulation comes from positive parameters. -/
theorem exists_isPositive (T : ShapedIdealTriangulation) :
    ∃ P : Parameters, P.IsPositive ∧ P.firstShape = T.shape 0 0 ∧ P.secondShape = T.shape 1 0 :=
  let ⟨P, h, h1, h2, _⟩ := Parameters.exists_isPositive (T.im_pos 0 0) (T.im_pos 1 0)
    (shape_equation T)
  ⟨P, h, h1, h2⟩

end Published2.Links.FigureEight
