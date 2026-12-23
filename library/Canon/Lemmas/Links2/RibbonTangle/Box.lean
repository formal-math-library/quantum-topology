/-
The map from the cube of ribbon diagrams onto the boxes of framed tangles.
-/
import Canon.RibbonGraph.Diagram
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# The cube of ribbon diagrams and the boxes of tangles

The differential of the affine map that turns and stretches the cube of ribbon diagrams to a box of
framed tangles, and the figure of a diagram in this box.
-/

open CategoryTheory MonoidalCategory RibbonGraphB Set

universe v u

namespace Published2.RibbonTangle

/-- The differential of the map of the cube onto the box. -/
theorem fderiv_box (w h : ℝ) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (fun p : ℝ × ℝ × ℝ => (w * p.2.1, 1 - 2 * p.1, h * p.2.2)) p v =
      (w * v.2.1, -2 * v.1, h * v.2.2) := by
  have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).fst
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).snd
  have h3 := hasFDerivAt_fst (𝕜 := ℝ) (p := p)
  have := (h1.const_mul w).prodMk (((h3.const_mul 2).const_sub 1).prodMk (h2.const_mul h))
  rw [this.fderiv]
  simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- The points, tangent vectors and framing vectors of a diagram in the box. -/
theorem figure_map_box (D : Diagram A B) (w h : ℝ) :
    (D.figure.map fun p => (w * p.2.1, 1 - 2 * p.1, h * p.2.2)).1 =
      (fun q => ((w * q.1.2.1, 1 - 2 * q.1.1, h * q.1.2.2),
        (w * q.2.1.2.1, -2 * q.2.1.1, h * q.2.1.2.2),
        (w * q.2.2.1.2.1, -2 * q.2.2.1.1, h * q.2.2.1.2.2), q.2.2.2)) '' D.figure.1 :=
  image_congr fun q _ => by simp only [fderiv_box]

/-- Over a point of a ribbon diagram there is one normal direction: two framing vectors there
differ by a positive factor and a multiple of the tangent vector. -/
theorem exists_framing_eq (D : Diagram A B) {z z' : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ D.figure.1) (hz' : z' ∈ D.figure.1) (h : z.1 = z'.1) :
    ∃ l r : ℝ, 0 < l ∧ z'.2.2.1 = l • z.2.2.1 + r • z'.2.1 := by
  obtain ⟨i, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  obtain ⟨i', s', hs', a', ha', b', hb', c', rfl⟩ := hz'
  obtain ⟨rfl, h1⟩ := D.strand_injective i i' s s' hs hs' h
  have h2 : D.framing i s = D.framing i s' ∧ deriv (D.strand i) s = deriv (D.strand i) s' := by
    rcases h1 with rfl | ⟨h1, h2⟩
    · exact ⟨rfl, rfl⟩
    · obtain ⟨h3, h4⟩ := D.annular_periodic i h1
      have h5 (x : ℝ) : deriv (D.strand i) (x + 1) = deriv (D.strand i) x := by
        rw [← deriv_comp_add_const]
        exact congrArg (deriv · x) (funext h3)
      rcases abs_choice (s - s') with h6 | h6 <;> rw [h6] at h2
      · obtain rfl : s = s' + 1 := by linarith
        exact ⟨h4 s', h5 s'⟩
      · obtain rfl : s' = s + 1 := by linarith
        exact ⟨(h4 s).symm, (h5 s).symm⟩
  have ho : outward (D.graph.dir i) ≠ 0 := by
    cases D.graph.dir i <;> simp [outward]
  refine ⟨b' / b, (c' - b' / b * c) / (a' * outward (D.graph.dir i)), div_pos hb' hb, ?_⟩
  simp only [h2.1, h2.2, smul_add, smul_smul]
  rw [div_mul_cancel₀ b' hb.ne', div_mul_cancel₀ _ (mul_ne_zero ha'.ne' ho)]
  module

end Published2.RibbonTangle
