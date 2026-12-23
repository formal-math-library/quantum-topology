/-
Replacing the two halves of an embedded cube in a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.SpaceCube
import Canon.Lemmas.RibbonGraph.TubeCalculus

/-!
# Substitution of stacks in a cube of space

Two diagrams that agree outside an embedded cube, and consist in its lower and in its upper half of
the images of diagrams whose values have the same composite, have equal values.

* `FurtherNotions.KirbyValue.presentedVal_eq_of_halves`: the statement.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped ContDiff

universe w₀ u₀

noncomputable section

namespace FurtherNotions.KirbyValue

variable {V : Type u₀} [Category.{w₀} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}

/-- **Replacing the two halves of a cube of space.** -/
theorem presentedVal_eq_of_halves (hθ : TensorCat.IsRibbon θ)
    {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hinj : InjOn Φ (Icc 0 1))
    (hmem : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      ((Φ x).1, (Φ x).2.1) ∈ openSquare ∧ (Φ x).2.2 ∈ Icc (0 : ℝ) 1)
    (hdet : ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1,
      0 < det3 (fderiv ℝ Φ x (1, 0, 0)) (fderiv ℝ Φ x (0, 1, 0)) (fderiv ℝ Φ x (0, 0, 1)))
    {A B X Y : Boundary V} {P : Fin 2 → Boundary V} (hA : A.IsCentred) (hB : B.IsCentred)
    (hX : X.IsCentred) (hY : Y.IsCentred) (hP : ∀ i, (P i).IsCentred) (D : Fin 2 → Diagram A B)
    (L : ∀ i, Diagram X (P i)) (U : ∀ i, Diagram (P i) Y)
    (hin : ∀ i, {z | z ∈ (D i).figure.1 ∧ z.1 ∈ Φ '' Icc 0 1} =
        ((L i).figure.map (Φ ∘ squeeze false) ⊔ (U i).figure.map (Φ ∘ squeeze true)).1 ∧
      {w | w ∈ (D i).figure.2 ∧ (range w.1 ∩ Φ '' Icc 0 1).Nonempty} =
        ((L i).figure.map (Φ ∘ squeeze false) ⊔ (U i).figure.map (Φ ∘ squeeze true)).2)
    (hout : ∀ i j, ∀ z ∈ (D i).figure.1, z.1 ∉ Φ '' Icc 0 1 → z ∈ (D j).figure.1)
    (hout' : ∀ i j, ∀ w ∈ (D i).figure.2, Disjoint (range w.1) (Φ '' Icc 0 1) →
      w ∈ (D j).figure.2)
    (hval : (L 0).presentedVal hθ hX (hP 0) ≫ (U 0).presentedVal hθ (hP 0) hY =
      (L 1).presentedVal hθ hX (hP 1) ≫ (U 1).presentedVal hθ (hP 1) hY) :
    (D 0).presentedVal hθ hA hB = (D 1).presentedVal hθ hA hB := by
  choose E hE using fun i => (L i).exists_isStack (U i)
  have hd := hΦ.differentiable (by simp)
  have e : ∀ i, (E i).figure.map Φ =
      (L i).figure.map (Φ ∘ squeeze false) ⊔ (U i).figure.map (Φ ∘ squeeze true) := fun i => by
    rw [show (E i).figure = (L i).figure.map (squeeze false) ⊔ (U i).figure.map (squeeze true) from
      Prod.ext (hE i).1 (hE i).2, Figure.map_sup,
      Figure.map_map ((contDiff_squeeze false).differentiable (by simp)) hd,
      Figure.map_map ((contDiff_squeeze true).differentiable (by simp)) hd]
  refine Diagram.presentedVal_eq_of_spaceCube hθ hΦ hinj hmem hdet hA hB hX hY D E
    (fun i => by rw [e]; exact hin i) hout hout' ?_
  rw [(hE 0).presentedVal_eq hθ hX (hP 0) hY, (hE 1).presentedVal_eq hθ hX (hP 1) hY, hval]

end FurtherNotions.KirbyValue

end
