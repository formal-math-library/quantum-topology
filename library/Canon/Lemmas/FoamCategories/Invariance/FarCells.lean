/-
Exchanging two blocks of distant colours by a 2-morphism.
-/
import Canon.Lemmas.FoamCategories.Invariance.CellOperator
import Canon.Lemmas.FoamCategories.Invariance.FarDiagram
import Canon.Lemmas.FoamCategories.Invariance.FarPasses

/-!
# Exchanging two blocks of distant colours by a 2-morphism

For two composable pairs of 1-morphisms `f, g` and `g', f'` in which the words of `f` and `f'`
and those of `g` and `g'` agree and the colours of the first are distant from those of the
second, the crossing of the blocks is an invertible 2-morphism `f ≫ g ⟶ g' ≫ f'` given by a
homogeneous span of degree `0` (`FoamCat.exists_farCell`, `FoamCat.opOf_farRect_comp`).  Families
of spans that pass the strands of the other block pass it
(`FoamCat.whiskerRight_comp_farCell`, `FoamCat.whiskerLeft_comp_farCell`).
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory KacMoody KacMoody.Spanning

noncomputable section

namespace FoamCat

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [CommRing k] {α : I → X}
  {R : X → List (Letter I) → List (Letter I) →
    Set (PreCell k (Letter I) (Gen I X (LeftGen I X)))}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  {a b b' e : PresentedBicategory k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) R}
  {f f₁ : a ⟶ b} {g g₁ : b ⟶ e} {g' g₁' : a ⟶ b'} {f' f₁' : b' ⟶ e}

/-- The crossing of the two blocks is the class of a homogeneous span of degree `0`. -/
theorem exists_farCell (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
    (hg : g'.1 = g.1) (hf : f'.1 = f.1)
    (hC : ∀ x ∈ g.1, ∀ y ∈ f.1, C.cartan x.2 y.2 = 0 ∧ C.cartan y.2 x.2 = 0) :
    ∃ (m : PreCell k (Letter I) (Gen I X (LeftGen I X)))
      (hm : m ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as
        (f ≫ g).1 (g' ≫ f').1),
      m ∈ PreCell.homogeneousPart k (Gen.deg C h (leftDeg C h)) 0 ∧
        opOf (cell (f ≫ g) (g' ≫ f') m hm) = farRect a.as [] g.1 f.1 [] := by
  obtain ⟨m, hm, hd, e⟩ :=
    (isGradedOp_farRect (α := α) (R := R) (h := h) a.as hα g.1 f.1 hC).exists_cell_nil
  refine ⟨m, by simpa only [comp_val, hg, hf] using hm, hd, ?_⟩
  rw [opOf_cell, e]
  simp only [P, List.reverse_nil, List.nil_append, comp_val]

/-- The crossings of two distant blocks back and forth compose to the identity. -/
theorem opOf_farRect_comp [HasCoreRel α Q R] [HasLeftRel α h Q c R] (hg : g'.1 = g.1)
    (hf : f'.1 = f.1) (hQ : IsFarWords Q g.1 f.1) {θ : f ≫ g ⟶ g' ≫ f'} {θ' : g' ≫ f' ⟶ f ≫ g}
    (hθ : opOf θ = farRect a.as [] g.1 f.1 []) (hθ' : opOf θ' = farRect a.as [] f'.1 g'.1 []) :
    θ ≫ θ' = 𝟙 _ := by
  refine opOf_injective ?_
  rw [opOf_comp, opOf_id, hθ, hθ', hf, hg,
    farRect_mul_farRect (h := h) (c := c) (Q := Q) f.1 g.1 [] [] hQ]
  simp only [P, List.reverse_nil, List.nil_append, List.append_nil, comp_val]

variable {M : X → PreCell k (Letter I) (Gen I X (LeftGen I X))}

/-- A span whiskered on the left of a block, as an operator. -/
theorem opOf_cell_whiskerRight
    (hm : M a.as ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as
      f.1 f₁.1) :
    opOf (cell f f₁ (M a.as) hm ▷ g) = spanOp α R a.as M f.1 g.1.reverse [] := by
  show opOf (cell (f ≫ g) (f₁ ≫ g) (whisk k g.1 [] (M a.as)) _) = _
  rw [opOf_cell, spanOp, List.reverse_reverse, P, List.reverse_reverse, List.append_nil,
    wordAct_nil]
  rfl

/-- A span whiskered on the right of a block, as an operator. -/
theorem opOf_whiskerLeft_cell
    (hm : M b.as ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b.as
      g.1 g₁.1) :
    opOf (f ◁ cell g g₁ (M b.as) hm) = spanOp α R a.as M g.1 [] f.1 := by
  show opOf (cell (f ≫ g) (f ≫ g₁) (whisk k [] f.1 (M b.as)) _) = _
  rw [opOf_cell, spanOp, f.2]
  rfl

variable [hcore : HasCoreRel α Q R] [hleft : HasLeftRel α h Q c R]

include hcore hleft

/-- **A span on the first block passes the second.** -/
theorem whiskerRight_comp_farCell (hg : g'.1 = g.1) (hf : f'.1 = f.1)
    (hQ : IsFarWords Q g.1 f.1) (hQ₁ : IsFarWords Q g.1 f₁.1)
    (hT : IsSpanOp (α := α) (R := R) a.as (spanOp α R a.as M f.1) f.1 f₁.1)
    (hM : ∀ l ∈ g.1, CellPasses α R a.as M f.1 f₁.1 l) {θ : f ≫ g ⟶ g' ≫ f'}
    {θ₁ : f₁ ≫ g ⟶ g' ≫ f₁'} (hθ : opOf θ = farRect a.as [] g.1 f.1 [])
    (hθ₁ : opOf θ₁ = farRect a.as [] g.1 f₁.1 [])
    (hm : M a.as ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as
      f.1 f₁.1)
    (hm' : M b'.as ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b'.as
      f'.1 f₁'.1) :
    cell f f₁ (M a.as) hm ▷ g ≫ θ₁ = θ ≫ g' ◁ cell f' f₁' (M b'.as) hm' := by
  refine opOf_injective ?_
  rw [opOf_comp, opOf_comp, opOf_cell_whiskerRight, opOf_whiskerLeft_cell, hθ, hθ₁, hg, hf]
  simpa using (PassesRightWord.of_passesRight hT g.1 fun l hl => (hM l hl).passes).left
    (h := h) (c := c) (Q := Q) hT hQ hQ₁.symm [] []

omit hcore hleft in
/-- **A span on the second block passes the first.** -/
theorem whiskerLeft_comp_farCell (hg : g'.1 = g.1) (hf : f'.1 = f.1)
    (hT : IsSpanOp (α := α) (R := R) a.as (spanOp α R a.as M g.1) g.1 g₁.1)
    (hM : ∀ l ∈ f.1, CellPasses α R a.as M g.1 g₁.1 l) {θ : f ≫ g ⟶ g' ≫ f'}
    {θ₁ : f ≫ g₁ ⟶ g₁' ≫ f'} (hθ : opOf θ = farRect a.as [] g.1 f.1 [])
    (hθ₁ : opOf θ₁ = farRect a.as [] g₁.1 f.1 [])
    (hm : M b.as ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) b.as
      g.1 g₁.1)
    (hm' : M a.as ∈ cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a.as
      g'.1 g₁'.1) :
    f ◁ cell g g₁ (M b.as) hm ≫ θ₁ = θ ≫ cell g' g₁' (M a.as) hm' ▷ f' := by
  refine opOf_injective ?_
  rw [opOf_comp, opOf_comp, opOf_cell_whiskerRight, opOf_whiskerLeft_cell, hθ, hθ₁, hg, hf]
  simpa using PassesRightWord.of_passesRight hT f.1 (fun l hl => (hM l hl).passes) [] []

end FoamCat

end
