/-
The graph HQFT of a state sum.
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Kernel.FramedProduct
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Model.Theory

/-!
# The graph HQFT of a state sum

A state sum on coloured surfaces gives every surface a vector space by frames and every coloured
cobordism a matrix in any two frames.

* `FurtherTheorems.GraphHQFT.GraphKernel`: the spaces and the matrices with their laws.
* `GraphKernel.theory`: the graph HQFT that they form.
* `GraphKernel.value_theory`: its value on a coloured graph in a closed manifold is an entry.
-/

open CategoryTheory MonoidalCategory TensorCat HQFT Matrix
open scoped Kronecker TensorProduct

universe w w' v' v u s t

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C]

set_option linter.checkUnivs false in
/-- The spaces and matrices of a state sum on coloured surfaces and coloured cobordisms.  The laws of
matrices are asked for some frames, as they then hold for all. -/
structure GraphKernel (S : BraidedGCrossed k G C) (φ : FundamentalGroup.Concat X x ≃* G) where
  /-- The space of a coloured surface. -/
  framed : LabelledSurface S φ → FramedSpace.{w, s, t} k
  /-- The matrices of a coloured cobordism. -/
  hom {M N : LabelledSurface S φ} : GraphCobordism M N → (framed M).Hom (framed N)
  hom_cylinder {M : LabelledSurface S φ} (W : GraphCobordism M M) : W.IsCylinder →
    ∃ a b, (hom W).mat a b = (framed M).change a b
  hom_composite {M N L : LabelledSurface S φ} {W₀ : GraphCobordism M N} {W₁ : GraphCobordism N L}
    {W : GraphCobordism M L} : W₀.IsComposite W₁ W →
      ∃ a b c, (hom W).mat a c = (hom W₁).mat b c * (hom W₀).mat a b
  hom_refinement {M N : LabelledSurface S φ} {W W' : GraphCobordism M N} : W.IsRefinement W' →
    ∃ a b, (hom W').mat a b = (hom W).mat a b
  /-- The space of a disjoint union is a tensor product. -/
  product {M N L : LabelledSurface S φ} : M.DisjointUnion N L →
    (framed M).Product (framed N) (framed L)
  hom_union {M N L M' N' L' : LabelledSurface S φ} {W₀ : GraphCobordism M M'}
    {W₁ : GraphCobordism N N'} {W : GraphCobordism L L'} (D : M.DisjointUnion N L)
    (D' : M'.DisjointUnion N' L') : W₀.IsUnion W₁ W D D' → ∃ a b a' b',
      ((hom W).mat ((product D).frame a b) ((product D').frame a' b')).submatrix
        ((product D').state a' b').symm ((product D).state a b).symm =
          (hom W₀).mat a a' ⊗ₖ (hom W₁).mat b b'
  product_swap {M N L : LabelledSurface S φ} (D : M.DisjointUnion N L) (D' : N.DisjointUnion M L) :
    D'.i = D.j → D'.j = D.i → ∃ a b, (framed L).IsRenamed ((product D).frame a b)
      ((product D').frame b a) fun i => ((product D).state a b).symm ((product D').state b a i).swap
  product_assoc {M N L MN NL MNL : LabelledSurface S φ} (D₁ : M.DisjointUnion N MN)
    (D₂ : MN.DisjointUnion L MNL) (E₁ : N.DisjointUnion L NL) (E₂ : M.DisjointUnion NL MNL) :
    D₂.i ∘ D₁.i = E₂.i → D₂.i ∘ D₁.j = E₂.j ∘ E₁.i → D₂.j = E₂.j ∘ E₁.j → ∃ a b c,
      (framed MNL).IsRenamed ((product D₂).frame ((product D₁).frame a b) c)
        ((product E₂).frame a ((product E₁).frame b c)) fun i =>
          ((product D₂).state _ c).symm (((product D₁).state a b).symm (((product E₂).state a _ i).1,
            ((product E₁).state b c ((product E₂).state a _ i).2).1),
            ((product E₁).state b c ((product E₂).state a _ i).2).2)
  isUnit {M : LabelledSurface S φ} : IsEmpty M.M → (framed M).IsUnit
  product_unit {M N : LabelledSurface S φ} (D : M.DisjointUnion N M) : IsEmpty N.M → D.i = id →
    ∃ a b, (framed M).IsRenamed a ((product D).frame a b) fun i => ((product D).state a b i).1

namespace GraphKernel

variable {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  (Z : GraphKernel.{w, w', v', v, u, s, t} S φ)

/-- **The graph HQFT of a state sum.** -/
def theory : FurtherTheorems.GraphHQFT S φ where
  space M := ModuleCat.of k (Z.framed M).space
  τ W := (Z.hom W).toLinear
  τ_cylinder W hW := by
    obtain ⟨a, b, h⟩ := Z.hom_cylinder W hW
    exact FramedSpace.Hom.toLinear_eq_id a b h
  τ_composite hW := by
    obtain ⟨a, b, c, h⟩ := Z.hom_composite hW
    exact FramedSpace.Hom.toLinear_eq_comp a b c h
  τ_refinement hW := by
    obtain ⟨a, b, h⟩ := Z.hom_refinement hW
    exact FramedSpace.Hom.toLinear_eq a b h
  tensorIso D := (Z.product D).equiv
  τ_union D D' hW := by
    obtain ⟨a, b, a', b', h⟩ := Z.hom_union D D' hW
    exact (Z.product D).equiv_toLinear (Z.product D') a b a' b' h
  tensorIso_swap D D' hi hj := by
    obtain ⟨a, b, h⟩ := Z.product_swap D D' hi hj
    exact (Z.product D).equiv_swap (Z.product D') a b h
  tensorIso_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃ := by
    obtain ⟨a, b, c, h⟩ := Z.product_assoc D₁ D₂ E₁ E₂ h₁ h₂ h₃
    exact FramedSpace.Product.equiv_assoc _ _ _ _ a b c h
  unitIso _ hM := (Z.isUnit hM).equiv
  tensorIso_unit D hN hi := by
    obtain ⟨a, b, h⟩ := Z.product_unit D hN hi
    exact (Z.product D).equiv_unit (Z.isUnit hN) a b h

/-- The value on a coloured graph in a closed manifold is the entry of its matrix in any frames. -/
theorem value_theory {M N : LabelledSurface S φ} (hM : IsEmpty M.M) (hN : IsEmpty N.M)
    (W : GraphCobordism M N) (a b i j) : Z.theory.value hM hN W = (Z.hom W).mat a b i j :=
  ((Z.isUnit hM).equiv_toLinear (Z.isUnit hN) (Z.hom W) a b j i 1).trans (mul_one _)

end GraphKernel

end FurtherTheorems.GraphHQFT

end
