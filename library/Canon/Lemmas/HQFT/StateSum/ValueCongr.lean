/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.HQFT.StateSum.Existence.GlueValue

/-!
# Fillings with the same simplices have the same value

The value of a filling depends only on its simplices, signs and degrees and on the inclusions of
its marks: fillings that agree in these between isomorphic marks have the same value up to the
bijections of the colourings.

## Main results

* `HQFT.StateSum.Filling.value_eq_submatrix`
-/

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open scoped Manifold

universe u w w' v₁ u₁ v'

noncomputable section

namespace HQFT.StateSum

namespace Filling

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u₁} [Category.{v₁} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {X : Type v'} [TopologicalSpace X] {x : X} {W W' : XCobordism.{u} X x 2}
  {m₀ : Mark x W.xBase₀} {m₁ : Mark x W.xBase₁} {m₀' : Mark x W'.xBase₀} {m₁' : Mark x W'.xBase₁}
  (φ : FundamentalGroup.Concat X x ≃* G) (R : Reps k γ)

/-- An extension along an injection does not change when its domain is renamed. -/
private theorem extend_comp_bijective {α α' β δ : Type*} {f : α → β} (hf : Function.Injective f)
    {σ : α' → α} (hσ : Function.Bijective σ) (g : α → δ) (h : β → δ) :
    Function.extend (f ∘ σ) (g ∘ σ) h = Function.extend f g h := by
  funext b
  by_cases hb : ∃ a, f a = b
  · obtain ⟨a, rfl⟩ := hb
    obtain ⟨a', rfl⟩ := hσ.surjective a
    rw [hf.extend_apply]
    exact (hf.comp hσ.injective).extend_apply _ _ a'
  · exact (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb ⟨σ a, ha⟩).trans
      (Function.extend_apply' _ _ _ hb).symm

private theorem bijective_pushEdge {M N : XManifold.{u} X x 2} {f : M.XHomeomorph N}
    {m : Mark x M} {m' : Mark x N} (i : Mark.Iso f m m') :
    Function.Bijective fun d => OrdEdge.push i.symm.isOrdEmbedding d :=
  ⟨OrdEdge.push_injective _, fun d => i.symm.exists_push_edge d⟩

private theorem bijective_pushTriangle {M N : XManifold.{u} X x 2} {f : M.XHomeomorph N}
    {m : Mark x M} {m' : Mark x N} (i : Mark.Iso f m m') :
    Function.Bijective fun d => OrdTriangle.push i.symm.isOrdEmbedding d :=
  ⟨OrdTriangle.push_injective _, fun d => i.symm.exists_push_triangle d⟩

/-- Fillings with the same simplices, signs and degrees, whose inclusions of isomorphic marks
correspond, have the same value up to the bijections of the colourings. -/
theorem value_eq_submatrix {F : Filling W m₀ m₁} {F' : Filling W' m₀' m₁'}
    {f₀ : W.xBase₀.XHomeomorph W'.xBase₀} {f₁ : W.xBase₁.XHomeomorph W'.xBase₁}
    (i₀ : Mark.Iso f₀ m₀ m₀') (i₁ : Mark.Iso f₁ m₁ m₁')
    (hn : F'.T.numVertices = F.T.numVertices) (hfaces : F'.T.faces ≍ F.T.faces)
    (hsign : F'.sign ≍ F.sign) (hι₀ : F'.ι₀ ≍ F.ι₀ ∘ i₀.e.symm)
    (hι₁ : F'.ι₁ ≍ F.ι₁ ∘ i₁.e.symm) (hdeg : F'.deg φ ≍ F.deg φ) :
    F'.value φ R = (F.value φ R).submatrix (i₁.colEquiv φ R).symm (i₀.colEquiv φ R).symm := by
  classical
  ext c₁ c₀
  obtain ⟨c₁, rfl⟩ := (i₁.colEquiv φ R).surjective c₁
  obtain ⟨c₀, rfl⟩ := (i₀.colEquiv φ R).surjective c₀
  rw [Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  obtain ⟨⟨n', faces', _, _, _, h'⟩, hC', sign', hs', ι₀', ι₁', _, _, _, _, _, _, _, _, γ', _, _⟩
    := F'
  have he₀ := Subtype.val_injective.comp (OrdEdge.push_injective F.isOrdEmbedding₀)
  have he₁ := Subtype.val_injective.comp (OrdEdge.push_injective F.isOrdEmbedding₁)
  have ht₀ := Subtype.val_injective.comp (OrdTriangle.push_injective F.isOrdEmbedding₀)
  have ht₁ := Subtype.val_injective.comp (OrdTriangle.push_injective F.isOrdEmbedding₁)
  obtain ⟨⟨n, faces, _, _, _, h⟩, hC, sign, hs, ι₀, ι₁, _, _, _, _, _, _, _, _, γ', _, _⟩ := F
  dsimp only at hn hfaces hsign hι₀ hι₁ hdeg
  subst hn
  obtain rfl := eq_of_heq hfaces
  obtain rfl := eq_of_heq hsign
  obtain rfl := eq_of_heq hι₀
  obtain rfl := eq_of_heq hι₁
  have hdeg := eq_of_heq hdeg
  unfold value edgeWeight triangleWeight
  refine congrArg₂ (· * ·) (congrArg (fun j => _ ^ (n' - j))
    (Fin.equiv_iff_eq.1 ⟨i₀.e⟩).symm) ?_
  simp only [hdeg]
  congr 1
  · funext a b
    refine congrFun ((extend_comp_bijective he₀ (bijective_pushEdge i₀) _ _).symm.trans ?_).symm
      (a, b)
    congr 1
    · funext d j
      exact if_congr (by rw [← Mark.restrictCol_label i₀.symm.isOrdEmbedding
        (fun d => i₀.symm.deg_eq φ d.2.2) c₀ d]; rfl) rfl rfl
    refine (extend_comp_bijective he₁ (bijective_pushEdge i₁) _ _).symm.trans ?_
    congr 1
    funext d j
    exact if_congr (by rw [← Mark.restrictCol_label i₁.symm.isOrdEmbedding
      (fun d => i₁.symm.deg_eq φ d.2.2) c₁ d]; rfl) rfl rfl
  · funext a b c
    refine congrFun ((extend_comp_bijective ht₀ (bijective_pushTriangle i₀) _ _).symm.trans ?_).symm
      (a, b, c)
    congr 1
    refine (extend_comp_bijective ht₁ (bijective_pushTriangle i₁) _ _).symm.trans ?_
    congr 1

end Filling

end HQFT.StateSum

end
