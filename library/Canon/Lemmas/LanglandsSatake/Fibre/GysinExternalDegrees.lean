/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.Convolution.ProductDimension
import Canon.Lemmas.LanglandsSatake.Fibre.GenericGysin

/-!
# The degrees of the Gysin family of a product

When a family `γ` has degree `-m` on the part of dimension `m`, so has the family `γ ⊠ 1` of the
product with a second factor, compared with the direct image by a map natural in both factors, for bifunctors carrying the
projections onto parts to those onto their preimages, as external products do.

## Main results

* `LanglandsSatake.gradedPost_external_dimensionLocus_mem_degreeClasses`
-/

noncomputable section

universe w w₁ w₂ v v₁ v₂ v₃ v₄ u u₁ u₂ u₃ u₄

open CategoryTheory Limits Abelian TopologicalSpace AlgebraicGeometry DerivedGeometry
  ClassicalLanglands

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt

section Abstract

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasExt.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [HasExt.{w} D]
  {C₁₀ : Type u₄} [Category.{v₄} C₁₀] {D₀ : Type*} [Category D₀]
  (F : C₁₀ ⥤ C₁) (F' : D₀ ⥤ D) (B : C₁ ⥤ C₂ ⥤ D)
  [∀ X, (B.obj X).Additive] [∀ X, PreservesFiniteLimits (B.obj X)]
  [∀ X, PreservesFiniteColimits (B.obj X)] [∀ Y, (B.flip.obj Y).Additive]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B₀ : C₁₀ ⥤ C₂ ⥤ D₀) {X : C₁} {O₀ : C₁₀} {N : C₂}
  (e : (B.obj (F.obj O₀)).obj N ⟶ F'.obj ((B₀.obj O₀).obj N))
  (he₁ : ∀ g : O₀ ⟶ O₀, (B.map (F.map g)).app N ≫ e = e ≫ F'.map ((B₀.map g).app N))
  (he₂ : ∀ g : N ⟶ N, (B.obj (F.obj O₀)).map g ≫ e = e ≫ F'.map ((B₀.obj O₀).map g))

include he₁ he₂ in
/-- The family of a product after a product of maps is the product of the family after them. -/
theorem gradedPost_external_map_eq (γ : ∀ c, Ext X (F.obj O₀) c) (g : O₀ ⟶ O₀) (g' : N ⟶ N) :
    gradedPost (gradedPost (gradedMap (B.flip.obj N) γ) e)
        (F'.map ((B₀.map g).app N ≫ (B₀.obj O₀).map g')) =
      gradedPost (gradedComp (gradedMap (B.flip.obj N) (gradedPost γ (F.map g)))
        (gradedMap (B.obj (F.obj O₀)) (gradedOf g'))) e := by
  simp only [gradedMap_gradedOf, gradedComp_gradedOf, gradedMap_gradedPost, gradedPost_gradedPost,
    Functor.map_comp]
  refine congrArg (gradedPost _) ?_
  dsimp
  simp only [Category.assoc]
  rw [he₂, reassoc_of% (he₁ g)]

end Abstract

/-- The projections of disjoint parts compose to zero. -/
theorem clopenProjection_app_comp_app_eq_zero {S : TopCat.{u}}
    {R : Sheaf (Opens.grothendieckTopology S) RingCat.{u}} {V W : Opens S}
    (hV : IsClosed (V : Set S)) (hW : IsClosed (W : Set S)) (hd : V ⊓ W = ⊥)
    (M : SheafOfModules.{u} R) :
    (clopenProjection R hV).app M ≫ (clopenProjection R hW).app M = 0 := by
  rw [← NatTrans.comp_app, clopenProjection_comp,
    clopenProjection_congr hd _ (by rw [Opens.coe_bot]; exact isClosed_empty), clopenProjection_bot]
  rfl

variable {k : Type u} [Field k]

/-- The projection of a part of dimension `m` as a family has degree `-m`. -/
theorem gradedOf_clopenProjection_mem_degreeClasses {Y : Over (Spec (CommRingCat.of k))}
    [Smooth Y.hom] (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) (m : ℕ) :
    gradedOf (C := SheafOfModules.{u} (differentialOperatorSheaf Y)) (A := N) (B := N)
      ((clopenProjection (differentialOperatorSheaf Y)
      (isClosed_dimensionLocus' Y m)).app N) ∈ degreeClasses (-(m : ℤ)) N N := by
  refine mem_degreeClasses_iff.2 (funext fun n => ?_)
  rw [degreeProjection_apply]
  match n with
  | 0 =>
    simp only [gradedOf, Ext.mk₀_comp_mk₀, ← NatTrans.comp_app, clopenProjection_comp]
    rw [clopenProjection_congr (W' := dimensionLocus Y m)
      (inf_eq_left.2 fun x hx => (mem_degreeLocus_iff hx).2 (by omega)) _
        (isClosed_dimensionLocus' Y m)]
  | n + 1 => simp [gradedOf]

variable {E T Y : Over (Spec (CommRingCat.of k))} [Smooth E.hom] [Smooth T.hom]
  [Smooth Y.hom] [Smooth (E ⨯ Y).hom] [Smooth (T ⨯ Y).hom] [CompactSpace E.left]
  [CompactSpace Y.left]
  (F : SheafOfModules.{u} (differentialOperatorSheaf E) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf T))
  (F' : SheafOfModules.{u} (differentialOperatorSheaf (E ⨯ Y)) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf (T ⨯ Y)))
  [F'.Additive]
  (B : SheafOfModules.{u} (differentialOperatorSheaf T) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (T ⨯ Y)))
  [∀ M, (B.obj M).Additive] [∀ N, (B.flip.obj N).Additive]
  [∀ M, PreservesFiniteLimits (B.obj M)] [∀ M, PreservesFiniteColimits (B.obj M)]
  [∀ N, PreservesFiniteLimits (B.flip.obj N)] [∀ N, PreservesFiniteColimits (B.flip.obj N)]
  (hl : ∀ M N (W : T.left.Opens) (hW : IsClosed (W : Set T.left)),
    (B.map ((clopenProjection _ hW).app M)).app N =
      (clopenProjection (differentialOperatorSheaf (T ⨯ Y))
        (W := (prod.fst : T ⨯ Y ⟶ T).left ⁻¹ᵁ W)
        (hW.preimage (prod.fst : T ⨯ Y ⟶ T).left.continuous)).app ((B.obj M).obj N))
  (hr : ∀ M N (W : Y.left.Opens) (hW : IsClosed (W : Set Y.left)),
    (B.obj M).map ((clopenProjection _ hW).app N) =
      (clopenProjection (differentialOperatorSheaf (T ⨯ Y))
        (W := (prod.snd : T ⨯ Y ⟶ Y).left ⁻¹ᵁ W)
        (hW.preimage (prod.snd : T ⨯ Y ⟶ Y).left.continuous)).app ((B.obj M).obj N))
  (B₀ : SheafOfModules.{u} (differentialOperatorSheaf E) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf (E ⨯ Y)))
  [∀ M, (B₀.obj M).Additive] [∀ N, (B₀.flip.obj N).Additive]
  (hl₀ : ∀ M N (W : E.left.Opens) (hW : IsClosed (W : Set E.left)),
    (B₀.map ((clopenProjection _ hW).app M)).app N =
      (clopenProjection (differentialOperatorSheaf (E ⨯ Y))
        (W := (prod.fst : E ⨯ Y ⟶ E).left ⁻¹ᵁ W)
        (hW.preimage (prod.fst : E ⨯ Y ⟶ E).left.continuous)).app ((B₀.obj M).obj N))
  (hr₀ : ∀ M N (W : Y.left.Opens) (hW : IsClosed (W : Set Y.left)),
    (B₀.obj M).map ((clopenProjection _ hW).app N) =
      (clopenProjection (differentialOperatorSheaf (E ⨯ Y))
        (W := (prod.snd : E ⨯ Y ⟶ Y).left ⁻¹ᵁ W)
        (hW.preimage (prod.snd : E ⨯ Y ⟶ Y).left.continuous)).app ((B₀.obj M).obj N))
  {X : SheafOfModules.{u} (differentialOperatorSheaf T)}
  {O₀ : SheafOfModules.{u} (differentialOperatorSheaf E)}
  (N : SheafOfModules.{u} (differentialOperatorSheaf Y))
  (e : (B.obj (F.obj O₀)).obj N ⟶ F'.obj ((B₀.obj O₀).obj N))
  (he₁ : ∀ g : O₀ ⟶ O₀, (B.map (F.map g)).app N ≫ e = e ≫ F'.map ((B₀.map g).app N))
  (he₂ : ∀ g : N ⟶ N, (B.obj (F.obj O₀)).map g ≫ e = e ≫ F'.map ((B₀.obj O₀).map g))
  {γ : ∀ c, Ext X (F.obj O₀) c}
  (hγ : ∀ m : ℕ, gradedPost γ (F.map ((clopenProjection (differentialOperatorSheaf E)
    (isClosed_dimensionLocus' E m)).app O₀)) ∈ degreeClasses (-(m : ℤ)) X (F.obj O₀))

set_option maxHeartbeats 1600000 in
-- the instances on the classes of a product are compared by unfolding
omit [Smooth E.hom] [Smooth T.hom] [Smooth Y.hom] [Smooth (E ⨯ Y).hom] [CompactSpace E.left]
  [CompactSpace Y.left] [F'.Additive] in
/-- A family after a composite has the degree of the family after the first map. -/
theorem gradedPost_map_comp_mem_degreeClasses {d : ℤ}
    {A : SheafOfModules.{u} (differentialOperatorSheaf (T ⨯ Y))}
    {W : SheafOfModules.{u} (differentialOperatorSheaf (E ⨯ Y))} {x : ∀ n, Ext A (F'.obj W) n}
    (q q' : W ⟶ W) (h : gradedPost x (F'.map q) ∈ degreeClasses d A (F'.obj W)) :
    gradedPost x (F'.map (q ≫ q')) ∈ degreeClasses d A (F'.obj W) := by
  rw [F'.map_comp, ← gradedPost_gradedPost, mem_degreeClasses_iff, degreeProjection_gradedPost,
    mem_degreeClasses_iff.1 h]

set_option maxHeartbeats 1600000 in
-- the instances on the classes of a product are compared by unfolding
omit [Smooth E.hom] [Smooth (E ⨯ Y).hom] [CompactSpace E.left] [CompactSpace Y.left]
  [F'.Additive] [∀ M, (B₀.obj M).Additive]
  [∀ N, (B₀.flip.obj N).Additive] in
include hl hr he₁ he₂ in
/-- A product of parts of degrees `d` and `d'` has degree `d + d'`. -/
theorem gradedPost_external_map_mem_degreeClasses {d d' : ℤ} (g : O₀ ⟶ O₀) (g' : N ⟶ N)
    (hx : gradedPost γ (F.map g) ∈ degreeClasses d X (F.obj O₀))
    (hy : gradedOf g' ∈ degreeClasses d' N N) :
    gradedPost (gradedPost (gradedMap (B.flip.obj N) γ) e)
        (F'.map ((B₀.map g).app N ≫ (B₀.obj O₀).map g')) ∈
      degreeClasses (d + d') ((B.obj X).obj N) (F'.obj ((B₀.obj O₀).obj N)) := by
  rw [gradedPost_external_map_eq F F' B B₀ e he₁ he₂ γ g g', mem_degreeClasses_iff,
    degreeProjection_gradedPost]
  refine congrArg (gradedPost · e)
    ((degreeProjection_external B hl hr _ d hy).trans ?_)
  rw [mem_degreeClasses_iff.1 hx]

set_option maxHeartbeats 2400000 in
include hl hr hl₀ hr₀ hγ he₁ he₂ in
/-- **The family of a product has degree `-D` on its part of dimension `D`.** -/
theorem gradedPost_external_dimensionLocus_mem_degreeClasses (D : ℕ) :
    gradedPost (gradedPost (gradedMap (B.flip.obj N) γ) e)
      (F'.map ((clopenProjection (differentialOperatorSheaf (E ⨯ Y))
        (isClosed_dimensionLocus' (E ⨯ Y) D)).app ((B₀.obj O₀).obj N))) ∈
      degreeClasses (-(D : ℤ)) ((B.obj X).obj N) (F'.obj ((B₀.obj O₀).obj N)) := by
  obtain ⟨s, hs⟩ := exists_sum_clopenProjection_dimensionLocus (X := E) O₀
  obtain ⟨s', hs'⟩ := exists_sum_clopenProjection_dimensionLocus (X := Y) N
  let p : ℕ → (O₀ ⟶ O₀) := fun m =>
    (clopenProjection _ (isClosed_dimensionLocus' E m)).app O₀
  let p' : ℕ → (N ⟶ N) := fun m => (clopenProjection _ (isClosed_dimensionLocus' Y m)).app N
  let P := (clopenProjection (differentialOperatorSheaf (E ⨯ Y))
    (isClosed_dimensionLocus' (E ⨯ Y) D)).app ((B₀.obj O₀).obj N)
  let q : ℕ × ℕ → ((B₀.obj O₀).obj N ⟶ (B₀.obj O₀).obj N) := fun a =>
    (B₀.map (p a.1)).app N ≫ (B₀.obj O₀).map (p' a.2)
  have hq : ∑ a ∈ s ×ˢ s', q a = 𝟙 _ := by
    rw [Finset.sum_product]
    simp only [q, ← Preadditive.comp_sum, ← Functor.map_sum]
    rw [show ∑ m' ∈ s', p' m' = 𝟙 N from hs', CategoryTheory.Functor.map_id]
    simp only [Category.comp_id]
    change ∑ m ∈ s, (B₀.flip.obj N).map (p m) = _
    rw [← Functor.map_sum, show ∑ m ∈ s, p m = 𝟙 O₀ from hs, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨L, hL⟩ : ∃ L : ((B₀.obj O₀).obj N ⟶ (B₀.obj O₀).obj N) →+
      ∀ n, Ext ((B.obj X).obj N) (F'.obj ((B₀.obj O₀).obj N)) n, ∀ g, L g =
        gradedPost (gradedPost (gradedMap (B.flip.obj N) γ) e) (F'.map g) :=
    ⟨AddMonoidHom.mk' (fun g =>
      gradedPost (gradedPost (gradedMap (B.flip.obj N) γ) e) (F'.map g))
      fun g g' => funext fun n => by
        simp [gradedPost, Functor.map_add, Ext.mk₀_add, Ext.comp_add], fun _ => rfl⟩
  rw [← hL P]
  rw [show P = ∑ a ∈ s ×ˢ s', q a ≫ P by rw [← Preadditive.sum_comp, hq, Category.id_comp],
    map_sum]
  refine sum_mem fun ⟨m, m'⟩ _ => ?_
  have hsplit : q (m, m') = (clopenProjection (differentialOperatorSheaf (E ⨯ Y))
      (W := (prod.fst : E ⨯ Y ⟶ E).left ⁻¹ᵁ dimensionLocus E m ⊓
        (prod.snd : E ⨯ Y ⟶ Y).left ⁻¹ᵁ dimensionLocus Y m')
      (((isClosed_dimensionLocus' E m).preimage (prod.fst : E ⨯ Y ⟶ E).left.continuous).inter
        ((isClosed_dimensionLocus' Y m').preimage (prod.snd : E ⨯ Y ⟶ Y).left.continuous))).app
      ((B₀.obj O₀).obj N) := by
    simp only [q, p, p']
    rw [hl₀, hr₀, ← NatTrans.comp_app]
    exact congr_app (clopenProjection_comp _ _) _
  by_cases hD : m + m' = D
  · -- the part of the product is the product of the parts
    rw [hL, show -(D : ℤ) = -(m : ℤ) + -(m' : ℤ) by omega]
    exact gradedPost_map_comp_mem_degreeClasses F' (q (m, m')) P
      (gradedPost_external_map_mem_degreeClasses F F' B hl hr B₀ N e he₁ he₂ (p m) (p' m') (hγ m)
        (gradedOf_clopenProjection_mem_degreeClasses N m'))
  · have h0 : q (m, m') ≫ P = 0 := by
      rw [hsplit]
      have hb : ((prod.fst : E ⨯ Y ⟶ E).left ⁻¹ᵁ dimensionLocus E m ⊓
          (prod.snd : E ⨯ Y ⟶ Y).left ⁻¹ᵁ dimensionLocus Y m') ⊓ dimensionLocus (E ⨯ Y) D = ⊥ :=
        eq_bot_iff.2 fun x hx =>
          (hD (dimensionLocus_unique (mem_dimensionLocus_prod hx.1.1 hx.1.2) hx.2)).elim
      exact clopenProjection_app_comp_app_eq_zero _ (isClosed_dimensionLocus' (E ⨯ Y) D) hb _
    rw [show L (q (m, m') ≫ P) = 0 from (congrArg L h0).trans (map_zero L)]
    exact zero_mem _

end LanglandsSatake

end
