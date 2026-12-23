import Canon.Lemmas.ClassicalLanglands.Picard.TensorImages
import Canon.Lemmas.LanglandsSpectral.RK1.TensorMap.ElementsTransport
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMaps
import Canon.Lemmas.LanglandsStatement.RankOne.TimesGmAtlas

/-!
# Products of classified functors

A product map on the points of a stack takes the pair of the functors classified by two objects to
the functor classified by their product.  For line bundles the product is the tensor product.

## Main results

* `FurtherTheory.PairProduct.IsNaturalProduct.nonempty_hom`: the case of any product.
* `AlgebraicGeometry.LineBundleTensor.nonempty_hom_stackTensor`: tensor products of line bundles.
-/

universe u w v₁ v₂ u₁ u₂

open CategoryTheory AlgebraicGeometry Opposite DerivedGeometry
open scoped CategoryTheory.Bicategory

noncomputable section

namespace CategoryTheory.Pseudofunctor.Grothendieck

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  (F : C ⥤ D) (G : LocallyDiscrete D ⥤ᵖ Cat.{w, w + 1}) {d₀ : D} (c : G.obj ⟨d₀⟩)
  {P : C ⥤ Type w} (ξ : ∀ p : P.Elements, d₀ ⟶ F.obj p.1)
  (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ F.map φ.1 = ξ q)

/-- Morphisms out of the values of a classified functor that agree over a map give a square. -/
theorem ofElements_map_comp {p q : P.Elements} (φ : p ⟶ q) {y : G.obj ⟨F.obj p.1⟩}
    {z : G.obj ⟨F.obj q.1⟩} (β : (G.map (ξ p).toLoc).toFunctor.obj c ⟶ y)
    (γ : (G.map (ξ q).toLoc).toFunctor.obj c ⟶ z)
    (n : (G.map (F.map φ.1).toLoc).toFunctor.obj y ⟶ z)
    (h : ofElementsFiber F G c ξ hξ φ ≫ γ = (G.map (F.map φ.1).toLoc).toFunctor.map β ≫ n) :
    (ofElements F G c ξ hξ).map φ ≫ (fibreInclusion (F.toPseudofunctor.comp G) q.1).map γ =
      (fibreInclusion (F.toPseudofunctor.comp G) p.1).map β ≫
        (⟨φ.1, n⟩ : (⟨p.1, y⟩ : Grothendieck (F.toPseudofunctor.comp G)) ⟶ ⟨q.1, z⟩) := by
  refine (LanglandsSpectral.RK1.comp_fibreInclusion_map _ _).trans
    (Eq.trans ?_ (LanglandsSpectral.RK1.fibreInclusion_map_comp
      (⟨φ.1, n⟩ : (⟨p.1, y⟩ : Grothendieck (F.toPseudofunctor.comp G)) ⟶ ⟨q.1, z⟩) β).symm)
  exact Grothendieck.Hom.ext _ _ rfl ((Category.id_comp _).trans h)

end CategoryTheory.Pseudofunctor.Grothendieck

namespace FurtherTheory.PairProduct

open CategoryTheory.Pseudofunctor.Grothendieck

variable {k : Type u} [CommRing k] {D : Type (u + 1)} [Category.{u} D] {H : CommAlgCat.{u} k ⥤ D}
  {G : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1}}
  {hΦ : ∀ R, IsGroupoid ((H.toPseudofunctor.comp G).obj R)}
  {t : ∀ {R : CommAlgCat.{u} k}, (H.toPseudofunctor.comp G).obj ⟨R⟩ →
    (H.toPseudofunctor.comp G).obj ⟨R⟩ → (H.toPseudofunctor.comp G).obj ⟨R⟩}
  {th : ∀ {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : (H.toPseudofunctor.comp G).obj ⟨R⟩}
    {x' y' : (H.toPseudofunctor.comp G).obj ⟨S⟩},
    (((H.toPseudofunctor.comp G).map f.toLoc).toFunctor.obj x ⟶ x') →
      (((H.toPseudofunctor.comp G).map f.toLoc).toFunctor.obj y ⟶ y') →
        (((H.toPseudofunctor.comp G).map f.toLoc).toFunctor.obj (t x y) ⟶ t x' y')}
  {m : ((ClassicalPrestack.ofPseudofunctor (H.toPseudofunctor.comp G) hΦ).prod
      (ClassicalPrestack.ofPseudofunctor (H.toPseudofunctor.comp G) hΦ)).toBasedCategory ⥤ᵇ
    (ClassicalPrestack.ofPseudofunctor (H.toPseudofunctor.comp G) hΦ).toBasedCategory}

/-- **Products of classified functors**: a natural product map takes the pair of the functors
classified by two objects to that classified by an object whose images are their products. -/
theorem IsNaturalProduct.nonempty_hom
    (hm : IsNaturalProduct (H.toPseudofunctor.comp G)
      (ClassicalPrestack.ofPseudofunctor (H.toPseudofunctor.comp G) hΦ) _ m
      (fun x y => ofPoints hΦ x y) (fun f => ofPointsHom hΦ f)
      (fun {R} x y => (⟨R, t x y⟩ : Pseudofunctor.Grothendieck (H.toPseudofunctor.comp G)))
      (fun {R S} f {x y x' y'} u v =>
        (⟨f, th f u v⟩ : (⟨R, t x y⟩ : Pseudofunctor.Grothendieck (H.toPseudofunctor.comp G)) ⟶
          ⟨S, t x' y'⟩)))
    {d₀ : D} {c₀ c c' : G.obj ⟨d₀⟩} {P : CommAlgCat.{u} k ⥤ Type u}
    (ξ : ∀ p : P.Elements, d₀ ⟶ H.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ H.map φ.1 = ξ q)
    (β : ∀ p : P.Elements, (G.map (ξ p).toLoc).toFunctor.obj c₀ ⟶
      t (R := p.1) ((G.map (ξ p).toLoc).toFunctor.obj c) ((G.map (ξ p).toLoc).toFunctor.obj c'))
    (hβ : ∀ {p q : P.Elements} (φ : p ⟶ q), ofElementsFiber H G c₀ ξ hξ φ ≫ β q =
      (G.map (H.map φ.1).toLoc).toFunctor.map (β p) ≫
        th φ.1 (ofElementsFiber H G c ξ hξ φ) (ofElementsFiber H G c' ξ hξ φ)) :
    Nonempty (ClassicalPrestack.ofElementsMap H G hΦ c₀ ξ hξ ⟶
      BasedFunctor.comp (ClassicalPrestack.prodLift (ClassicalPrestack.ofElementsMap H G hΦ c ξ hξ)
        (ClassicalPrestack.ofElementsMap H G hΦ c' ξ hξ)) m) := by
  obtain ⟨e, he, hn⟩ := hm
  let x (c : G.obj ⟨d₀⟩) (p : P.Elements) : (H.toPseudofunctor.comp G).obj ⟨p.1⟩ :=
    (G.map (ξ p).toLoc).toFunctor.obj c
  let b (p : P.Elements) : (⟨p.1, x c₀ p⟩ : Pseudofunctor.Grothendieck (H.toPseudofunctor.comp G)) ⟶
      ⟨p.1, t (x c p) (x c' p)⟩ := (fibreInclusion (H.toPseudofunctor.comp G) p.1).map (β p)
  refine ⟨{ toNatTrans :=
              { app := fun p => b p ≫ e p.1 (x c p) (x c' p)
                naturality := fun p q φ => ?_ }
            isHomLift' := fun p => ?_ }⟩
  · have h₁ : (ofElements H G c₀ ξ hξ).map φ ≫ b q = b p ≫ (⟨φ.1, th φ.1
        (ofElementsFiber H G c ξ hξ φ) (ofElementsFiber H G c' ξ hξ φ)⟩ :
          (⟨p.1, t (x c p) (x c' p)⟩ : Pseudofunctor.Grothendieck (H.toPseudofunctor.comp G)) ⟶
            ⟨q.1, t (x c q) (x c' q)⟩) :=
      ofElements_map_comp H G c₀ ξ hξ φ (β p) (β q) _ (hβ φ)
    have h₂ := hn p.1 q.1 φ.1 (x c p) (x c' p) (x c q) (x c' q) (ofElementsFiber H G c ξ hξ φ)
      (ofElementsFiber H G c' ξ hξ φ)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e q.1 (x c q) (x c' q)) h₁)).trans
      ((Category.assoc _ _ _).trans ((congrArg (b p ≫ ·) h₂.symm).trans
        (Category.assoc _ _ _).symm))
  · have h₁ : (ClassicalPrestack.ofPseudofunctor (H.toPseudofunctor.comp G) hΦ).p.IsHomLift
        (𝟙 p.1) (b p) := IsHomLift.map (Pseudofunctor.Grothendieck.forget _) (b p)
    have h₂ := he p.1 (x c p) (x c' p)
    exact @IsHomLift.comp_of_lift_id _ _ _ _ (ClassicalPrestack.ofPseudofunctor
      (H.toPseudofunctor.comp G) hΦ).p p.1 _ _ _ (b p) (e p.1 (x c p) (x c' p)) h₁ h₂

end FurtherTheory.PairProduct

namespace AlgebraicGeometry.LineBundleTensor

open FurtherTheory.PairProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k] {C : Type (u + 1)} [Category.{u} C] {F : C ⥤ Scheme.{u}}
  {H : CommAlgCat.{u} k ⥤ Cᵒᵖ}
  {hΦ : ∀ R, IsGroupoid ((H.toPseudofunctor.comp (lineBundleStack F)).obj R)}
  {m : ((ClassicalPrestack.ofPseudofunctor (H.toPseudofunctor.comp (lineBundleStack F)) hΦ).prod
      (ClassicalPrestack.ofPseudofunctor (H.toPseudofunctor.comp (lineBundleStack F))
        hΦ)).toBasedCategory ⥤ᵇ (ClassicalPrestack.ofPseudofunctor
      (H.toPseudofunctor.comp (lineBundleStack F)) hΦ).toBasedCategory}

/-- **Tensor products of classified functors**: a tensor product map on the points of the stack of
line bundles along `F` takes the pair of the functors classified by two line bundles to that
classified by their tensor product. -/
theorem nonempty_hom_stackTensor
    (hm : IsNaturalProduct (H.toPseudofunctor.comp (lineBundleStack F))
      (ClassicalPrestack.ofPseudofunctor (H.toPseudofunctor.comp (lineBundleStack F)) hΦ) _ m
      (fun x y => ofPoints hΦ x y) (fun f => ofPointsHom hΦ f)
      (fun {R} x y => (⟨R, tensorFiber (F := F) (H := H) x y⟩ :
        Pseudofunctor.Grothendieck (H.toPseudofunctor.comp (lineBundleStack F))))
      (fun {R S} f {x y x' y'} u v => (⟨f, tensorFiberHom (F := F) (H := H) f u v⟩ :
        (⟨R, tensorFiber (F := F) (H := H) x y⟩ :
          Pseudofunctor.Grothendieck (H.toPseudofunctor.comp (lineBundleStack F))) ⟶
        ⟨S, tensorFiber (F := F) (H := H) x' y'⟩)))
    {d₀ : Cᵒᵖ} (c c' : (lineBundleStack F).obj ⟨d₀⟩) {P : CommAlgCat.{u} k ⥤ Type u}
    (ξ : ∀ p : P.Elements, d₀ ⟶ H.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ H.map φ.1 = ξ q) :
    Nonempty (ClassicalPrestack.ofElementsMap H (lineBundleStack F) hΦ (stackTensor c c') ξ hξ ⟶
      BasedFunctor.comp (ClassicalPrestack.prodLift
        (ClassicalPrestack.ofElementsMap H (lineBundleStack F) hΦ c ξ hξ)
        (ClassicalPrestack.ofElementsMap H (lineBundleStack F) hΦ c' ξ hξ)) m) :=
  IsNaturalProduct.nonempty_hom (H := H) (G := lineBundleStack F) (t := @tensorFiber _ _ _ _ F H)
    (th := @tensorFiberHom _ _ _ _ F H) hm ξ hξ (fun p => stackTensorImage (ξ p).toLoc c c')
    fun φ => ofElementsFiber_stackTensor c c' ξ hξ φ

end AlgebraicGeometry.LineBundleTensor

end
