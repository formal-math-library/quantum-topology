import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.LineComparison
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.ProductFunctors

/-!
# Maps out of classified functors

A functor classified by an object maps to any functor with compatible maps out of the images of the
object.  For line bundles these maps are isomorphisms out of the inverse images, compatible with
composites.

## Main definitions

* `AlgebraicGeometry.LineBundleTensor.stackHom`: a map of line bundles over a map of schemes.

## Main results

* `AlgebraicGeometry.LineBundleTensor.ofElementsFiber_stackHom`: compatibility for line bundles.
* `DerivedGeometry.ClassicalPrestack.nonempty_ofElementsMap_hom_of_fibers`: the map.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsTheory.BunPicard
open CategoryTheory.Pseudofunctor.Grothendieck
open scoped CategoryTheory.Bicategory

namespace AlgebraicGeometry.LineBundleTensor

open AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type (u + 1)} [Category.{u} C] {F : C ⥤ Scheme.{u}}

/-- The module of a line bundle. -/
def stackModule {a : LocallyDiscrete Cᵒᵖ} (x : (lineBundleStack F).obj a) :
    (F.obj a.as.unop).Modules :=
  x.of.obj

/-- The map of modules of a map of line bundles. -/
def stackMap {a : LocallyDiscrete Cᵒᵖ} {x y : (lineBundleStack F).obj a} (φ : x ⟶ y) :
    stackModule x ⟶ stackModule y :=
  φ.iso.hom.hom

/-- Maps of line bundles are determined by the maps of modules. -/
theorem stackMap_ext {a : LocallyDiscrete Cᵒᵖ} {x y : (lineBundleStack F).obj a} {φ ψ : x ⟶ y}
    (h : stackMap φ = stackMap ψ) : φ = ψ :=
  Core.hom_ext (ObjectProperty.hom_ext _ h)

/-- A map of line bundles over one map from an isomorphism of modules. -/
def stackHom {a b : LocallyDiscrete Cᵒᵖ} (t : a ⟶ b) (x : (lineBundleStack F).obj a)
    (y : (lineBundleStack F).obj b)
    (φ : (Scheme.Modules.pullback (F.map t.as.unop)).obj (stackModule x) ≅ stackModule y) :
    ((lineBundleStack F).map t).toFunctor.obj x ⟶ y :=
  ⟨ObjectProperty.isoMk _ φ⟩

/-- The map of modules of a composite with it. -/
theorem stackMap_comp_stackHom {a b : LocallyDiscrete Cᵒᵖ} (t : a ⟶ b)
    (x' : (lineBundleStack F).obj b) (x : (lineBundleStack F).obj a)
    (y : (lineBundleStack F).obj b)
    (φ : (Scheme.Modules.pullback (F.map t.as.unop)).obj (stackModule x) ≅ stackModule y)
    (ψ : x' ⟶ ((lineBundleStack F).map t).toFunctor.obj x) :
    stackMap (ψ ≫ stackHom t x y φ) = stackMap ψ ≫ φ.hom :=
  rfl

/-- The map of modules of a composite of an inverse image with it. -/
theorem stackMap_map_comp_stackHom {a b : LocallyDiscrete Cᵒᵖ} (t : a ⟶ b)
    (x' x : (lineBundleStack F).obj a) (y : (lineBundleStack F).obj b)
    (φ : (Scheme.Modules.pullback (F.map t.as.unop)).obj (stackModule x) ≅ stackModule y)
    (ψ : x' ⟶ x) :
    stackMap (((lineBundleStack F).map t).toFunctor.map ψ ≫ stackHom t x y φ) =
      (Scheme.Modules.pullback (F.map t.as.unop)).map (stackMap ψ) ≫ φ.hom :=
  rfl

/-- The map of modules of the coherence of inverse images. -/
theorem stackMap_imageComp {a b d : LocallyDiscrete Cᵒᵖ} (s : a ⟶ b) (t : b ⟶ d) (r : a ⟶ d)
    (h : s ≫ t = r) (e : F.map t.as.unop ≫ F.map s.as.unop = F.map r.as.unop)
    (x : (lineBundleStack F).obj a) :
    stackMap ((lineBundleStack F).imageComp s t r h x) =
      (pullbackCompCongrIso e (stackModule x)).hom :=
  lineMap_imageComp s t r h e x

/-- Maps out of the images of an object form a square if their modules do. -/
theorem imageComp_stackHom {a b d : LocallyDiscrete Cᵒᵖ} (s : a ⟶ b) (t : b ⟶ d) (r : a ⟶ d)
    (h : s ≫ t = r) (e : F.map t.as.unop ≫ F.map s.as.unop = F.map r.as.unop)
    (x : (lineBundleStack F).obj a) (y : (lineBundleStack F).obj b) (z : (lineBundleStack F).obj d)
    (β : (Scheme.Modules.pullback (F.map s.as.unop)).obj (stackModule x) ≅ stackModule y)
    (γ : (Scheme.Modules.pullback (F.map r.as.unop)).obj (stackModule x) ≅ stackModule z)
    (n : (Scheme.Modules.pullback (F.map t.as.unop)).obj (stackModule y) ≅ stackModule z)
    (hn : γ.hom = composeMaps e β.hom n.hom) :
    (lineBundleStack F).imageComp s t r h x ≫ stackHom r x z γ =
      ((lineBundleStack F).map t).toFunctor.map (stackHom s x y β) ≫ stackHom t y z n := by
  refine stackMap_ext ((stackMap_comp_stackHom r _ x z γ _).trans (Eq.trans ?_
    (stackMap_map_comp_stackHom t _ y z n _).symm))
  exact (congrArg (· ≫ γ.hom) (stackMap_imageComp s t r h e x)).trans
    ((Iso.eq_inv_comp (pullbackCompCongrIso e (stackModule x))).1 hn)

/-- **Maps out of the values of a classified functor** form a square if their modules do. -/
theorem ofElementsFiber_stackHom {D : Type (u + 1)} [Category.{u} D] {G : D ⥤ Cᵒᵖ}
    {P : D ⥤ Type u} {d₀ : Cᵒᵖ} (c : (lineBundleStack F).obj ⟨d₀⟩)
    (ξ : ∀ p : P.Elements, d₀ ⟶ G.obj p.1)
    (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ G.map φ.1 = ξ q) {p q : P.Elements} (φ : p ⟶ q)
    (y : (lineBundleStack F).obj ⟨G.obj p.1⟩) (z : (lineBundleStack F).obj ⟨G.obj q.1⟩)
    (β : (Scheme.Modules.pullback (F.map (ξ p).unop)).obj (stackModule c) ≅ stackModule y)
    (γ : (Scheme.Modules.pullback (F.map (ξ q).unop)).obj (stackModule c) ≅ stackModule z)
    (n : (Scheme.Modules.pullback (F.map (G.map φ.1).unop)).obj (stackModule y) ≅ stackModule z)
    (e : F.map (G.map φ.1).unop ≫ F.map (ξ p).unop = F.map (ξ q).unop)
    (hn : γ.hom = composeMaps e β.hom n.hom) :
    ofElementsFiber G (lineBundleStack F) c ξ hξ φ ≫ stackHom (ξ q).toLoc c z γ =
      ((lineBundleStack F).map (G.map φ.1).toLoc).toFunctor.map (stackHom (ξ p).toLoc c y β) ≫
        stackHom (G.map φ.1).toLoc y z n := by
  have h : (ξ p).toLoc ≫ (G.map φ.1).toLoc = (ξ q).toLoc := by rw [← Quiver.Hom.comp_toLoc, hξ φ]
  rw [ofElementsFiber_eq _ _ _ _ _ _ h]
  exact imageComp_stackHom (ξ p).toLoc (G.map φ.1).toLoc (ξ q).toLoc h e c y z β γ n hn

end AlgebraicGeometry.LineBundleTensor

namespace DerivedGeometry.ClassicalPrestack

variable {k : Type u} [CommRing k] {D : Type (u + 1)} [Category.{u} D] (H : CommAlgCat.{u} k ⥤ D)
  (G : LocallyDiscrete D ⥤ᵖ Cat.{u, u + 1})
  (hG : ∀ R, IsGroupoid ((H.toPseudofunctor.comp G).obj R)) {d₀ : D} (c : G.obj ⟨d₀⟩)
  {P : CommAlgCat.{u} k ⥤ Type u} (ξ : ∀ p : P.Elements, d₀ ⟶ H.obj p.1)
  (hξ : ∀ {p q : P.Elements} (φ : p ⟶ q), ξ p ≫ H.map φ.1 = ξ q)
  (y : ∀ p : P.Elements, G.obj ⟨H.obj p.1⟩)
  (n : ∀ {p q : P.Elements} (φ : p ⟶ q), (G.map (H.map φ.1).toLoc).toFunctor.obj (y p) ⟶ y q)
  (β : ∀ p : P.Elements, (G.map (ξ p).toLoc).toFunctor.obj c ⟶ y p)

/-- **Compatible maps out of the images of an object** are a map out of the functor that it
classifies. -/
theorem nonempty_ofElementsMap_hom_of_fibers
    (A : (ofFunctor P).toBasedCategory ⥤ᵇ
      (ofPseudofunctor (H.toPseudofunctor.comp G) hG).toBasedCategory)
    (hβ : ∀ {p q : P.Elements} (φ : p ⟶ q),
      ofElementsFiber H G c ξ hξ φ ≫ β q = (G.map (H.map φ.1).toLoc).toFunctor.map (β p) ≫ n φ)
    (hobj : ∀ p : P.Elements, A.toFunctor.obj p =
      (⟨p.1, y p⟩ : Pseudofunctor.Grothendieck (H.toPseudofunctor.comp G)))
    (hmap : ∀ {p q : P.Elements} (φ : p ⟶ q), HEq (A.toFunctor.map φ) (⟨φ.1, n φ⟩ :
      (⟨p.1, y p⟩ : Pseudofunctor.Grothendieck (H.toPseudofunctor.comp G)) ⟶ ⟨q.1, y q⟩)) :
    Nonempty (ofElementsMap H G hG c ξ hξ ⟶ A) := by
  obtain ⟨⟨f, m, h₁, h₂⟩, w⟩ := A
  obtain rfl : f = fun p : P.Elements =>
      (⟨p.1, y p⟩ : Pseudofunctor.Grothendieck (H.toPseudofunctor.comp G)) := funext hobj
  refine ⟨{ toNatTrans :=
              { app := fun p => (fibreInclusion (H.toPseudofunctor.comp G) p.1).map (β p)
                naturality := fun p q φ => ?_ }
            isHomLift' := fun p => ?_ }⟩
  · refine (ofElements_map_comp H G c ξ hξ φ (β p) (β q) (n φ) (hβ φ)).trans ?_
    exact congrArg (_ ≫ ·) (eq_of_heq (hmap φ)).symm
  · exact IsHomLift.map (Pseudofunctor.Grothendieck.forget _)
      ((fibreInclusion (H.toPseudofunctor.comp G) p.1).map (β p))

end DerivedGeometry.ClassicalPrestack

end
