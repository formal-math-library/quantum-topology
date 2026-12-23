import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.LineMaps
import Canon.Lemmas.LanglandsStatement.RankOne.TensorMapExists

/-!
# Comparisons of associated bundles along composites

The adjoint comparisons of associated bundles compose through inverse images along composites, as
do the maps of modules under morphisms of the prestack of line bundles.

## Main results

* `LanglandsTheory.BunPicard.adjoint_bundleComparison_compOver`.
* `LanglandsTheory.BunPicard.linesFunctor`: a functor to the prestack of line bundles
  from compatible isomorphisms of inverse images.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open AlgebraicGeometry DerivedGeometry
open scoped CategoryTheory.Bicategory

namespace LanglandsTheory.BunPicard

section SchemeTorsor

open AlgebraicGeometry AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open AlgebraicGeometry.Scheme.Modules (pullbackCompCongrIso)

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Y Y' Y'' : Over (Spec (CommRingCat.of k))}
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
  {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y'}
  {R : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y''}
  {g : Y'' ⟶ Y'} {f : Y' ⟶ Y}

/-- The comparison along a composite of maps of torsors is the composite of comparisons. -/
theorem bundleComparison_compOver (e : MapOver g R Q) (e' : MapOver f Q P)
    (V : FDComod.{u, u} k H) :
    bundleComparison (e.compOver e' rfl) V =
      bundleComparison e' V ≫ (Scheme.Modules.pushforward f.left).map (bundleComparison e V) ≫
        (Scheme.Modules.pushforwardComp g.left f.left).hom.app (R.associatedBundle V) := by
  refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U ↦ ?_)
  refine ModuleCat.hom_ext (LinearMap.ext fun t ↦ Subtype.ext ?_)
  have key : ∀ a : totalSections Y.hom P.proj.left U.unop,
      totalPullback Y'.hom Y''.hom Q.proj.left R.proj.left g.left (Over.w g) e.hom.left
          (congrArg CommaMorphism.left e.isPullback.w) (f.left ⁻¹ᵁ U.unop)
        (totalPullback Y.hom Y'.hom P.proj.left Q.proj.left f.left (Over.w f) e'.hom.left
          (congrArg CommaMorphism.left e'.isPullback.w) U.unop a) =
      totalPullback Y.hom Y''.hom P.proj.left R.proj.left (g ≫ f).left (Over.w (g ≫ f))
          (e.compOver e' rfl).hom.left
          (congrArg CommaMorphism.left (e.compOver e' rfl).isPullback.w) U.unop a := fun a ↦
    overMap_comp _ _ _ _ _ _ a
  exact ((LinearMap.rTensor_comp_apply V _ _ _).symm.trans
    (LinearMap.congr_fun (congrArg (LinearMap.rTensor V) (LinearMap.ext key)) t.1)).symm

/-- The adjoints of the comparisons compose through the inverse image along a composite. -/
theorem adjoint_bundleComparison_compOver (e : MapOver g R Q) (e' : MapOver f Q P) {f' : Y'' ⟶ Y}
    (w : g ≫ f = f') (wl : g.left ≫ f.left = f'.left) (V : FDComod.{u, u} k H) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f'.left).homEquiv _ _).symm
        (bundleComparison (e.compOver e' w) V) =
      (pullbackCompCongrIso wl (P.associatedBundle V)).inv ≫
        (Scheme.Modules.pullback g.left).map
          (((Scheme.Modules.pullbackPushforwardAdjunction f.left).homEquiv _ _).symm
            (bundleComparison e' V)) ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction g.left).homEquiv _ _).symm
          (bundleComparison e V) := by
  subst w
  rw [Scheme.Modules.pullbackCompCongrIso_inv, eqToHom_refl, Category.id_comp,
    Equiv.symm_apply_eq]
  refine (bundleComparison_compOver e e' V).trans ?_
  refine Eq.trans ?_ (Scheme.Modules.homEquiv_pullbackComp_inv_comp g.left f.left _ _).symm
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

end SchemeTorsor

section LineBundleTensor

open AlgebraicGeometry AlgebraicGeometry.LineBundleTensor

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D]
  {F : C ⥤ Scheme.{u}} {H : D ⥤ Cᵒᵖ}

/-- The map out of the inverse image of modules under a map of points. -/
def moduleMap {a b : Pseudofunctor.Grothendieck (points F H)} (x : a ⟶ b) :
    (Scheme.Modules.pullback (baseMap x.base)).obj a.fiber.of.obj ⟶ b.fiber.of.obj :=
  moduleHom x.fiber

/-- The point of an object and an invertible module on its scheme. -/
abbrev linePointOf {R : D} (M : (F.obj (H.obj R).unop).Modules)
    (hM : Scheme.Modules.IsInvertible M) : Pseudofunctor.Grothendieck (points F H) :=
  ⟨R, ⟨⟨M, hM⟩⟩⟩

/-- A map of points from a map of objects and an isomorphism out of the inverse image. -/
def lineArrow {R S : D} {M : (F.obj (H.obj R).unop).Modules} (hM : Scheme.Modules.IsInvertible M)
    {N : (F.obj (H.obj S).unop).Modules} (hN : Scheme.Modules.IsInvertible N) (f : R ⟶ S)
    (φ : (Scheme.Modules.pullback (baseMap f)).obj M ≅ N) :
    linePointOf M hM ⟶ linePointOf N hN where
  base := f
  fiber := ⟨ObjectProperty.isoMk _ φ⟩

/-- The map of modules under a map of points is an isomorphism. -/
theorem isIso_moduleMap {a b : Pseudofunctor.Grothendieck (points F H)} (x : a ⟶ b) :
    IsIso (moduleMap x) :=
  ((ObjectProperty.ι _).mapIso x.fiber.iso).isIso_hom

/-- The map of modules under a composite of maps of points. -/
theorem moduleMap_comp {a b c : Pseudofunctor.Grothendieck (points F H)} (x : a ⟶ b)
    (y : b ⟶ c) :
    moduleMap (x ≫ y) =
      (Scheme.Modules.pullbackCompCongrIso (baseMap_comp x.base y.base) a.fiber.of.obj).inv ≫
        (Scheme.Modules.pullback (baseMap y.base)).map (moduleMap x) ≫ moduleMap y := by
  change moduleHom (x ≫ y).fiber = _
  rw [Pseudofunctor.Grothendieck.categoryStruct_comp_fiber]
  exact congrArg (· ≫ _) (moduleHom_mapComp x.base y.base a.fiber)

/-- The same along a map of objects that is equal to the composite. -/
theorem moduleMap_comp_of_eq {a b c : Pseudofunctor.Grothendieck (points F H)} (x : a ⟶ b)
    (y : b ⟶ c) {f : a.base ⟶ c.base} (hf : f = x.base ≫ y.base)
    (e : baseMap y.base ≫ baseMap x.base = baseMap (F := F) (H := H) f)
    {u : (Scheme.Modules.pullback (baseMap f)).obj a.fiber.of.obj ⟶ c.fiber.of.obj}
    (hu : u ≍ moduleMap (x ≫ y)) :
    u = (Scheme.Modules.pullbackCompCongrIso e a.fiber.of.obj).inv ≫
      (Scheme.Modules.pullback (baseMap y.base)).map (moduleMap x) ≫ moduleMap y := by
  subst hf
  obtain rfl : e = baseMap_comp x.base y.base := rfl
  exact (eq_of_heq hu).trans (moduleMap_comp x y)

/-- Maps of points with one map under them and one map of modules are equal. -/
theorem hom_ext_of_moduleMap {a b : Pseudofunctor.Grothendieck (points F H)} {x y : a ⟶ b}
    (hb : x.base = y.base)
    (h : moduleMap x =
      eqToHom (congrArg (fun g ↦ (Scheme.Modules.pullback (baseMap g)).obj a.fiber.of.obj) hb) ≫
        moduleMap y) : x = y := by
  obtain ⟨f, u⟩ := x
  obtain ⟨g, v⟩ := y
  obtain rfl : f = g := hb
  rw [eqToHom_refl, Category.id_comp] at h
  obtain rfl : u = v := Core.hom_ext (ObjectProperty.hom_ext _ h)
  rfl

/-- Equal maps of points have equal maps of modules. -/
theorem moduleMap_heq {a b : Pseudofunctor.Grothendieck (points F H)} {x y : a ⟶ b} (h : x = y) :
    HEq (moduleMap x) (moduleMap y) := by
  subst h
  rfl

/-- Maps of points with one map of objects and one map of modules are equal. -/
theorem hom_ext_of_moduleMap_heq {a b : Pseudofunctor.Grothendieck (points F H)} {x y : a ⟶ b}
    (hb : x.base = y.base) (h : HEq (moduleMap x) (moduleMap y)) : x = y := by
  obtain ⟨f, u⟩ := x
  obtain ⟨g, v⟩ := y
  obtain rfl : f = g := hb
  exact hom_ext_of_moduleMap rfl ((eq_of_heq h).trans (Category.id_comp _).symm)

/-- Isomorphic invertible modules are related by a map of points over the identity. -/
theorem exists_lineArrow_id {R : D} {M N : (F.obj (H.obj R).unop).Modules}
    (hM : Scheme.Modules.IsInvertible M) (hN : Scheme.Modules.IsInvertible N) (i : M ≅ N) :
    ∃ x : linePointOf M hM ⟶ linePointOf N hN, x.base = 𝟙 R := by
  have h : baseMap (F := F) (H := H) (𝟙 R) = 𝟙 _ := by
    simp [baseMap]
  exact ⟨lineArrow hM hN (𝟙 R) ((Scheme.Modules.pullbackCongr h).app M ≪≫
    (Scheme.Modules.pullbackId _).app M ≪≫ i), rfl⟩

/-- An idempotent map of points over an identity is the identity. -/
theorem eq_id_of_comp_self {D : Type u} [CommRing D]
    {Φ : LocallyDiscrete (CommAlgCat.{u} D) ⥤ᵖ Cat.{u, u + 1}} (hΦ : ∀ R, IsGroupoid (Φ.obj R))
    {a : Pseudofunctor.Grothendieck Φ} (x : a ⟶ a) (hx : x.base = 𝟙 a.base) (h : x ≫ x = x) :
    x = 𝟙 a :=
  (ClassicalPrestack.existsUnique_grothendieck_factorisation Φ hΦ x (𝟙 _) x
    (Category.comp_id _).symm).unique ⟨hx, h⟩ ⟨rfl, Category.comp_id x⟩

/-- The identification along a composite, read along an equal map. -/
theorem eqToHom_pullbackCompCongrIso_inv {X Y Z : Scheme.{u}} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z}
    {g g' : X ⟶ Z} (h : g' = g) (e : g₁ ≫ g₂ = g) (e' : g₁ ≫ g₂ = g') (M : Z.Modules)
    (p : (Scheme.Modules.pullback g').obj M = (Scheme.Modules.pullback g).obj M) :
    eqToHom p ≫ (Scheme.Modules.pullbackCompCongrIso e M).inv =
      (Scheme.Modules.pullbackCompCongrIso e' M).inv := by
  subst h
  simp

/-- The map out of the inverse image along a composite given by maps out of the inverse images
along its factors. -/
def composeMaps {X Y Z : Scheme.{u}} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g : X ⟶ Z} (e : g₁ ≫ g₂ = g)
    {L : Z.Modules} {M : Y.Modules} {N : X.Modules} (p : (Scheme.Modules.pullback g₂).obj L ⟶ M)
    (q : (Scheme.Modules.pullback g₁).obj M ⟶ N) : (Scheme.Modules.pullback g).obj L ⟶ N :=
  (Scheme.Modules.pullbackCompCongrIso e L).inv ≫ (Scheme.Modules.pullback g₁).map p ≫ q

/-- A composite of maps out of inverse images is read with equal modules and equal maps. -/
theorem composeMaps_congr {X Y Z : Scheme.{u}} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g : X ⟶ Z}
    (e : g₁ ≫ g₂ = g) {L L' : Z.Modules} {M M' : Y.Modules} {N N' : X.Modules} (hL : L = L')
    (hM : M = M') (hN : N = N') {p : (Scheme.Modules.pullback g₂).obj L ⟶ M}
    {p' : (Scheme.Modules.pullback g₂).obj L' ⟶ M'} (hp : p ≍ p')
    {q : (Scheme.Modules.pullback g₁).obj M ⟶ N} {q' : (Scheme.Modules.pullback g₁).obj M' ⟶ N'}
    (hq : q ≍ q') {r : (Scheme.Modules.pullback g).obj L ⟶ N}
    {r' : (Scheme.Modules.pullback g).obj L' ⟶ N'} (hr : r ≍ r') (h : r = composeMaps e p q) :
    r' = composeMaps e p' q' := by
  subst hL hM hN
  rw [← eq_of_heq hp, ← eq_of_heq hq, ← eq_of_heq hr, h]

/-- A map of points over a composite with the composite map of modules is the composite. -/
theorem eq_comp_of_moduleMap {a b c : Pseudofunctor.Grothendieck (points F H)} (x : a ⟶ b)
    (y : b ⟶ c) (z : a ⟶ c) (hb : z.base = x.base ≫ y.base)
    (e : baseMap y.base ≫ baseMap x.base = baseMap (F := F) (H := H) z.base)
    (h : moduleMap z = composeMaps e (moduleMap x) (moduleMap y)) : z = x ≫ y := by
  have hb' : z.base = (x ≫ y).base := hb
  refine hom_ext_of_moduleMap hb' ?_
  rw [h, moduleMap_comp_of_eq x y (f := (x ≫ y).base) rfl (baseMap_comp x.base y.base) HEq.rfl]
  exact ((Category.assoc _ _ _).symm.trans (eq_whisker
    (eqToHom_pullbackCompCongrIso_inv (congrArg baseMap hb') _ _ _ _) _)).symm

variable {k : Type u} [CommRing k] {G : CommAlgCat.{u} k ⥤ Cᵒᵖ}

variable (F G) in
/-- Composites of maps of points agree in the category of points and in its structure. -/
theorem comp_congr {a a' a'' : Pseudofunctor.Grothendieck (points F G)} {x x' : a ⟶ a'}
    {y y' : a' ⟶ a''} (hx : x = x') (hy : y = y') :
    x ≫ y = @CategoryStruct.comp (Pseudofunctor.Grothendieck (points F G))
      Category.toCategoryStruct a a' a'' x' y' := by
  subst hx hy
  rfl

variable (F G) in
/-- An idempotent map of points over an identity is the identity of the category of points. -/
theorem eq_id_of_comp_self' (hΦ : ∀ R, IsGroupoid ((points F G).obj R))
    {a : Pseudofunctor.Grothendieck (points F G)} {x : a ⟶ a} (hx : x.base = 𝟙 a.base)
    (h : @CategoryStruct.comp (Pseudofunctor.Grothendieck (points F G)) Category.toCategoryStruct
      a a a x x = x) :
    x = @CategoryStruct.id (Pseudofunctor.Grothendieck (points F G)) Category.toCategoryStruct a :=
  eq_id_of_comp_self hΦ x hx h

variable {E : Type (u + 1)} [Category.{u} E] (b : E ⥤ CommAlgCat.{u} k)
  (L : ∀ e, (F.obj (G.obj (b.obj e)).unop).Modules) (hL : ∀ e, Scheme.Modules.IsInvertible (L e))
  (θ : ∀ (e e' : E) (m : e ⟶ e'),
    (Scheme.Modules.pullback (baseMap (F := F) (H := G) (b.map m))).obj (L e) ≅ L e')

/-- The point given by an object of the indexing category. -/
def mapPoint (e : E) : Pseudofunctor.Grothendieck (points F G) :=
  linePointOf (L e) (hL e)

/-- The map of points given by a morphism of the indexing category. -/
def mapArrow {e e' : E} (m : e ⟶ e') : mapPoint b L hL e ⟶ mapPoint b L hL e' :=
  lineArrow (hL e) (hL e') (b.map m) (θ e e' m)

/-- The map of objects under the map of points given by a morphism. -/
theorem mapArrow_base {e e' : E} (m : e ⟶ e') : (mapArrow b L hL θ m).base = b.map m :=
  rfl

variable (hθ : ∀ (e e' e'' : E) (m : e ⟶ e') (n : e' ⟶ e'')
    (w : baseMap (F := F) (H := G) (b.map n) ≫ baseMap (b.map m) = baseMap (b.map (m ≫ n))),
    (θ e e'' (m ≫ n)).hom = (Scheme.Modules.pullbackCompCongrIso w (L e)).inv ≫
      (Scheme.Modules.pullback (baseMap (b.map n))).map (θ e e' m).hom ≫ (θ e' e'' n).hom)

include hθ in
/-- The maps of points given by the morphisms compose. -/
theorem mapArrow_comp {e e' e'' : E} (m : e ⟶ e') (n : e' ⟶ e'') :
    mapArrow b L hL θ (m ≫ n) =
      @CategoryStruct.comp (Pseudofunctor.Grothendieck (points F G)) Category.toCategoryStruct
        (mapPoint b L hL e) (mapPoint b L hL e') (mapPoint b L hL e'')
        (mapArrow b L hL θ m) (mapArrow b L hL θ n) :=
  (eq_comp_of_moduleMap (mapArrow b L hL θ m) (mapArrow b L hL θ n) (mapArrow b L hL θ (m ≫ n))
    (b.map_comp m n) ((baseMap_comp _ _).trans (congrArg baseMap (b.map_comp m n).symm))
    (show (θ e e'' (m ≫ n)).hom = composeMaps _ (θ e e' m).hom (θ e' e'' n).hom from
      hθ e e' e'' m n _)).trans (comp_congr F G rfl rfl)

include hθ in
/-- The map of points given by an identity is the identity. -/
theorem mapArrow_id (hΦ : ∀ R, IsGroupoid ((points F G).obj R)) (e : E) :
    mapArrow b L hL θ (𝟙 e) =
      @CategoryStruct.id (Pseudofunctor.Grothendieck (points F G)) Category.toCategoryStruct
        (mapPoint b L hL e) :=
  eq_id_of_comp_self' F G hΦ ((mapArrow_base b L hL θ (𝟙 e)).trans (b.map_id e))
    ((mapArrow_comp b L hL θ hθ (𝟙 e) (𝟙 e)).symm.trans
      (congrArg (@mapArrow _ _ _ _ _ _ _ _ b L hL θ e e) (Category.id_comp (𝟙 e))))

/-- **A functor to the prestack of line bundles** from the line bundles of the objects and
isomorphisms of inverse images that compose along composites. -/
def linesFunctor (hΦ : ∀ R, IsGroupoid ((points F G).obj R)) :
    E ⥤ Pseudofunctor.Grothendieck (points F G) where
  obj := mapPoint b L hL
  map := @mapArrow _ _ _ _ _ _ _ _ b L hL θ
  map_id := mapArrow_id b L hL θ hθ hΦ
  map_comp := @mapArrow_comp _ _ _ _ _ _ _ _ b L hL θ hθ

end LineBundleTensor

end LanglandsTheory.BunPicard

end
