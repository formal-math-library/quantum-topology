import Canon.Lemmas.HigherCat.DeltaPowerElements

/-!
# The maps between the powers of the nerve of a category of elements

For a functor `G` from pointed finite sets to sets, the isomorphisms between the powers of the
nerve of the category of elements of `G` and the nerves of the categories of elements of the
functors `I ↦ G(⟨m⟩ ∧ cells of I)` are natural in `⟨m⟩`: the map between the powers induced by
a map `f : ⟨m⟩ ⟶ ⟨m'⟩` of `Γ` is the map induced by `G(f ∧ cells of I)`.

## Main results

* `InfinityCat.toPower_deltaPowerMap`: the naturality in `⟨m⟩`.
* `InfinityCat.exists_vertexEquiv_deltaPower`: with no tensor products used, the vertices of the
  `m`-th power are the elements of `G⟨m⟩`, and the maps between the powers are the maps of `G`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open CategoryTheory.Prod

namespace InfinityCat

variable (G : FinPtd.{u} ⥤ Type u) (n : ℕ) {m m' : HigherCat.SegalGamma} (f : m ⟶ m')

/-- The map from the functor `I ↦ G(⟨m⟩ ∧ cells of I)` to the functor
`I ↦ G(⟨m'⟩ ∧ cells of I)` induced by a map `f : ⟨m⟩ ⟶ ⟨m'⟩` of `Γ`. -/
def powerFunctorMap : powerFunctor G n (FinPtd.ofGamma.{u}.obj m) ⟶
    powerFunctor G n (FinPtd.ofGamma.{u}.obj m') :=
  Functor.whiskerRight (Functor.whiskerLeft (DeltaN.cut.{u} n)
    ((Functor.curry.obj FinPtd.smash.{u}).map (FinPtd.ofGamma.{u}.map f))) G

/-- The family of the images of an element of `G(⟨m⟩ ∧ cells of I)`, restricted to the pointed
finite sets under `⟨m'⟩`, is the family of the images of its image in
`G(⟨m'⟩ ∧ cells of I)`. -/
theorem whiskerRight_powerEvalMap :
    (gammaUnder.{u}.map f.op ▷
        nerve (powerFunctor G n (FinPtd.ofGamma.{u}.obj m)).Elements) ≫ powerEvalMap G n m =
      (gammaUnder.{u}.obj (op m') ◁ nerveMap (NatTrans.mapElements (powerFunctorMap G n f))) ≫
        powerEvalMap G n m' := by
  refine elements_hom_ext G ?_ fun w => ?_
  · change (_ ≫ powerEvalMap G n m) ≫ elementsProj G = (_ ≫ powerEvalMap G n m') ≫ elementsProj G
    rw [Category.assoc, Category.assoc, powerEvalMap_comp, powerEvalMap_comp,
      ← whisker_exchange_assoc, gammaUnder_map_whiskerRight_gammaBase,
      ← MonoidalCategory.whiskerLeft_comp_assoc]
    rfl
  · refine ComposableArrows.ext₀ ?_
    obtain ⟨σ, τ⟩ := w
    change (⟨FinPtd.smash.obj ((σ.obj 0).right, (DeltaN.cut.{u} n).obj (τ.obj 0).1),
        G.map (FinPtd.smash.map ((FinPtd.ofGamma.{u}.map f ≫ (σ.obj 0).hom) ×ₘ
          𝟙 ((DeltaN.cut.{u} n).obj (τ.obj 0).1))) (τ.obj 0).2⟩ : G.Elements) =
      ⟨FinPtd.smash.obj ((σ.obj 0).right, (DeltaN.cut.{u} n).obj (τ.obj 0).1),
        G.map (FinPtd.smash.map ((σ.obj 0).hom ×ₘ 𝟙 ((DeltaN.cut.{u} n).obj (τ.obj 0).1)))
          (G.map (FinPtd.smash.map (FinPtd.ofGamma.{u}.map f ×ₘ
            𝟙 ((DeltaN.cut.{u} n).obj (τ.obj 0).1))) (τ.obj 0).2)⟩
    refine congrArg (Sigma.mk _) ?_
    rw [← Functor.map_comp_apply, ← FinPtd.smash.map_comp, prod_comp, Category.comp_id]

/-- The isomorphisms between the powers and the nerves of the categories of elements are
natural in `⟨m⟩`: the map between the powers induced by `f : ⟨m⟩ ⟶ ⟨m'⟩` corresponds to the
map induced by `G(f ∧ cells of I)`. -/
theorem toPower_deltaPowerMap :
    toPower G n m ≫ deltaPowerMap (elementsProj G) n f =
      nerveMap (NatTrans.mapElements (powerFunctorMap G n f)) ≫ toPower G n m' := by
  rw [← cancel_mono (deltaPower (elementsProj G) n m').ι, Category.assoc, deltaPowerMap_ι,
    ← Category.assoc, toPower_ι, Category.assoc, toPower_ι]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, whiskerRight_fst, toPowerAmbient, lift_fst_assoc, toPowerAmbient,
      Category.assoc, lift_fst, MonoidalClosed.curry_pre_app,
      ← MonoidalClosed.curry_natural_left, whiskerRight_powerEvalMap]
  · rw [Category.assoc, whiskerRight_snd, toPowerAmbient, lift_snd, toPowerAmbient,
      Category.assoc, lift_snd]
    rfl

/-! ### With no tensor products used: the vertices of the powers -/

section Vertices

variable (m)

/-- The object of the opposite of `Δ⁰`. -/
def DeltaN.zeroPt : (DeltaN.{u} 0)ᵒᵖ :=
  op (DeltaN.of fun k => k.elim0)

/-- The pointed finite set of the cells of the object of `Δ⁰` is `{*, 1}`: there is one
cell. -/
theorem DeltaN.cut_zeroPt : (DeltaN.cut.{u} 0).obj DeltaN.zeroPt = FinPtd.of 1 :=
  ULift.ext _ _ (show ∏ k : Fin 0, ((DeltaN.zeroPt.{u}).unop.shape k).len = 1 from
    Fin.prod_univ_zero _)

/-- The smash product with a pointed finite set equal to `{*, 1}`, on the right, is isomorphic
to the identity functor of the category of pointed finite sets. -/
def FinPtd.smashIsoOfEq (c : FinPtd.{u}) (hc : c = FinPtd.of 1) :
    Prod.sectL FinPtd.{u} c ⋙ FinPtd.smash ≅ 𝟭 FinPtd.{u} := by
  subst hc
  exact FinPtd.smashOneIso

/-- The elements of `G(⟨m⟩ ∧ cells of the object of Δ⁰)` are the elements of `G⟨m⟩`. -/
def powerObjEquiv :
    (powerFunctor G 0 (FinPtd.ofGamma.{u}.obj m)).obj DeltaN.zeroPt ≃
      G.obj (FinPtd.ofGamma.{u}.obj m) :=
  ((Functor.isoWhiskerRight (FinPtd.smashIsoOfEq _ DeltaN.cut_zeroPt.{u}) G).app
    (FinPtd.ofGamma.{u}.obj m)).toEquiv

variable {m} in
/-- The identification of the elements of `G(⟨m⟩ ∧ cells of the object of Δ⁰)` with those of
`G⟨m⟩` is natural in `⟨m⟩`. -/
theorem powerObjEquiv_map (x : (powerFunctor G 0 (FinPtd.ofGamma.{u}.obj m)).obj DeltaN.zeroPt) :
    powerObjEquiv G m' ((powerFunctorMap G 0 f).app DeltaN.zeroPt x) =
      G.map (FinPtd.ofGamma.{u}.map f) (powerObjEquiv G m x) :=
  NatTrans.naturality_apply
    (Functor.isoWhiskerRight (FinPtd.smashIsoOfEq _ DeltaN.cut_zeroPt.{u}) G).hom
    (FinPtd.ofGamma.{u}.map f) x

/-- The vertex of the `m`-th power, with no tensor products used, given by an element of
`G(⟨m⟩ ∧ cells of the object of Δ⁰)`: the family of its images. -/
noncomputable def powerVertex
    (x : (powerFunctor G 0 (FinPtd.ofGamma.{u}.obj m)).obj DeltaN.zeroPt) :
    (deltaPower (elementsProj G) 0 m : SSet.{u}) _⦋0⦌ :=
  (toPower G 0 m).app _ (nerveEquiv.symm ⟨DeltaN.zeroPt, x⟩)

/-- With no tensor products used, every vertex of the `m`-th power is the family of the images
of exactly one element of `G(⟨m⟩ ∧ cells of the object of Δ⁰)`. -/
theorem powerVertex_bijective : Function.Bijective (powerVertex G m) := by
  have h1 : Function.Bijective ((toPower G 0 m).app (op ⦋0⦌)) :=
    (isIso_iff_bijective _).1 (inferInstanceAs (IsIso ((deltaPowerElementsIso G 0 m).inv.app _)))
  have h2 : Function.Bijective
      fun x : (powerFunctor G 0 (FinPtd.ofGamma.{u}.obj m)).obj DeltaN.zeroPt =>
        (⟨DeltaN.zeroPt, x⟩ : (powerFunctor G 0 (FinPtd.ofGamma.{u}.obj m)).Elements) := by
    refine ⟨fun x y h => eq_of_heq (Sigma.mk.inj h).2, ?_⟩
    rintro ⟨I, y⟩
    obtain rfl : I = DeltaN.zeroPt :=
      Opposite.unop_injective (ULift.ext _ _ (funext fun k => k.elim0))
    exact ⟨y, rfl⟩
  exact h1.comp (nerveEquiv.symm.bijective.comp h2)

variable {m} in
/-- The map between the powers induced by `f : ⟨m⟩ ⟶ ⟨m'⟩` sends the family of the images of
an element to the family of the images of its image. -/
theorem deltaPowerMap_app_powerVertex
    (x : (powerFunctor G 0 (FinPtd.ofGamma.{u}.obj m)).obj DeltaN.zeroPt) :
    (deltaPowerMap (elementsProj G) 0 f).app _ (powerVertex G m x) =
      powerVertex G m' ((powerFunctorMap G 0 f).app DeltaN.zeroPt x) :=
  congrArg (fun φ : nerve (powerFunctor G 0 (FinPtd.ofGamma.{u}.obj m)).Elements ⟶
      (deltaPower (elementsProj G) 0 m' : SSet.{u}) =>
    φ.app (op ⦋0⦌) (nerveEquiv.symm ⟨DeltaN.zeroPt, x⟩)) (toPower_deltaPowerMap G 0 f)

/-- With no tensor products used, the vertices of the `m`-th power of the nerve of the category
of elements of `G` are the elements of `G⟨m⟩`, and the map between the powers induced by a map
`f` of `Γ` is the map `G(f)`. -/
theorem exists_vertexEquiv_deltaPower :
    ∃ e : ∀ m : HigherCat.SegalGamma,
        ((deltaPower (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) 0 m :
          SSet.{u}) _⦋0⦌) ≃ G.obj (FinPtd.ofGamma.{u}.obj m),
      ∀ (m m' : HigherCat.SegalGamma) (f : m ⟶ m')
        (z : (deltaPower (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) 0 m :
          SSet.{u}) _⦋0⦌),
        e m' ((deltaPowerMap (V := nerve G.Elements) (nerveMap (CategoryOfElements.π G)) 0
          f).app _ z) = G.map (FinPtd.ofGamma.{u}.map f) (e m z) := by
  refine ⟨fun m => (Equiv.ofBijective _ (powerVertex_bijective G m)).symm.trans
    (powerObjEquiv G m), fun m m' f z => ?_⟩
  obtain ⟨x, rfl⟩ := (powerVertex_bijective G m).2 z
  have h1 : (Equiv.ofBijective _ (powerVertex_bijective G m)).symm (powerVertex G m x) = x :=
    (Equiv.ofBijective _ (powerVertex_bijective G m)).symm_apply_apply x
  have h2 : (Equiv.ofBijective _ (powerVertex_bijective G m')).symm
      (powerVertex G m' ((powerFunctorMap G 0 f).app DeltaN.zeroPt x)) =
      (powerFunctorMap G 0 f).app DeltaN.zeroPt x :=
    (Equiv.ofBijective _ (powerVertex_bijective G m')).symm_apply_apply _
  change powerObjEquiv G m' ((Equiv.ofBijective _ (powerVertex_bijective G m')).symm
      ((deltaPowerMap (elementsProj G) 0 f).app _ (powerVertex G m x))) =
    G.map (FinPtd.ofGamma.{u}.map f) (powerObjEquiv G m
      ((Equiv.ofBijective _ (powerVertex_bijective G m)).symm (powerVertex G m x)))
  rw [deltaPowerMap_app_powerVertex, h1, h2, powerObjEquiv_map]

end Vertices

end InfinityCat
