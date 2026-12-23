import Canon.Lemmas.InfinityCat.NerveLiftComponents
import Canon.Lemmas.LanglandsSpectral.LS.Closed.SemilinearModules
import Canon.Lemmas.LanglandsSpectral.LS.Closed.StepCylinder
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.ArrowCylinders
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.Chart.DeformationCategory
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.DeloopedModules
import Mathlib.CategoryTheory.FiberedCategory.HomLift

/-!
# The cylinder of a map of augmented diagrams at a vertex

At an object of the shape the cylinder of a map of augmented diagrams is the cylinder of the map
of arrows given by the component, and a map of arrows followed by a functor is that of any square
over which it lies.  So a map of deformations over a semilinear map of modules gives the cylinder
of the squares of square-zero extensions at the apex.

## Main results

* `LanglandsSpectral.square_stepCylinder`
* `LanglandsSpectral.nerveArrowCylinder_isHomLift`
* `LanglandsSpectral.stepCylinder_of_isHomLift`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat DerivedGeometry

noncomputable section

namespace LanglandsSpectral

variable {C : Type (u + 1)} [Category.{u} C]

/-- **The cylinder at a vertex**: the square of the component over the map of bases. -/
theorem square_stepCylinder {J : Type} [SmallCategory J] {F G : J ⥤ C} {c d : C} (φ : F ⟶ G)
    (f : c ⟶ d) (a : F ⟶ (Functor.const J).obj c) (b : G ⟶ (Functor.const J).obj d)
    (h : φ ≫ b = a ≫ (Functor.const J).map f) (j : J) :
    lift (snd (Δ[1] : SSet.{u + 1}) Δ[1]) (lift (fst _ _)
        (SSet.const (ComposableArrows.mk₀ (AsSmall.up.obj j)))) ≫ stepCylinder φ f a b h =
      (β_ _ _).hom ≫ nerveArrowCylinder.{u + 1, u} (InfinityCat.arrowMap
        (Arrow.homMk (φ.app j) f (NatTrans.congr_app h j) :
          Arrow.mk (a.app j) ⟶ Arrow.mk (b.app j))) := by
  let v : (nerve (AsSmall.{u + 1} J) : SSet.{u + 1}) _⦋0⦌ :=
    ComposableArrows.mk₀ (AsSmall.up.obj j)
  let N := nerveSquare (smallHom φ) (smallHom ((Functor.const J).map f)) (smallHom a) (smallHom b)
    (smallHom_square φ f a b h) ≫ nerveOfAsSmall C
  let w : (Δ[1] : SSet.{u + 1}) ⟶ nerve (AsSmall.{u + 1} J) ⊗ Δ[1] :=
    lift (SSet.const v) (𝟙 _)
  have e : lift (snd (Δ[1] : SSet.{u + 1}) Δ[1]) (lift (fst _ _) (SSet.const v)) ≫
      stepCylinder φ f a b h = (β_ _ _).hom ≫ w ▷ Δ[1] ≫ N := by
    rw [stepCylinder, ← Category.assoc, ← Category.assoc (β_ _ _).hom]
    refine congrArg (· ≫ N) ?_
    ext n x <;> rfl
  refine e.trans (congrArg ((β_ _ _).hom ≫ ·) (cylinder_hom_ext ?_ ?_ fun z => ?_))
  · rw [ι₀_comp_assoc, ι₀_nerveSquare_assoc, ι₀_nerveArrowCylinder, arrowMap_nerveMap]
    exact vertex_nerveHomotopy_smallHom φ j
  · rw [ι₁_comp_assoc, ι₁_nerveSquare_assoc, ι₁_nerveArrowCylinder, arrowMap_nerveMap]
    exact vertex_nerveHomotopy_smallHom ((Functor.const J).map f) j
  · rw [arrowCylinder_component, ← component_eq_app_σ]
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective z
    have key : ∀ (i : Fin 2) (x : Arrow C) (θ : (nerve (AsSmall.{u + 1} J) : SSet.{u + 1}) ⊗
        Δ[1] ⟶ nerve C),
        lift (𝟙 (nerve (AsSmall.{u + 1} J) : SSet.{u + 1}))
          (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ▷ Δ[1] ≫ N = θ →
        lift (SSet.const v) (𝟙 _) ≫ θ = SSet.yonedaEquiv.symm (nerve.edgeMk x.hom).edge →
        (InfinityCat.arrowMap (Arrow.homMk (φ.app j) f (NatTrans.congr_app h j) :
          Arrow.mk (a.app j) ⟶ Arrow.mk (b.app j))).app (op ⦋0⦌)
            (SSet.stdSimplex.obj₀Equiv.symm i) = nerveEquiv.symm x →
        SSet.yonedaEquiv (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))
          (𝟙 (Δ[1] : SSet.{u + 1})) ≫ w ▷ Δ[1] ≫ N) =
          ComposableArrows.mk₁ (nerveEquiv ((InfinityCat.arrowMap
            (Arrow.homMk (φ.app j) f (NatTrans.congr_app h j) :
              Arrow.mk (a.app j) ⟶ Arrow.mk (b.app j))).app (op ⦋0⦌)
            (SSet.stdSimplex.obj₀Equiv.symm i))).hom := by
      intro i x θ hθ hx hi
      have hw : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
          w ▷ Δ[1] ≫ N = lift (SSet.const v) (𝟙 _) ≫ θ := by
        rw [← hθ, ← Category.assoc, ← Category.assoc (lift (SSet.const v) _)]
        refine congrArg (· ≫ N) ?_
        ext n x <;> rfl
      rw [hw, hx, hi, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    revert i
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · exact key 0 (Arrow.mk (a.app j)) _
        ((Category.assoc _ _ _).symm.trans (zero_nerveSquare _ _ _ _ _ =≫ nerveOfAsSmall C))
        (vertex_nerveHomotopy_smallHom a j) (InfinityCat.arrowMap_app_zero _)
    · exact key 1 (Arrow.mk (b.app j)) _
        ((Category.assoc _ _ _).symm.trans (one_nerveSquare _ _ _ _ _ =≫ nerveOfAsSmall C))
        (vertex_nerveHomotopy_smallHom b j) (InfinityCat.arrowMap_app_one _)

variable {B D : Type (u + 1)} [Category.{u} B] [Category.{u} D]

/-- **A map of arrows followed by functors is that of the square it lies over.** -/
theorem nerveArrowCylinder_isHomLift (r : B ⥤ D) (Φ : D ⥤ C) {c c' A A' : B} {a : c ⟶ A}
    {a' : c' ⟶ A'} {t : c ⟶ c'} {m : A ⟶ A'} (w : t ≫ a' = a ≫ m) {R R' S S' : D}
    {a₀ : R ⟶ S} {a₀' : R' ⟶ S'} {t₀ : R ⟶ R'} {m₀ : S ⟶ S'} (ha : r.IsHomLift a₀ a)
    (ha' : r.IsHomLift a₀' a') (ht : r.IsHomLift t₀ t) (hm : r.IsHomLift m₀ m)
    (w₀ : t₀ ≫ a₀' = a₀ ≫ m₀) :
    nerveArrowCylinder.{u + 1, u}
        (InfinityCat.arrowMap (Arrow.homMk t m w : Arrow.mk a ⟶ Arrow.mk a')) ≫
        nerveMap (r ⋙ Φ) =
      nerveArrowCylinder.{u + 1, u} (InfinityCat.arrowMap
        (Arrow.homMk (Φ.map t₀) (Φ.map m₀)
            ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map w₀).trans (Φ.map_comp _ _))) :
          Arrow.mk (Φ.map a₀) ⟶ Arrow.mk (Φ.map a₀'))) := by
  obtain rfl := IsHomLift.domain_eq r a₀ a
  obtain rfl := IsHomLift.codomain_eq r a₀ a
  obtain rfl := IsHomLift.domain_eq r a₀' a'
  obtain rfl := IsHomLift.codomain_eq r a₀' a'
  obtain rfl := IsHomLift.eq_of_isHomLift r a₀ a
  obtain rfl := IsHomLift.eq_of_isHomLift r a₀' a'
  obtain rfl := IsHomLift.eq_of_isHomLift r t₀ t
  obtain rfl := IsHomLift.eq_of_isHomLift r m₀ m
  rw [nerveArrowCylinder_comp]
  exact congrArg nerveArrowCylinder (InfinityCat.arrowMap_nerveMap _ _)

/-- Maps of arrows with the same components between equal arrows give equal families. -/
theorem arrowMap_arrow_congr {a b a' b' : Arrow C} {σ : a ⟶ b} {τ : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (hl : HEq σ.left τ.left) (hr : HEq σ.right τ.right) :
    InfinityCat.arrowMap σ = InfinityCat.arrowMap τ := by
  subst ha hb
  rw [Arrow.hom_ext σ τ (eq_of_heq hl) (eq_of_heq hr)]

attribute [local instance] rightModule isCentralScalar_rightModule squareZeroAlgebra

variable {k : Type u} [CommRing k] {T K : CommAlgCat.{u} k} {γ : T ⟶ K} {B : Type (u + 1)}
  [Category.{u} B] (r : B ⥤ CommAlgCat.{u} k) {V : ModuleCat.{u} T} {V' : ModuleCat.{u} K}

/-- **A map of deformations over a semilinear map gives the cylinder at the apex.** -/
theorem stepCylinder_of_isHomLift (f : V ⟶ (scalarsAlong γ).obj V')
    {φ : (moduleSquares T).flip.obj ((Functor.const _).obj V) ⋙
          (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule T) ⟶
        (moduleSquares K).flip.obj ((Functor.const _).obj V') ⋙
          (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj (squareZeroOfModule K)}
    (hφ : ∀ d (x : TrivSqZeroExt T V),
      ((φ.app WithInitial.star).app d).hom x = (γ.hom x.fst, f.hom x.snd))
    (h : φ ≫ diagramAugmentation _ = diagramAugmentation _ ≫
      (Functor.const _).map ((Functor.const SimplexCategoryᵒᵖ).map γ))
    {c c' A A' : B} {a : c ⟶ A} {a' : c' ⟶ A'} {t : c ⟶ c'} {m : A ⟶ A'} (w : t ≫ a' = a ≫ m)
    (ha : r.IsHomLift ((squareZeroFst T).app V) a)
    (ha' : r.IsHomLift ((squareZeroFst K).app V') a')
    (ht : r.IsHomLift (semilinearExtension f) t) (hm : r.IsHomLift γ m) :
    lift (snd (Δ[1] : SSet.{u + 1}) Δ[1]) (lift (fst _ _) (SSet.const (ComposableArrows.mk₀
        (AsSmall.up.obj (WithInitial.star : WithInitial WalkingCospan))))) ≫
      stepCylinder φ ((Functor.const SimplexCategoryᵒᵖ).map γ) (diagramAugmentation _)
        (diagramAugmentation _) h =
      (β_ _ _).hom ≫ nerveArrowCylinder.{u + 1, u}
        (InfinityCat.arrowMap (Arrow.homMk t m w : Arrow.mk a ⟶ Arrow.mk a')) ≫
          nerveMap (r ⋙ Functor.const SimplexCategoryᵒᵖ) := by
  rw [square_stepCylinder, nerveArrowCylinder_isHomLift r _ w ha ha' ht hm
    (CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl))]
  have hV : ∀ (R : CommAlgCat.{u} k) (W : ModuleCat.{u} R),
      ((Functor.const SimplexCategoryᵒᵖ).obj W ⋙ squareZeroOfModule R) =
        (Functor.const SimplexCategoryᵒᵖ).obj ((squareZeroOfModule R).obj W) := fun R W =>
    CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => by simp
  have hE : ∀ (R : CommAlgCat.{u} k) (W : ModuleCat.{u} R),
      Arrow.mk ((simplicialAugmentation R).app ((Functor.const _).obj W)) =
        Arrow.mk ((Functor.const SimplexCategoryᵒᵖ).map ((squareZeroFst R).app W)) := fun R W =>
    Arrow.ext (hV R W) rfl (eq_of_heq (HEq.trans
      (ObjectDeformation.natTrans_heq (hV R W) rfl fun _ => HEq.rfl)
      ((heq_of_eq (Category.comp_id _).symm).trans (eqToHom_comp_heq _ _).symm)))
  refine congrArg ((β_ _ _).hom ≫ ·) (congrArg nerveArrowCylinder
    (arrowMap_arrow_congr (hE T V) (hE K V') ?_ HEq.rfl))
  refine ObjectDeformation.natTrans_heq (hV T V) (hV K V') fun d => heq_of_eq ?_
  exact CommAlgCat.hom_ext (AlgHom.ext fun x => hφ d x)

end LanglandsSpectral

end
