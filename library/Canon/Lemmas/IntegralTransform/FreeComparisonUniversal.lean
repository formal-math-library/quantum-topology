import Canon.Lemmas.IntegralTransform.FreeComparison
import Canon.Lemmas.InfinityCat.TwoCellComponents

/-!
# The mate of a forgetful square at one object

The mate of an invertible square of right adjoints is invertible at an object `x` exactly when
the unit of the first adjunction followed by the square is a universal morphism of homotopy
categories from `x` to the second forgetful functor.  So the comparison of free
functors is checked by one bijection of morphisms of derived categories.

## Main results

* `InfinityCat.TwoCells.app_mateEquiv_symm`: the transpose of the mate at `x`.
* `InfinityCat.TwoCells.isIso_whiskerLeft_pointMap_mate_of_bijective`: the test.
* `InfinityCat.TwoCells.isEquivalence_of_forgetful_of_universal`: the comparison with this test at
  a detecting family.
-/

universe u

open CategoryTheory

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatFreeUniversal (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

variable {C D E : SSet.QCat.{u}} {l : D ⟶ E} {f : C ⟶ D} {p : D ⟶ C} {f' : C ⟶ E}
  {p' : E ⟶ C} (adj₁ : Bicategory.Adjunction f p) (adj₂ : Bicategory.Adjunction f' p')

/-- The chase behind the transpose of a mate. -/
private theorem transpose_chase {U V W : Type*} [Category U] [Category V] [Category W] (P : W ⥤ U)
    (L : V ⥤ W) {a b : U} {c c' : W} {e e' : V} {η : a ⟶ b} {η' : b ⟶ P.obj c'}
    {η₀ : a ⟶ P.obj c} {F' : c ⟶ c'} {α : c ⟶ L.obj e} {α' : c' ⟶ L.obj e'} {F : e ⟶ e'}
    {ε : e' ⟶ e} (n₂ : η ≫ η' = η₀ ≫ P.map F') (n : F' ≫ α' = α ≫ L.map F) (t : F ≫ ε = 𝟙 e) :
    η ≫ η' ≫ P.map α' ≫ P.map (L.map ε) = η₀ ≫ P.map α := by
  rw [reassoc_of% n₂, ← P.map_comp_assoc, n, ← P.map_comp, Category.assoc, ← L.map_comp, t,
    L.map_id, Category.comp_id]

open SSet.Truncated.HomotopyCategory in
/-- The transpose of the mate of `γ` at `x` is the unit followed by `γ` at the free object. -/
theorem app_mateEquiv_symm (γ : p ≫ 𝟙 C ⟶ l ≫ p') (x : C.obj _⦋0⦌) :
    (toHo.map adj₁.unit).app (mk x) ≫ (toHo.map γ).app (mk (f.hom.app _ x)) =
      (toHo.map adj₂.unit).app (mk x) ≫ (HoCat.functor p').map
        ((toHo.map ((Bicategory.mateEquiv adj₁ adj₂).symm γ)).app (mk x)) := by
  obtain ⟨α, rfl⟩ := (Bicategory.mateEquiv adj₁ adj₂).surjective γ
  rw [Equiv.symm_apply_apply]
  have e := toHo_mateEquiv_app adj₁ adj₂ α (f.hom.app _ x)
  have n₂ := (toHo.map adj₂.unit).naturality ((toHo.map adj₁.unit).app (mk x))
  have n := (toHo.map α).naturality ((toHo.map adj₁.unit).app (mk x))
  have t := (homotopyAdjunction adj₁).left_triangle_components (mk x)
  refine (congrArg (_ ≫ ·) e).trans (transpose_chase (HoCat.functor p') (HoCat.functor l)
    (((congrArg (· ≫ _) (functor_id_map _).symm).trans n₂).trans
      (congrArg (_ ≫ ·) (functor_comp_map f' p' _)))
    (((congrArg (· ≫ _) ((congrArg (HoCat.functor f').map (functor_id_map _)).symm.trans
      (functor_comp_map (𝟙 C) f' _).symm)).trans n).trans
      (congrArg (_ ≫ ·) (functor_comp_map f l _))) t)

open SSet.Truncated.HomotopyCategory in
/-- **The test at one object.**  If the unit at `x` followed by the square induces bijections
of morphisms of homotopy categories out of `l (f x)`, the mate is invertible at `x`. -/
theorem isIso_whiskerLeft_pointMap_mate_of_bijective (γ : p ≫ 𝟙 C ⟶ l ≫ p') (x : C.obj _⦋0⦌)
    (h : ∀ z, Function.Bijective fun m : (HoCat.functor (f ≫ l)).obj (mk x) ⟶ mk z =>
      (toHo.map adj₁.unit).app (mk x) ≫ (toHo.map γ).app (mk (f.hom.app _ x)) ≫
        (HoCat.functor p').map m) :
    IsIso (Bicategory.whiskerLeft (pointMap x) ((Bicategory.mateEquiv adj₁ adj₂).symm γ)) := by
  refine (isIso_iff_forall_app _).2 fun q => ?_
  let α := (toHo.map ((Bicategory.mateEquiv adj₁ adj₂).symm γ)).app (mk x)
  suffices hα : ∀ x', x' = x → IsIso
      ((toHo.map ((Bicategory.mateEquiv adj₁ adj₂).symm γ)).app (mk x')) from
    (Iff.of_eq (congrArg (fun m => IsIso m)
      (toHo_whiskerLeft_app (pointMap x) ((Bicategory.mateEquiv adj₁ adj₂).symm γ) q))).mpr
      (hα _ (by simp [pointMap]))
  intro x' hx'
  subst x'
  have hb : ∀ z : E.obj _⦋0⦌, Function.Bijective
      fun m : _ ⟶ SSet.Truncated.HomotopyCategory.mk z => α ≫ m := fun z => by
    refine (Function.Bijective.of_comp_iff'
      ((homotopyAdjunction adj₂).homEquiv (mk _) (SSet.Truncated.HomotopyCategory.mk z)).bijective _).1 ?_
    refine (Eq.mpr (congrArg Function.Bijective ?_) (h z))
    funext m
    refine (homotopyAdjunction_homEquiv adj₂ x z (α ≫ m)).trans ?_
    refine (congrArg (_ ≫ ·) ((HoCat.functor p').map_comp α m)).trans ?_
    refine ((Category.assoc _ _ _).symm.trans ?_).trans (Category.assoc _ _ _)
    exact congrArg (· ≫ _) (app_mateEquiv_symm adj₁ adj₂ γ x).symm
  refine isIso_of_coyoneda_map_bijective α fun Z => ?_
  obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
  exact hb z

variable {r : E ⟶ D} (adj : Bicategory.Adjunction l r)

include adj adj₂ in
open SSet.Truncated.HomotopyCategory in
/-- **Comparison from universal morphisms.**  A left adjoint `l` that commutes by `γ` with
conservative right adjoints is an equivalence when, at objects `x` of the base whose maps detect
isomorphisms of the homotopy category, the unit followed by `γ` induces bijections of morphisms of
homotopy categories out of `l (f x)`. -/
theorem isEquivalence_of_forgetful_of_universal (γ : p ≫ 𝟙 C ⟶ l ≫ p') [IsIso γ]
    (G : Set (C.obj _⦋0⦌))
    (hG : ∀ ⦃a b : ((truncation 2).obj C.obj).HomotopyCategory⦄ (e : a ⟶ b),
      (∀ x ∈ G, Function.Bijective
        fun s : SSet.Truncated.HomotopyCategory.mk x ⟶ a => s ≫ e) → IsIso e)
    (hp : ∀ ⦃x y : D.obj _⦋0⦌⦄ (s : Edge x y),
      IsInvertibleEdge (s.map p.hom) → IsInvertibleEdge s)
    (hp' : ∀ ⦃x y : E.obj _⦋0⦌⦄ (s : Edge x y),
      IsInvertibleEdge (s.map p'.hom) → IsInvertibleEdge s)
    (h : ∀ x ∈ G, ∀ z, Function.Bijective fun m : (HoCat.functor (f ≫ l)).obj (mk x) ⟶ mk z =>
      (toHo.map adj₁.unit).app (mk x) ≫ (toHo.map γ).app (mk (f.hom.app _ x)) ≫
        (HoCat.functor p').map m) :
    IsEquivalence l.hom :=
  isEquivalence_of_forgetful adj adj₁ adj₂ γ G hG hp hp'
    fun x hx => isIso_whiskerLeft_pointMap_mate_of_bijective adj₁ adj₂ γ x (h x hx)

end InfinityCat.TwoCells
