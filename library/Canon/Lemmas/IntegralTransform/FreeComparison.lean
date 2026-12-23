import Canon.Lemmas.IntegralTransform.MonadicComparison
import Canon.Lemmas.InfinityCat.TwoCellComponents
import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Equivalences from forgetful functors through the mate at a detecting family

A left adjoint `l` commuting with conservative right adjoints `p` and `p'` to a common base by an
invertible square `γ` is an equivalence as soon as the mate of `γ`, the comparison of the free
functor of the target with `l` of the free functor of the source, is invertible.  As its source
and target are left adjoints, it is invertible once it is so at a family of objects whose maps
detect invertibility in the homotopy category of the base.  No colimits are needed.  For the
Fourier transform of D-modules on an abelian variety these objects are the shifts of direct
images of structure sheaves of affine opens.

## Main results

* `CategoryTheory.Adjunction.isIso_of_detects`: a map of left adjoints invertible at a detecting
  family is invertible.
* `InfinityCat.TwoCells.isIso_of_detects`: the same for adjunctions of quasicategories.
* `InfinityCat.TwoCells.isEquivalence_of_forgetful_square`: equivalence from the forgetful square
  with invertible mate.
* `InfinityCat.TwoCells.isEquivalence_of_forgetful`: with the mate tested at a detecting family.
-/

universe v₁ v₂ u₁ u₂ u

open CategoryTheory

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F F' : C ⥤ D}
  {R R' : D ⥤ C}

/-- A map of left adjoints is invertible once it is so at objects whose maps detect
isomorphisms. -/
theorem isIso_of_detects (adj : F ⊣ R) (adj' : F' ⊣ R') (m : F ⟶ F') (G : Set C)
    (hG : ∀ ⦃a b : C⦄ (e : a ⟶ b),
      (∀ x ∈ G, Function.Bijective fun s : x ⟶ a => s ≫ e) → IsIso e)
    (hm : ∀ x ∈ G, IsIso (m.app x)) : IsIso m := by
  suffices IsIso (conjugateEquiv adj' adj m) from conjugateEquiv_of_iso adj' adj m
  have (z : D) : IsIso ((conjugateEquiv adj' adj m).app z) := hG _ fun x hx => by
    have := hm x hx
    refine Eq.mp (congrArg Function.Bijective (funext fun s => ?_))
      ((adj.homEquiv x z).bijective.comp
        ((asIso (m.app x)).symm.homFromEquiv.bijective.comp (adj'.homEquiv x z).symm.bijective))
    simp [conjugateEquiv_apply_app, homEquiv_unit, homEquiv_counit, ← Functor.map_comp,
      ← unit_naturality_assoc]
  exact NatIso.isIso_of_isIso_app _

end CategoryTheory.Adjunction

open SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.TwoCells

/-- The hom-categories of the bicategory of quasicategories. -/
local instance homCategoryQCatFreeComparison (a b : SSet.QCat.{u}) : Category (a ⟶ b) :=
  Bicategory.homCategory a b

/-- A 2-cell of left adjoints is invertible once it is so at objects whose maps detect
isomorphisms of the homotopy category. -/
theorem isIso_of_detects {C D : SSet.QCat.{u}} {f g : C ⟶ D} {φ ψ : D ⟶ C}
    (adj : Bicategory.Adjunction f φ) (adj' : Bicategory.Adjunction g ψ) (m : f ⟶ g)
    (G : Set (C.obj _⦋0⦌))
    (hG : ∀ ⦃a b : ((truncation 2).obj C.obj).HomotopyCategory⦄ (e : a ⟶ b),
      (∀ x ∈ G, Function.Bijective
        fun s : SSet.Truncated.HomotopyCategory.mk x ⟶ a => s ≫ e) → IsIso e)
    (hm : ∀ x ∈ G, IsIso (Bicategory.whiskerLeft (pointMap x) m)) : IsIso m := by
  have : IsIso (toHo.map m) := (homotopyAdjunction adj).isIso_of_detects (homotopyAdjunction adj')
    (toHo.map m) (SSet.Truncated.HomotopyCategory.mk '' G)
    (fun a b e h => hG e fun x hx => h _ ⟨x, hx, rfl⟩) (by
      rintro _ ⟨x, hx, rfl⟩
      have e := (isIso_iff_forall_app _).1 (hm x hx) (stdSimplex.const 0 0 (.op ⦋0⦌))
      have key : ∀ x', x' = x → IsIso ((toHo.map m).app (SSet.Truncated.HomotopyCategory.mk x')) →
          IsIso ((toHo.map m).app (SSet.Truncated.HomotopyCategory.mk x)) := by
        rintro _ rfl h
        exact h
      refine key _ ?_ ((Iff.of_eq (congrArg (fun s => IsIso s)
        (toHo_whiskerLeft_app (pointMap x) m _))).1 e)
      simp [pointMap, SSet.const]
      rfl)
  exact (isIso_iff_forall_app m).2 fun k => inferInstance

variable {C D E : SSet.QCat.{u}} {l : D ⟶ E} {r : E ⟶ D} (adj : Bicategory.Adjunction l r)
  {f : C ⟶ D} {p : D ⟶ C} {f' : C ⟶ E} {p' : E ⟶ C}
  (adj₁ : Bicategory.Adjunction f p) (adj₂ : Bicategory.Adjunction f' p')

include adj in
/-- **Comparison from an invertible forgetful square with invertible mate.**  A left adjoint that
commutes with conservative right adjoints to a common base, and with their left adjoints, is an
equivalence. -/
theorem isEquivalence_of_forgetful_square (α : 𝟙 C ≫ f' ⟶ f ≫ l) [IsIso α]
    [IsIso (Bicategory.mateEquiv adj₁ adj₂ α)]
    (hp : ∀ ⦃x y : D.obj _⦋0⦌⦄ (s : Edge x y),
      IsInvertibleEdge (s.map p.hom) → IsInvertibleEdge s)
    (hp' : ∀ ⦃x y : E.obj _⦋0⦌⦄ (s : Edge x y),
      IsInvertibleEdge (s.map p'.hom) → IsInvertibleEdge s) : IsEquivalence l.hom := by
  have : IsIso adj.unit := isIso_of_forall_whiskerRight (fun _ : Unit => p)
    (fun _ _ s hs => hp s (hs ())) _
    fun _ => Bicategory.isIso_unit_whiskerRight_of_mate adj adj₁ adj₂ α
  have : IsIso adj.counit := Bicategory.isIso_counit_of_isIso_unit adj fun _ _ γ hγ =>
    Bicategory.isIso_of_whiskerRight_comparison adj adj₁ adj₂ α γ (fun h =>
      isIso_of_forall_whiskerRight (fun _ : Unit => p') (fun _ _ s hs => hp' s (hs ())) γ
        fun _ => h) hγ
  exact isEquivalence_of_adjunction adj

include adj in
/-- **Comparison from the forgetful square.**  A left adjoint that commutes by `γ` with
conservative right adjoints to a common base is an equivalence when the mate of `γ`, a comparison
of the free functors, is invertible at objects whose maps detect isomorphisms in the homotopy
category of the base. -/
theorem isEquivalence_of_forgetful (γ : p ≫ 𝟙 C ⟶ l ≫ p') [IsIso γ] (G : Set (C.obj _⦋0⦌))
    (hG : ∀ ⦃a b : ((truncation 2).obj C.obj).HomotopyCategory⦄ (e : a ⟶ b),
      (∀ x ∈ G, Function.Bijective
        fun s : SSet.Truncated.HomotopyCategory.mk x ⟶ a => s ≫ e) → IsIso e)
    (hp : ∀ ⦃x y : D.obj _⦋0⦌⦄ (s : Edge x y),
      IsInvertibleEdge (s.map p.hom) → IsInvertibleEdge s)
    (hp' : ∀ ⦃x y : E.obj _⦋0⦌⦄ (s : Edge x y),
      IsInvertibleEdge (s.map p'.hom) → IsInvertibleEdge s)
    (hm : ∀ x ∈ G, IsIso
      (Bicategory.whiskerLeft (pointMap x) ((Bicategory.mateEquiv adj₁ adj₂).symm γ))) :
    IsEquivalence l.hom := by
  have : IsIso ((Bicategory.mateEquiv adj₁ adj₂).symm γ) :=
    isIso_of_detects ((Bicategory.Adjunction.id C).comp adj₂) (adj₁.comp adj) _ G hG hm
  have : IsIso (Bicategory.mateEquiv adj₁ adj₂ ((Bicategory.mateEquiv adj₁ adj₂).symm γ)) := by
    rwa [Equiv.apply_symm_apply]
  exact isEquivalence_of_forgetful_square adj adj₁ adj₂
    ((Bicategory.mateEquiv adj₁ adj₂).symm γ) hp hp'

end InfinityCat.TwoCells
