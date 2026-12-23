/-
The modules over an algebra in a locally presentable monoidal category.
-/
import Mathlib.CategoryTheory.Monad.Limits
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The modules over an algebra in a locally presentable monoidal category

If tensoring with an algebra `a` preserves small colimits, then the modules over `a` in a locally
presentable monoidal category form a locally presentable category: they are the algebras over the
monad `a ⊗ -`, so that they have all small colimits, and the free modules on a strong generator are
a strong generator.
-/

noncomputable section

namespace Published3

open CategoryTheory Limits MonoidalCategory

universe w v v' u u'

/-- A left adjoint of a faithful conservative functor maps strong generators to strong
generators. -/
theorem isStrongGenerator_strictMap {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.Faithful] [G.ReflectsIsomorphisms]
    {P : ObjectProperty C} (hP : P.IsStrongGenerator) : (P.strictMap F).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  constructor
  · intro X Y f g h
    refine G.map_injective (hP.isSeparating _ _ fun p hp a => ?_)
    have h1 := h (F.obj p) (P.strictMap_obj F hp) ((adj.homEquiv p X).symm a)
    have h2 := congrArg (adj.homEquiv p Y) h1
    rwa [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right, Equiv.apply_symm_apply] at h2
  · intro X Y i _ h
    have := adj.rightAdjoint_preservesLimits
    have : IsIso (G.map i) := by
      refine hP.isIso_of_mono _ fun p hp b => ?_
      obtain ⟨a, ha⟩ := h (F.obj p) (P.strictMap_obj F hp) ((adj.homEquiv p Y).symm b)
      refine ⟨adj.homEquiv p X a, ?_⟩
      dsimp only at ha ⊢
      rw [← adj.homEquiv_naturality_right, ha, Equiv.apply_symm_apply]
    exact isIso_of_reflects_iso i G

/-- A cocomplete category with a faithful conservative accessible right adjoint to a locally
presentable category is locally presentable. -/
theorem isCardinalLocallyPresentable_of_adjunction {C : Type u} {D : Type u'} [Category.{v} C]
    [Category.{v'} D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.Faithful] [G.ReflectsIsomorphisms]
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalLocallyPresentable C κ]
    [HasColimitsOfSize.{w, w} D] [G.IsCardinalAccessible κ] :
    IsCardinalLocallyPresentable D κ := by
  have : LocallySmall.{w} D := locallySmall_of_faithful G
  rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
  obtain ⟨P, _, h, h'⟩ :=
    (IsCardinalLocallyPresentable.iff_exists_isStrongGenerator C κ).1 inferInstance
  have hs : P.strictMap F = ObjectProperty.ofObj fun p : Subtype P => F.obj p := by
    ext Y
    simp [ObjectProperty.strictMap_iff, ObjectProperty.ofObj_iff]
  refine ⟨P.strictMap F, hs ▸ inferInstance, isStrongGenerator_strictMap adj h, ?_⟩
  rintro _ ⟨X, hX⟩
  have := h' X hX
  rw [isCardinalPresentable_iff] at this ⊢
  exact adj.isCardinalPresentable_leftAdjoint_obj κ X

open MonObj

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] (a : A) [MonObj a]

/-- The monad `a ⊗ -` of an algebra `a`. -/
def tensorMonad : Monad A :=
  ⟨tensorLeft a,
    { app X := (λ_ X).inv ≫ η[a] ▷ X
      naturality X Y f := by
        change f ≫ (λ_ Y).inv ≫ η[a] ▷ Y = ((λ_ X).inv ≫ η[a] ▷ X) ≫ a ◁ f
        rw [leftUnitor_inv_naturality_assoc, whisker_exchange, Category.assoc] },
    { app X := (α_ a a X).inv ≫ μ[a] ▷ X
      naturality X Y f := by
        change a ◁ a ◁ f ≫ (α_ a a Y).inv ≫ μ[a] ▷ Y = ((α_ a a X).inv ≫ μ[a] ▷ X) ≫ a ◁ f
        rw [associator_inv_naturality_right_assoc, whisker_exchange, Category.assoc] },
    fun X => by
      change a ◁ ((α_ a a X).inv ≫ μ[a] ▷ X) ≫ (α_ a a X).inv ≫ μ[a] ▷ X =
        ((α_ a a (a ⊗ X)).inv ≫ μ[a] ▷ (a ⊗ X)) ≫ (α_ a a X).inv ≫ μ[a] ▷ X
      calc
        _ = 𝟙 _ ⊗≫ ((α_ a a a).hom ≫ a ◁ μ[a] ≫ μ[a]) ▷ X := by monoidal
        _ = _ := by rw [← mul_assoc]; monoidal,
    fun X => by
      change ((λ_ (a ⊗ X)).inv ≫ η[a] ▷ (a ⊗ X)) ≫ (α_ a a X).inv ≫ μ[a] ▷ X = 𝟙 (a ⊗ X)
      calc
        _ = 𝟙 _ ⊗≫ (η[a] ▷ a ≫ μ[a]) ▷ X := by monoidal
        _ = _ := by rw [one_mul]; monoidal,
    fun X => by
      change a ◁ ((λ_ X).inv ≫ η[a] ▷ X) ≫ (α_ a a X).inv ≫ μ[a] ▷ X = 𝟙 (a ⊗ X)
      calc
        _ = 𝟙 _ ⊗≫ (a ◁ η[a] ≫ μ[a]) ▷ X := by monoidal
        _ = _ := by rw [mul_one]; monoidal⟩

variable {a} {X : A} (f : a ⊗ X ⟶ X)

theorem unit_smul_iff :
    ((λ_ X).inv ≫ η[a] ▷ X) ≫ f = 𝟙 X ↔ η[a] ▷ X ≫ f = (λ_ X).hom := by
  rw [Category.assoc, Iso.inv_comp_eq, Category.comp_id]

theorem mul_smul_iff : ((α_ a a X).inv ≫ μ[a] ▷ X) ≫ f = a ◁ f ≫ f ↔
    μ[a] ▷ X ≫ f = (α_ a a X).hom ≫ a ◁ f ≫ f := by
  rw [Category.assoc, Iso.inv_comp_eq]

variable (a)

/-- The algebras over the monad `a ⊗ -` are the modules over `a`. -/
def algebraEquivMod : (tensorMonad a).Algebra ≌ Mod A a where
  functor :=
    { obj M :=
        { X := M.A
          mod :=
            { smul := M.a
              one_smul := (unit_smul_iff (X := M.A) M.a).1 M.unit
              mul_smul := (mul_smul_iff (X := M.A) M.a).1 M.assoc } }
      map f := Mod.Hom.mk' f.f f.h.symm }
  inverse :=
    { obj M :=
        { A := M.X
          a := γ[a, M.X]
          unit := (unit_smul_iff γ[a, M.X]).2 (ModObj.one_smul (M := a) M.X)
          assoc := (mul_smul_iff γ[a, M.X]).2 (ModObj.mul_smul (M := a) M.X) }
      map f := { f := f.hom, h := (IsModHom.smul_hom (A := a) (f := f.hom)).symm } }
  unitIso := Iso.refl _
  counitIso := Iso.refl _

/-- The modules over an algebra `a` in a locally presentable monoidal category form a locally
presentable category, if `a ⊗ -` preserves small colimits. -/
theorem isLocallyPresentable_mod [IsLocallyPresentable.{w} A]
    [PreservesColimitsOfSize.{w, w} (tensorLeft a)] : IsLocallyPresentable.{w} (Mod A a) := by
  obtain ⟨κ, _, _⟩ := IsLocallyPresentable.exists_cardinal.{w} A
  have : PreservesColimitsOfSize.{w, w} (tensorMonad a).toFunctor :=
    inferInstanceAs (PreservesColimitsOfSize.{w, w} (tensorLeft a))
  have : HasColimitsOfSize.{w, w} (tensorMonad a).Algebra :=
    hasColimits_of_hasColimits_createsColimits (tensorMonad a).forget
  have : IsCardinalLocallyPresentable (tensorMonad a).Algebra κ :=
    isCardinalLocallyPresentable_of_adjunction (tensorMonad a).adj κ
  have : IsLocallyPresentable.{w} (tensorMonad a).Algebra := ⟨κ, inferInstance, inferInstance⟩
  exact (algebraEquivMod a).isLocallyPresentable

end Published3
