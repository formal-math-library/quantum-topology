/-
Separable monads split among module 2-functors.
-/
import Canon.CategoryTheory.Bicategory.Linear.FiniteSemisimpleTwoCategory
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Fill
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Sections

/-!
# Separable monads split among module 2-functors

A separable monad on a module 2-functor is split pointwise when separable monads split in the
target, and the pointwise splittings assemble into a splitting.

* `HigherFusion.ModuleTwoFunctor.exists_pointwiseSplitting`: the pointwise splittings.
* `HigherFusion.ModuleTwoFunctor.separableMonadsSplit`: separable monads split.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor

open Reduction

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F : ModuleTwoFunctor A B}
  (P : F ⟶ F) [MonObj P]

/-- The monad at an object. -/
@[reducible] def monObjApp (m : M) : MonObj (P.trans.app m) where
  one := (monadUnit P).1.as.app m
  mul := (monadMul P).1.as.app m
  one_mul := congrArg (fun Γ => Γ.1.as.app m) (MonObj.one_mul P)
  mul_one := congrArg (fun Γ => Γ.1.as.app m) (MonObj.mul_one P)
  mul_assoc := congrArg (fun Γ => Γ.1.as.app m) (MonObj.mul_assoc P)

/-- A separable monad is separable at every object. -/
theorem isSeparableMonad_app (hP : IsSeparableMonad P) (m : M) :
    @IsSeparableMonad _ _ _ (P.trans.app m) (monObjApp P m) := by
  obtain ⟨sec, h₁, h₂, h₃⟩ := hP
  exact ⟨sec.1.as.app m, congrArg (fun Γ => Γ.1.as.app m) h₁,
    congrArg (fun Γ => Γ.1.as.app m) h₂, congrArg (fun Γ => Γ.1.as.app m) h₃⟩

/-- **A separable monad splits pointwise.** -/
theorem exists_pointwiseSplitting (h : SeparableMonadsSplit N) (hP : IsSeparableMonad P) :
    Nonempty (PointwiseSplitting P (monadMul P) (monadUnit P)) := by
  have hm : ∀ m, ∃ (b : N) (l : F.obj m ⟶ b),
      Nonempty (Codescent (monadMulApp P (monadMul P) m) (monadOneApp P (monadUnit P) m) l) := by
    intro m
    let := monObjApp P m
    obtain ⟨b, l, r, T, hT⟩ := h (F.obj m) (P.trans.app m) (isSeparableMonad_app P hP m)
    exact ⟨b, l, ⟨Codescent.ofMonadSplitting T⟩⟩
  choose b l hd using hm
  exact ⟨⟨b, l, fun m => (hd m).some⟩⟩

namespace PointwiseSplitting

variable {P} (S : PointwiseSplitting P (monadMul P) (monadUnit P))
  [∀ a b : N, IsIdempotentComplete (a ⟶ b)]

/-- The counit of the splitting. -/
def counit : S.ofSplit ≫ S.toSplit ⟶ 𝟙 S.splitModule :=
  S.fill ((α_ S.toSplit S.ofSplit S.toSplit).inv ≫ S.splitIso.hom ▷ S.toSplit ≫
      S.actModification ≫ (ρ_ S.toSplit).inv)
    (fun m => (S.descent m).ε) fun m => by
      change _ = (α_ (S.left m) (S.descent m).r (S.left m)).inv ≫
        (S.descent m).ψ.hom ▷ S.left m ≫ (S.descent m).act ≫ (ρ_ (S.left m)).inv
      rw [reassoc_of% (S.descent m).ψ_act]
      simp
      rfl

/-- The adjunction of the splitting. -/
def adjunction : Bicategory.Adjunction S.toSplit S.ofSplit where
  unit := monadUnit P ≫ S.splitIso.inv
  counit := S.counit
  left_triangle := by
    apply Subtype.ext
    ext m
    exact (S.descent m).left_triangle
  right_triangle := by
    apply Subtype.ext
    ext m
    exact (S.descent m).right_triangle (congrArg (fun Γ => Γ.1.as.app m) (MonObj.mul_one P))

/-- **The splitting of a pointwise split monad.** -/
def monadSplitting : MonadSplitting P S.toSplit S.ofSplit where
  adj := S.adjunction
  ψ := S.splitIso
  unit_ψ := (Category.assoc _ _ _).trans
    ((congrArg (monadUnit P ≫ ·) S.splitIso.inv_hom_id).trans (Category.comp_id _))
  mul_ψ := by
    apply Subtype.ext
    ext m
    exact (S.descent m).mul_ψ

/-- The counit of the splitting of a separable monad has a section. -/
theorem isSplitEpi_counit (hP : IsSeparableMonad P) : IsSplitEpi S.counit := by
  obtain ⟨sec, h₁, h₂, h₃⟩ := hP
  choose t ht htε using fun m => (S.descent m).exists_section
    (congrArg (fun Γ => Γ.1.as.app m) (MonObj.one_mul P))
    (congrArg (fun Γ => Γ.1.as.app m) (MonObj.mul_one P)) (sec.1.as.app m)
    (congrArg (fun Γ => Γ.1.as.app m) h₃) (congrArg (fun Γ => Γ.1.as.app m) h₁)
    (congrArg (fun Γ => Γ.1.as.app m) h₂)
  refine IsSplitEpi.mk' ⟨S.fill ((ρ_ S.toSplit).hom ≫ (λ_ S.toSplit).inv ≫
    monadUnit P ▷ S.toSplit ≫ sec ▷ S.toSplit ≫ (α_ P P S.toSplit).hom ≫ P ◁ S.actModification ≫
    S.splitIso.inv ▷ S.toSplit ≫ (α_ S.toSplit S.ofSplit S.toSplit).hom) t fun m => ht m, ?_⟩
  apply Subtype.ext
  ext m
  exact htε m

end PointwiseSplitting

variable (A B) in
/-- **Separable monads split in the 2-category of module 2-functors** into a 2-category in
which they split and whose categories of 1-morphisms are idempotent complete. -/
theorem separableMonadsSplit [∀ a b : N, IsIdempotentComplete (a ⟶ b)]
    (h : SeparableMonadsSplit N) : SeparableMonadsSplit (ModuleTwoFunctor A B) := by
  intro F P _ hP
  obtain ⟨S⟩ := exists_pointwiseSplitting P h hP
  exact ⟨S.splitModule, S.toSplit, S.ofSplit, S.monadSplitting, S.isSplitEpi_counit hP⟩

end HigherFusion.ModuleTwoFunctor
