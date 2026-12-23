import Canon.Lemmas.Bimod.TensorPseudofunctorEquivalence
import Canon.Lemmas.FurtherTheory.DeloopingInclusion.CompletionTransfer
import Canon.Lemmas.FurtherTheory.DeloopingInclusion.LocalCompleteness
import Canon.Lemmas.TensorCat.Suspension.ModSplitting
import Canon.Lemmas.TensorCat.Suspension.RegularHom

/-!
# The completion of the delooping and the module categories

Let `A` be a multifusion category over an algebraically closed field of characteristic zero. The
completion of its delooping is the 2-category of module categories, and the point goes to `A` as a
module over itself: modules over the trivial algebra are objects. So the completion is idempotent
complete, and every module category is split off the regular one.

## Main results

* `FurtherTheory.DeloopingInclusion.pointModulesEquivalence`: modules over the trivial algebra.
* `FurtherTheory.DeloopingInclusion.exists_isEquivalence_regular`: the point of the completion.
* `FurtherTheory.DeloopingInclusion.isIdempotentComplete_completion`: idempotent completeness.
* `FurtherTheory.DeloopingInclusion.exists_splitsThrough_regular`: the splitting.
-/

universe w v u

open CategoryTheory Limits MonoidalCategory MonoidalOpposite Bicategory HigherFusion
open scoped MonObj MonoidalRightAction

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FurtherTheory.DeloopingInclusion

open SeparableMonad CategoryTheory.SemisimpleModuleCat Functor.LaxRightLinear

section Point

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]

variable (A) in
/-- The identity monad of the point of the delooping. -/
abbrev pointMonad : SeparableMonad (MonoidalDelooping A) :=
  SeparableMonad.trivial (MonoidalDelooping.star A)

/-- An object as a module over the trivial algebra. -/
@[reducible]
def pointModule (a : A) : CategoryTheory.Mod A (pointMonad A).algebra.X where
  X := a
  mod :=
    { smul := (λ_ a).hom
      one_smul := by
        change 𝟙 (𝟙_ A) ▷ a ≫ (λ_ a).hom = (λ_ a).hom
        simp
      mul_smul := by
        change (ρ_ (𝟙_ A)).hom ▷ a ≫ (λ_ a).hom =
          (α_ (𝟙_ A) (𝟙_ A) a).hom ≫ 𝟙_ A ◁ (λ_ a).hom ≫ (λ_ a).hom
        monoidal }

/-- A module over the trivial algebra has the trivial action. -/
theorem smul_pointMonad (X : CategoryTheory.Mod A (pointMonad A).algebra.X) :
    γ[(pointMonad A).algebra.X, X.X] = (λ_ X.X).hom := by
  have h := ModObj.one_smul (M := (pointMonad A).algebra.X) X.X
  change 𝟙 (𝟙_ A) ▷ X.X ≫ γ[(pointMonad A).algebra.X, X.X] = (λ_ X.X).hom at h
  rwa [MonoidalCategory.id_whiskerRight, Category.id_comp] at h

/-- A morphism of objects is one of modules over the trivial algebra. -/
def pointModHom {X Y : CategoryTheory.Mod A (pointMonad A).algebra.X} (f : X.X ⟶ Y.X) : X ⟶ Y :=
  Mod.Hom.mk' f (by
    rw [smul_pointMonad, smul_pointMonad]
    exact (leftUnitor_naturality f).symm)

/-- An isomorphism of objects is one of modules over the trivial algebra. -/
def pointModIso {X Y : CategoryTheory.Mod A (pointMonad A).algebra.X} (e : X.X ≅ Y.X) : X ≅ Y where
  hom := pointModHom e.hom
  inv := pointModHom e.inv
  hom_inv_id := Mod.hom_ext _ _ e.hom_inv_id
  inv_hom_id := Mod.hom_ext _ _ e.inv_hom_id

end Point

variable (k : Type w) [Field k] {A : Type (max u v)} [Category.{v} A] [Preadditive A]
  [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
  [TensorCat.IsMultifusion k A]

section Regular

/-- The objects as modules over the trivial algebra. -/
def toPointModules : TensorCat.Suspension.regular k A ⟶ leftModObj k (pointMonad A) :=
  homMk { obj := fun a => pointModule a, map := fun f => pointModHom f }
    (fun (m : A) c => pointModIso (Iso.refl (m ⊗ c)))
    (fun m _ _ f => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
    (fun f c => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
    (fun (m : A) c c' => Mod.hom_ext _ _ (by
      change 𝟙 (m ⊗ (c ⊗ c')) ≫ (α_ m c c').inv = (α_ m c c').inv ≫ 𝟙 _ ≫ 𝟙 (m ⊗ c) ▷ c'
      simp))
    (fun (m : A) => Mod.hom_ext _ _ (Category.id_comp (ρ_ m).hom))
    (fun f g r => Mod.hom_ext _ _ rfl)

/-- The modules over the trivial algebra as objects. -/
def ofPointModules : leftModObj k (pointMonad A) ⟶ TensorCat.Suspension.regular k A :=
  homMk { obj := fun X => X.X, map := fun f => f.hom } (fun X c => Iso.refl (X.X ⊗ c))
    (fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun _ _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    (fun X c c' => by
      change 𝟙 (X.X ⊗ (c ⊗ c')) ≫ (α_ X.X c c').inv = (α_ X.X c c').inv ≫ 𝟙 _ ≫ 𝟙 (X.X ⊗ c) ▷ c'
      simp)
    (fun X => Category.id_comp (ρ_ X.X).hom)
    (fun _ _ _ => rfl)

/-- The modules over the trivial algebra form the regular module category. -/
def pointModulesEquivalence :
    Bicategory.Equivalence (TensorCat.Suspension.regular k A) (leftModObj k (pointMonad A)) :=
  Bicategory.Equivalence.mkOfAdjointifyCounit (f := toPointModules k) (g := ofPointModules k)
    (TensorCat.Suspension.homIsoMk (NatIso.ofComponents (fun a => Iso.refl a)
      fun f => (Category.comp_id _).trans (Category.id_comp _).symm) fun (m : A) c => by
        change 𝟙 (m ⊗ c) ≫ (𝟙 (m ⊗ c) ≫ 𝟙 _) = 𝟙 (m ⊗ c) ≫ 𝟙 m ▷ c
        simp)
    (TensorCat.Suspension.homIsoMk (NatIso.ofComponents (fun X => pointModIso (Iso.refl X.X))
      fun f => Mod.hom_ext _ _ ((Category.comp_id _).trans (Category.id_comp _).symm))
        fun X c => Mod.hom_ext _ _ (by
          change 𝟙 (X.X ⊗ c) ≫ 𝟙 _ = (𝟙 (X.X ⊗ c) ≫ 𝟙 _) ≫ 𝟙 X.X ▷ c
          simp))

end Regular

variable [IsAlgClosed k] [CharZero k] [IsIdempotentComplete A]

/-- **The completion of the delooping is the 2-category of module categories**, and the point goes to
the regular one. -/
theorem exists_isEquivalence_regular :
    ∃ E : SeparableMonad (MonoidalDelooping A) ⥤ᵖ SemisimpleModuleCat.{v, max u v} k A,
      E.IsEquivalence ∧ Nonempty
        (Bicategory.Equivalence (TensorCat.Suspension.regular k A) (E.obj (pointMonad A))) :=
  have := TensorCat.IsMultitensor.hasCoequalizers k A
  have := TensorCat.IsMultitensor.preservesColimits_tensorLeft k (C := A)
  have := TensorCat.IsMultitensor.preservesColimits_tensorRight k (C := A)
  ⟨leftModPseudofunctor k A, leftModPseudofunctor_isEquivalence k, ⟨pointModulesEquivalence k⟩⟩

include k in
/-- The completion of the delooping is idempotent complete. -/
theorem isIdempotentComplete_completion :
    Bicategory.IsIdempotentComplete (SeparableMonad (MonoidalDelooping A)) := by
  have (P Q : SeparableMonad (MonoidalDelooping A)) : IsIdempotentComplete (P ⟶ Q) :=
    isIdempotentComplete_hom_separableMonad P Q
  obtain ⟨E, hE, -⟩ := exists_isEquivalence_regular k (A := A)
  exact isIdempotentComplete_of_separableMonadsSplit
    (separableMonadsSplit_of_isEquivalence E hE (SemisimpleModuleCat.separableMonadsSplit k A))

omit [IsIdempotentComplete A] in
/-- **Every module category is split off the regular one.** -/
theorem exists_splitsThrough_regular (X : SemisimpleModuleCat.{v, max u v} k A) :
    ∃ (t : TensorCat.Suspension.regular k A ⟶ TensorCat.Suspension.regular k A) (m : t ≫ t ⟶ t),
      SplitsThrough t m X := by
  have := TensorCat.IsLocallyFinite.isIdempotentComplete k A
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_isEquivalence_regular k (A := A)
  obtain ⟨P, ⟨e'⟩⟩ := hE.isBiequivalence.1 X
  have h := ((splitsThrough_inclusion P).map E).trans_equivalence e'
  let adj : Bicategory.Adjunction e.hom e.inv :=
    { unit := e.unit.hom
      counit := e.counit.hom
      left_triangle := e.left_triangle_hom
      right_triangle := e.right_triangle_hom }
  exact ⟨_, _, h.conj adj (Iso.inv_hom_id e.counit)⟩

end FurtherTheory.DeloopingInclusion

end
