import Canon.CategoryTheory.Monoidal.Fusion.ModuleCategory.InternalHom
import Canon.Lemmas.TensorCat.Dual.DualOpHom

/-!
# The internal Homs of a finite bimodule category

`TensorCat.FinBimodCat.dualOpInternalHom M m n` is a chosen internal Hom `Hom(m, n)` in `A` for two
objects of a finite bimodule category `M` over `A`: an object with bijections between the morphisms
`a ⊙ₗ m ⟶ n` and the morphisms `a ⟶ Hom(m, n)`. The internal Homs of a category on which a monoidal
category acts are also the values of the right adjoints
`CategoryTheory.MonoidalCategory.MonoidalLeftAction.internalHomFunctor`. The two choices are
isomorphic by exactly one isomorphism that respects the bijections, and it is natural in both
objects.

## Main results

* `Published.Links.BimoduleInternalHom.existsUnique_iso`: the isomorphism.
* `Published.Links.BimoduleInternalHom.dualOpInternalHomIso`: the internal Hom functors of two
  variables are isomorphic.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction Opposite

universe v₁ u₁ v₂ u₂ v u

noncomputable section

namespace Published.Links.BimoduleInternalHom

section General

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M]

/-- If every two objects have an internal Hom, the functors `Z ↦ Z ⊙ₗ m` have right adjoints. -/
theorem hasInternalHom (ih : ∀ m n : M, TensorCat.InternalHom C m n) : HasInternalHom C M :=
  ⟨fun m => ⟨_, ⟨Adjunction.adjunctionOfEquivRight (F := actionRight C m)
    (fun Z n => (ih m n).homEquiv Z) fun _ _ _ f g => (ih m _).homEquiv_naturality f g⟩⟩⟩

variable [HasInternalHom C M]

/-- Two morphisms into the internal Hom agree if they do so after evaluation. -/
theorem hom_ext_internalHomEv {Z : C} {m n : M} {f g : Z ⟶ (internalHomFunctor C m).obj n}
    (h : f ⊵ₗ m ≫ internalHomEv C m n = g ⊵ₗ m ≫ internalHomEv C m n) : f = g :=
  ((internalHomAdjunction C m).homEquiv Z n).symm.injective
    (by rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]; exact h)

/-- The evaluation of the morphism into the internal Hom that corresponds to `f` is `f`. -/
theorem homEquiv_internalHomEv {Z : C} {m n : M} (f : Z ⊙ₗ m ⟶ n) :
    (internalHomAdjunction C m).homEquiv Z n f ⊵ₗ m ≫ internalHomEv C m n = f :=
  ((internalHomAdjunction C m).homEquiv_counit Z n _).symm.trans (Equiv.symm_apply_apply _ f)

/-- The isomorphism of an internal Hom with the value of the right adjoint. -/
def objIso {m n : M} (h : TensorCat.InternalHom C m n) :
    h.obj ≅ (internalHomFunctor C m).obj n where
  hom := (internalHomAdjunction C m).homEquiv _ _ h.ev
  inv := h.homEquiv _ (internalHomEv C m n)
  hom_inv_id := by
    rw [← h.homEquiv_naturality, homEquiv_internalHomEv]
    exact Equiv.apply_symm_apply _ _
  inv_hom_id := hom_ext_internalHomEv <| by
    rw [comp_actionHomLeft_assoc, homEquiv_internalHomEv,
      TensorCat.InternalHom.homEquiv_actionHomLeft_comp_ev, id_actionHomLeft, Category.id_comp]

/-- The isomorphism respects the evaluations. -/
theorem objIso_ev {m n : M} (h : TensorCat.InternalHom C m n) :
    (objIso h).hom ⊵ₗ m ≫ internalHomEv C m n = h.ev :=
  homEquiv_internalHomEv h.ev

/-- The isomorphism respects the bijections that define the internal Homs. -/
theorem homEquiv_comp_objIso {m n : M} (h : TensorCat.InternalHom C m n) {Z : C}
    (f : Z ⊙ₗ m ⟶ n) :
    h.homEquiv Z f ≫ (objIso h).hom = (internalHomAdjunction C m).homEquiv Z n f := by
  apply hom_ext_internalHomEv
  rw [comp_actionHomLeft_assoc, homEquiv_internalHomEv, objIso_ev,
    TensorCat.InternalHom.homEquiv_actionHomLeft_comp_ev]

/-- The isomorphism is natural in the second object. -/
theorem ihomMap_comp_objIso (ih : ∀ m n : M, TensorCat.InternalHom C m n) (m : M) {n n' : M}
    (f : n ⟶ n') : TensorCat.Ostrik.ihomMap (ih m) f ≫ (objIso (ih m n')).hom =
      (objIso (ih m n)).hom ≫ (internalHomFunctor C m).map f := by
  apply hom_ext_internalHomEv
  have h : (internalHomFunctor C m).map f ⊵ₗ m ≫ internalHomEv C m n' = internalHomEv C m n ≫ f :=
    (internalHomAdjunction C m).counit_naturality f
  rw [comp_actionHomLeft_assoc, comp_actionHomLeft_assoc, h, objIso_ev,
    reassoc_of% objIso_ev, TensorCat.Ostrik.ihomMap_ev]

/-- The isomorphism is natural in the first object. -/
theorem ihomPre_comp_objIso (ih : ∀ m n : M, TensorCat.InternalHom C m n) {m m' : M} (g : m' ⟶ m)
    (n : M) : TensorCat.Ostrik.ihomPre ih g n ≫ (objIso (ih m' n)).hom =
      (objIso (ih m n)).hom ≫ ((internalHomBifunctor C M).map g.op).app n := by
  obtain ⟨φ, hφ⟩ : ∃ φ : (internalHomFunctor C m).obj n ⟶ (internalHomFunctor C m').obj n,
      φ = ((internalHomBifunctor C M).map g.op).app n := ⟨_, rfl⟩
  have h : φ ⊵ₗ m' ≫ internalHomEv C m' n =
      (internalHomFunctor C m).obj n ⊴ₗ g ≫ internalHomEv C m n := by
    rw [hφ]
    exact conjugateEquiv_counit (internalHomAdjunction C m) (internalHomAdjunction C m')
      ((curriedAction C M).flip.map g) n
  refine Eq.trans (hom_ext_internalHomEv ?_) (congrArg ((objIso (ih m n)).hom ≫ ·) hφ)
  rw [comp_actionHomLeft_assoc, comp_actionHomLeft_assoc, h, objIso_ev, ← action_exchange_assoc,
    objIso_ev, TensorCat.Ostrik.ihomPre_ev]

/-- The internal Hom functor of two variables does not depend on the choice of the internal
Homs. -/
def bifunctorIso (ih : ∀ m n : M, TensorCat.InternalHom C m n) :
    TensorCat.Ostrik.ihomFunctor ih ≅ (internalHomBifunctor C M).flip :=
  NatIso.ofComponents
    (fun n => NatIso.ofComponents (fun m => objIso (ih m.unop n))
      fun g => ihomPre_comp_objIso ih g.unop n)
    fun f => by
      ext m
      exact ihomMap_comp_objIso ih m.unop f

end General

section FinBimodCat

open TensorCat

variable {k : Type v} [Field k] {A B : FinTensorCat.{v, v, u} k} (M : FinBimodCat k A B)

/-- A finite bimodule category has internal Homs. -/
theorem hasInternalHom_finBimodCat : HasInternalHom A.carrier M.carrier :=
  hasInternalHom M.dualOpInternalHom

attribute [local instance] hasInternalHom_finBimodCat

/-- For two objects `m` and `n` of a finite bimodule category, exactly one isomorphism of
`TensorCat.FinBimodCat.dualOpInternalHom` with the value of the right adjoint
`CategoryTheory.MonoidalCategory.MonoidalLeftAction.internalHomFunctor` respects the bijections
between the morphisms `a ⊙ₗ m ⟶ n` and the morphisms from `a` into the internal Hom. -/
theorem existsUnique_iso (m n : M.carrier) :
    ∃! φ : (M.dualOpInternalHom m n).obj ≅ (internalHomFunctor A.carrier m).obj n,
      ∀ (a : A.carrier) (f : a ⊙ₗ m ⟶ n), (M.dualOpInternalHom m n).homEquiv a f ≫ φ.hom =
        (internalHomAdjunction A.carrier m).homEquiv a n f := by
  refine ⟨objIso _, fun a f => homEquiv_comp_objIso _ f, fun φ hφ => Iso.ext ?_⟩
  have h := hφ _ (M.dualOpInternalHom m n).ev
  rwa [InternalHom.ev, Equiv.apply_symm_apply, Category.id_comp] at h

/-- The isomorphisms between the internal Homs `TensorCat.FinBimodCat.dualOpInternalHom` and the
values of the right adjoints are natural in both objects. -/
def dualOpInternalHomIso : Ostrik.ihomFunctor M.dualOpInternalHom ≅
    (internalHomBifunctor A.carrier M.carrier).flip :=
  bifunctorIso M.dualOpInternalHom

end FinBimodCat

end Published.Links.BimoduleInternalHom
