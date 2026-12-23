import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BalancedProduct.Algebras
import Canon.Published3.ModuleCategory.PureTensor

/-!
# Pure tensors of module categories: two versions that agree

Let `q` be an object of a left module category `N`. Internal Homs out of `q` are the same as a right
adjoint `U` of acting on `q`. The official pure tensors take the internal Homs, and those of a proof
in the library take the adjunction. Both are the objects `m ⊙ᵣ U n` with the action of `U q`.

## Main results

In the namespace `Published3.Links.ActionPureTensor`:

* `pureTensor_eq`: for each adjunction the monads of acting by `U q` agree, and the pure tensors of
  two objects are equal.
* `exists_iso`: this is natural in both objects.
* `internalHom_ihomAdjunction`: every choice of internal Homs out of `q` comes from an adjunction.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat
open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace Published3.Links.ActionPureTensor

variable {B : Type (max u v)} [Category.{v} B] [MonoidalCategory B]
  {M : Type (max u v)} [Category.{v} M] [MonoidalRightAction B M]
  {N : Type (max u v)} [Category.{v} N] [MonoidalLeftAction B N] {q : N} {U : N ⥤ B}
  (adj : MonoidalLeftAction.actionRight B q ⊣ U)

/-- The internal Homs out of an object that a right adjoint of acting on it gives. -/
abbrev internalHom (n : N) : InternalHom B q n where
  obj := U.obj n
  homEquiv Z := adj.homEquiv Z n
  homEquiv_naturality f g := adj.homEquiv_naturality_left f g

/-- Their evaluations are the counit of the adjunction. -/
lemma ev_internalHom (n : N) : (internalHom adj n).ev = Canon.InternalEnd.ev adj n := by
  change (adj.homEquiv (U.obj n) n).symm (𝟙 (U.obj n)) = adj.counit.app n
  simp [Adjunction.homEquiv_counit]

/-- The internal endomorphisms act on the internal Homs in the same way. -/
lemma ract_internalHom (n : N) :
    Ostrik.ract (internalHom adj) n = Canon.InternalEnd.act adj n := by
  have h := Ostrik.ract_ev (internalHom adj) n
  rw [ev_internalHom, ev_internalHom] at h
  exact Canon.InternalEnd.ext adj (h.trans (Canon.InternalEnd.act_ev adj n).symm)

/-- A morphism induces the same morphism of internal Homs. -/
lemma ihomMap_internalHom {n n' : N} (f : n ⟶ n') :
    Ostrik.ihomMap (internalHom adj) f = U.map f := by
  have h := Ostrik.ihomMap_ev (internalHom adj) f
  rw [ev_internalHom, ev_internalHom] at h
  exact Canon.InternalEnd.ext adj (h.trans (Canon.InternalEnd.map_ev adj f).symm)

variable (M) in
/-- The monads of acting by the internal endomorphisms agree. -/
def monadIso : CompositeModel.monad M (internalHom adj) ≅ Canon.InternalEnd.monad adj M :=
  MonadIso.mk (Iso.refl (MonoidalRightAction.actionRight M (U.obj q)))
    (fun m => by
      change ((ρᵣ m).inv ≫ m ⊴ᵣ (internalHom adj q).unit) ≫ 𝟙 _ =
        (ρᵣ m).inv ≫ m ⊴ᵣ Canon.InternalEnd.one adj
      rw [Category.comp_id]
      rfl)
    (fun m => by
      change ((αᵣ m (U.obj q) (U.obj q)).inv ≫ m ⊴ᵣ Ostrik.ract (internalHom adj) q) ≫ 𝟙 _ =
        ((𝟙 _ ⊵ᵣ U.obj q) ≫ 𝟙 _) ≫
          (αᵣ m (U.obj q) (U.obj q)).inv ≫ m ⊴ᵣ Canon.InternalEnd.act adj q
      rw [ract_internalHom]
      simp)

/-- For a right adjoint `U` of acting on `q`, the two monads of acting by `U q` agree, and the
official pure tensor of `m` and `n` is that of the proof, by the identity of `m ⊙ᵣ U n`. -/
theorem exists_iso :
    ∃ i : pureTensor (internalHom adj) ⋙ (Functor.whiskeringRight N _ _).obj
        (Monad.algebraEquivOfIsoMonads (monadIso M adj)).functor ≅
          Canon.InternalEnd.pureTensorFunctor adj,
      ∀ m n, ((i.hom.app m).app n).f = 𝟙 (m ⊙ᵣ U.obj n) :=
  ⟨NatIso.ofComponents (fun m => NatIso.ofComponents (fun n =>
      Monad.Algebra.isoMk (Iso.refl (m ⊙ᵣ U.obj n)) (by
        change 𝟙 (m ⊙ᵣ U.obj n) ⊵ᵣ U.obj q ≫
            (αᵣ m (U.obj n) (U.obj q)).inv ≫ m ⊴ᵣ Canon.InternalEnd.act adj n =
          (𝟙 _ ≫ (αᵣ m (U.obj n) (U.obj q)).inv ≫ m ⊴ᵣ Ostrik.ract (internalHom adj) n) ≫ 𝟙 _
        rw [ract_internalHom]
        simp))
      (fun {n n'} f => Monad.Algebra.Hom.ext (by
        change m ⊴ᵣ Ostrik.ihomMap (internalHom adj) f ≫ 𝟙 _ = 𝟙 _ ≫ m ⊴ᵣ U.map f
        rw [ihomMap_internalHom, Category.comp_id, Category.id_comp])))
    (fun {m m'} f => by
      ext n
      change f ⊵ᵣ U.obj n ≫ 𝟙 _ = 𝟙 _ ≫ f ⊵ᵣ U.obj n
      rw [Category.comp_id, Category.id_comp]),
    fun m n => rfl⟩

/-- The pure tensors of two objects are equal, when the two monads of acting by `U q` are
identified. -/
theorem pureTensor_eq (m : M) (n : N) :
    (Monad.algebraEquivOfIsoMonads (monadIso M adj)).functor.obj
        (((pureTensor (internalHom adj)).obj m).obj n) = Canon.InternalEnd.pureTensor adj m n := by
  have h : 𝟙 _ ≫ (αᵣ m (U.obj n) (U.obj q)).inv ≫ m ⊴ᵣ Ostrik.ract (internalHom adj) n =
      (αᵣ m (U.obj n) (U.obj q)).inv ≫ m ⊴ᵣ Canon.InternalEnd.act adj n := by
    rw [ract_internalHom, Category.id_comp]
  exact Monad.Algebra.mk.congr_simp _ _ _ h _ _

/-- Every choice of internal Homs out of an object is that of a right adjoint of acting on it. -/
theorem internalHom_ihomAdjunction (ih : ∀ n : N, InternalHom B q n) :
    internalHom (Ostrik.ihomAdjunction ih) = ih := by
  funext n
  simp only [internalHom, Ostrik.ihomAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  rfl

end Published3.Links.ActionPureTensor

end
