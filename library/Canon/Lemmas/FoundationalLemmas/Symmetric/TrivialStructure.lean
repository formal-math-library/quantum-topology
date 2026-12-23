import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum

/-!
# Symmetric spectra with trivial structure maps

A sequence of pointed simplicial sets with actions of the symmetric groups fixing the base points
gives a symmetric spectrum whose structure maps are constant at the base points.
Such spectra separate the equivariance axioms from the bilinearity laws.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite SSet.SymmetricSpectrum

namespace FoundationalLemmas.Symmetric

/-- The discrete simplicial automorphism of a permutation of a set. -/
def constAut {K : Type u} :
    Equiv.Perm K →* Aut ((CategoryTheory.Functor.const _).obj K : SSet.{u}) where
  toFun e :=
    { hom := { app := fun _ => TypeCat.ofHom e, naturality := fun _ _ _ => rfl }
      inv := { app := fun _ => TypeCat.ofHom e.symm, naturality := fun _ _ _ => rfl }
      hom_inv_id := NatTrans.ext (funext fun _ =>
        ConcreteCategory.hom_ext _ _ fun x => e.symm_apply_apply x)
      inv_hom_id := NatTrans.ext (funext fun _ =>
        ConcreteCategory.hom_ext _ _ fun x => e.apply_symm_apply x) }
  map_one' := Iso.ext rfl
  map_mul' _ _ := Iso.ext rfl

/-- The spectrum with the given pointed levels and actions and with constant structure maps. -/
def trivialStructure (L : ℕ → SSet.{u}) (base : ∀ n, 𝟙_ SSet.{u} ⟶ L n)
    (act : ∀ n, Equiv.Perm (Fin n) →* Aut (L n))
    (act_base : ∀ n γ, base n ≫ (act n γ).hom = base n) : SSet.SymmetricSpectrum.{u} where
  X := L
  base := base
  act := act
  act_base := act_base
  σ n := toUnit _ ≫ base (n + 1)
  σ_base _ := by rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  σ_boundary _ := by rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (toUnit _)]
  equivariant n m γ τ k x v := by
    match m with
    | 0 =>
      have h : Equiv.Perm.blockSum n 0 (γ, τ) = γ := Equiv.ext fun i => by
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
        match s with
        | .inl a =>
          simp only [Equiv.Perm.blockSum, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
            MonoidHom.coe_coe, Equiv.permCongrHom_coe, Function.comp_apply,
            Equiv.Perm.sumCongrHom_apply, Equiv.permCongr_apply, finSumFinEquiv_symm_apply_castAdd,
            Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
          exact Fin.ext rfl
        | .inr b => exact b.elim0
      rw [h]
      rfl
    | m + 1 =>
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (act_base (n + m + 1) _) k)
        PUnit.unit).symm

end FoundationalLemmas.Symmetric
