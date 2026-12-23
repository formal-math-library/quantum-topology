import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Inverse images along an identity

Maps out of inverse images along an identity are maps of modules, and compose as these do.

## Main results

* `FurtherNotions.PullbackCoherence.map_comp_iff`.
-/

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace FurtherNotions.PullbackCoherence

/-- Maps out of inverse images along an identity compose if the maps of modules do. -/
theorem map_comp_iff {S : Scheme.{u}} {L M N : S.Modules} {b : (pullback (𝟙 S)).obj L ⟶ M}
    {a : (pullback (𝟙 S)).obj M ⟶ N} {c : (pullback (𝟙 S)).obj L ⟶ N} :
    (pullback (𝟙 S)).map b ≫ a =
        (pullbackComp (𝟙 S) (𝟙 S)).hom.app L ≫
          (pullbackCongr (Category.comp_id (𝟙 S))).hom.app L ≫ c ↔
      b ≫ (pullbackId S).inv.app M ≫ a = c := by
  have h := congr_arg (fun t => NatTrans.app t L) (pseudofunctor_right_unitality (𝟙 S))
  simp -implicitDefEqProofs only [NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.rightUnitor_hom_app] at h
  have hb : (pullback (𝟙 S)).map b =
      (pullbackId S).hom.app _ ≫ b ≫ (pullbackId S).inv.app M :=
    ((Iso.eq_comp_inv ((pullbackId S).app M)).2 ((pullbackId S).hom.naturality b)).trans
      (Category.assoc _ _ _)
  have h' : (pullbackComp (𝟙 S) (𝟙 S)).hom.app L ≫
      (pullbackCongr (Category.comp_id (𝟙 S))).hom.app L = (pullbackId S).hom.app _ := by
    simp -implicitDefEqProofs [pullbackCongr] at h ⊢
    rw [← h]
    simp
  rw [hb, ← Category.assoc ((pullbackComp (𝟙 S) (𝟙 S)).hom.app L), h']
  simp -implicitDefEqProofs only [Category.assoc]
  exact cancel_epi _

end FurtherNotions.PullbackCoherence
