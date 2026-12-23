import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Flags.Products

/-!
# Classes between Tate twists, as extensions of any degree

A class of degree `2 d` between the Tate twists gives an extension of every degree, which is zero in
the degrees other than `2 d`. It is the product with the identity.

## Main definitions

* `WebsterWilliamson.QuotientStack.TwistClasses.toExt`: the extension.

## Main results

* `WebsterWilliamson.QuotientStack.Classes.product_single`: the product with a morphism.
-/

universe w

open CategoryTheory Abelian StatementNotions.EtaleCohomology

noncomputable section

namespace WebsterWilliamson.QuotientStack

open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F]
  [Algebra k F] [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {d n : ℕ} (z : TwistClasses F ℓ S d) {b : ℤ}

/-- The extension of the degree `n` by a given twist, which is zero unless `n = 2 d`. -/
def TwistClasses.toExt (z : TwistClasses F ℓ S d) (b : ℤ) (n : ℕ) :
    Ext (C := Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])) (constantSheaf F ℓ ∅ (b - d))
      (constantSheaf F ℓ ∅ b) n :=
  Classes.product z (Classes.unit F ℓ S (b - d)) b n

theorem TwistClasses.toExt_eq_zero (h : 2 * d ≠ n) : z.toExt b n = 0 := by
  obtain h' | h' := lt_or_ge n (2 * d)
  · exact Classes.product_apply_of_lt _ h' _
  · refine Classes.product_apply_eq_zero z (sub_add_cancel b _) (Nat.sub_add_cancel h') ?_
    exact Classes.single_apply_of_ne _ (.inr (by omega))

/-- The inverse image for a smooth map. -/
theorem TwistClasses.twistMap_toExt {φ : Map T S} (hφ : φ.IsSmooth) :
    twistMap @hφ (b - d) b n (z.toExt b n) = (z.pull @hφ).toExt b n := by
  have h := congrFun (congrFun (Classes.pull_product @hφ z _ (Classes.unit F ℓ S (b - d))) b) n
  rw [Classes.pull_unit, ← Classes.comap_product, Classes.pull_apply, Classes.comap_apply] at h
  have h' := (extMap_refl ..).symm.trans h
  refine (twistMap_apply @hφ _).trans
    ((congrArg (fun y ↦ (Ext.mk₀ _).comp y (zero_add n)) h').trans ?_)
  rw [Ext.mk₀_comp_mk₀_assoc, Iso.inv_hom_id, Ext.mk₀_id_comp]
  rfl

/-- The product with a morphism. -/
theorem Classes.product_single {X : Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ])}
    (u : X ⟶ constantSheaf F ℓ ∅ (b - d)) :
    product z (single (Ext.mk₀ u)) b n = (Ext.mk₀ u).comp (z.toExt b n) (zero_add n) := by
  have h : single (Ext.mk₀ u) = comap u (unit F ℓ S (b - d)) := by
    rw [Classes.unit, comap_single, Ext.mk₀_comp_mk₀, Category.comp_id]
  rw [h, ← comap_product]
  rfl

end WebsterWilliamson.QuotientStack
