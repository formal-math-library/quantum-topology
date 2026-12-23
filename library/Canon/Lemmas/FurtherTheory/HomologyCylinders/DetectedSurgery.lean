/-
A Y-surgery on the product that representations in the Heisenberg group detect.
-/
import Canon.Lemmas.FiniteTypeFoundations.FiniteType.LinkingInvariance
import Canon.Lemmas.FurtherTheory.HomologyCylinders.ProductSurgery
import Canon.Lemmas.FurtherTheory.HomologyCylinders.StackedTransport
import Canon.Lemmas.FurtherTheory.HomologyCylinders.SurgeryInvariant

/-!
# A Y-surgery on the product that Heisenberg representations detect

In genus three and more a surgery on the product along a Y-clasper with independent leaves gives a
homology cylinder none of whose powers has the same extendable representations of the boundary in
the integral Heisenberg group as the product.

## Main results

* `FurtherTheory.HomologyCylinders.exists_ySurgery_not_extendsTo`: the surgery and the
  representation.
* `FurtherTheory.HomologyCylinders.exists_isYGraphSurgery_not_extendsTo`: the first power.
-/

open FiniteTypeFoundations CylinderLie
open scoped commutatorElement

noncomputable section

namespace FurtherTheory.HomologyCylinders

variable {g : ℕ}

/-- **A Y-surgery on the product and a representation in the integral Heisenberg group** that
extends to the product, but to no power of the result. -/
theorem exists_ySurgery_not_extendsTo (hg : 3 ≤ g) :
    ∃ (N : Cobordism g g) (hN : N.IsHomologyCylinder)
      (θ : PathTransport (modelSurface g g) HeisenbergInt),
      (Cobordism.identity g).IsYGraphSurgery N ∧ ExtendsTo θ (Cobordism.identity g) ∧
        ∀ n : ℕ, n ≠ 0 → ∀ K : Cobordism g g, Quot.mk _ K = (Cylinder.mk N hN ^ n).1 →
          ¬ ExtendsTo θ K := by
  obtain ⟨N, hN, hY⟩ := exists_productSurgery hg
  obtain ⟨τ, p, w, hτ, hw⟩ := hY HeisenbergInt commutator_commutator_heisenberg ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
  have hcyl := YkEquivalent.isHomologyCylinder (k := 1)
    (.rel _ _ ⟨_, _, rfl, rfl, Cobordism.IsYGraphSurgery.isYkSurgery_one hN⟩)
    (Cobordism.firstHomologyMap_identity_ends g)
  refine ⟨N, hcyl, productTransport (τ 0), hN, extendsTo_identity _, fun n hn K hK ⟨t, ht⟩ => hn ?_⟩
  have hend : ∀ j : C(standardSurface g, modelSurface g g), (∀ q, (productParam g (j q)).1 = q) →
      t.comap (K.param.comp j) = τ 0 := fun j hj => PathTransport.ext' fun v =>
    (congrArg (fun θ : PathTransport (modelSurface g g) HeisenbergInt =>
      θ.toFun (v.map j.continuous)) ht).trans ((τ 0).toFun_congr _ _ fun s => hj (v s))
  obtain ⟨l, hl⟩ := exists_gauge_top_pow (by omega)
    (lowerCentralSeries_two_eq_bot commutator_commutator_heisenberg) (x := Cylinder.mk N hcyl) rfl
    (τ := fun n => τ n) (fun n => hτ n) n hK
    (hend _ fun q => congrArg Prod.fst (productParam_bottom q))
  have h1 := congrArg (fun θ => θ.toFun w)
    ((hend _ fun q => congrArg Prod.fst (productParam_top q)).symm.trans hl)
  have h2 : ∀ n : ℕ, ⁅(⟨1, 0, 0⟩ : HeisenbergInt), (⟨0, 1, 0⟩ : HeisenbergInt)⁆ ^ n =
      (⟨0, 0, n⟩ : HeisenbergInt) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ, ih, commutatorElement_def]
      ext <;> simp [HeisenbergInt.mul_a, HeisenbergInt.mul_b, HeisenbergInt.mul_c,
        HeisenbergInt.inv_a, HeisenbergInt.inv_b, HeisenbergInt.inv_c]
  rw [PathTransport.gauge_toFun, hw, hw, zpow_zero, zpow_natCast, h2, eq_comm, mul_assoc,
    inv_mul_eq_one, eq_comm, mul_eq_right] at h1
  simpa [HeisenbergInt.one_c] using congrArg HeisenbergInt.c h1

/-- **One surgery along a Y-graph** after which a representation in the integral Heisenberg group no
longer extends. -/
theorem exists_isYGraphSurgery_not_extendsTo (hg : 3 ≤ g) :
    ∃ (N : Cobordism g g) (θ : PathTransport (modelSurface g g) HeisenbergInt),
      (Cobordism.identity g).IsYGraphSurgery N ∧ ExtendsTo θ (Cobordism.identity g) ∧
        ¬ ExtendsTo θ N := by
  obtain ⟨N, hN, θ, h, h1, h2⟩ := exists_ySurgery_not_extendsTo hg
  exact ⟨N, θ, h, h1, h2 1 one_ne_zero N (by rw [pow_one]; rfl)⟩

end FurtherTheory.HomologyCylinders

end
