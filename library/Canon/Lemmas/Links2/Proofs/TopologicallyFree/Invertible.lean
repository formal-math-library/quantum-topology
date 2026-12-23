/-
Series that act by isomorphisms of topologically free modules.
-/
import Canon.Lemmas.Links2.Proofs.TopologicallyFree.Associator
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldQuantization.BraidedPair

/-!
# Series that act by isomorphisms of modules

A series in `U(g)^{⊗ 2}[[ℏ]]` or `U(g)^{⊗ 3}[[ℏ]]` acts on the tensor products of two or three
topologically free modules of the Lie algebra `g`.  On the tensor powers of the enveloping algebra
`U(g)[[ℏ]]` it acts by multiplication.  A series that gives isomorphisms of modules is therefore
invertible, and its coefficients are invariant.

## Main results

* `Published2.Links.TopologicallyFree.isUnit_of_associator`,
  `Published2.Links.TopologicallyFree.isUnit_of_braiding`: the series of an associativity
  constraint and of a braiding are invertible.
* `Published2.Links.TopologicallyFree.isInvariantSeries_of_braiding`: the series of a braiding has
  invariant coefficients.
-/

universe u

open CategoryTheory
open Canon.FiniteType Canon.FiniteType.BraidedPair Canon.FiniteType.EnvelopingPower
open Canon.FiniteType.TopologicallyFreeModule
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Published2.Links.TopologicallyFree

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- A series in `U(g)^{⊗ n}[[ℏ]]` is invertible if it acts bijectively on a module that maps to
`U(g)^{⊗ n}` with a vector over `1`, the action being the multiplication there. -/
private theorem isUnit_of_bijective {n : ℕ} {V : Type*} [AddCommGroup V] [Module k V]
    (a : EnvelopingPower k g n →ₐ[k] PowerSeries (Module.End k V)) {o : V → EnvelopingPower k g n}
    {e : V} (ho : ∀ u v, o (PowerSeries.coeff 0 (a u) v) = u * o v) (he : o e = 1)
    {Ψ : PowerSeries (EnvelopingPower k g n)}
    (hΨ : Function.Bijective (actSeries a Ψ 0 : Module.End k V)) : IsUnit Ψ := by
  have hm : ∀ u u' v, PowerSeries.coeff 0 (a (u * u')) v =
      PowerSeries.coeff 0 (a u) (PowerSeries.coeff 0 (a u') v) := fun u u' v => by
    rw [map_mul, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      Module.End.mul_apply]
  rw [actSeries, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at hΨ
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  set r := PowerSeries.coeff 0 Ψ
  obtain ⟨v, hv⟩ := hΨ.2 e
  have h₁ : r * o v = 1 := by
    rw [← ho, ← he]
    exact congrArg o hv
  have h₂ : PowerSeries.coeff 0 (a (o v * r)) e = e := hΨ.1 <| by
    refine (hm _ _ _).symm.trans ?_
    rw [← mul_assoc, h₁, one_mul]
  refine ⟨⟨r, o v, h₁, ?_⟩, rfl⟩
  have h₃ := ho (o v * r) e
  rwa [h₂, he, mul_one, eq_comm] at h₃

/-- The constant term of an isomorphism is bijective. -/
private theorem bijective_series_zero {X Y : TopologicallyFreeModule k g} (e : X ≅ Y) :
    Function.Bijective (e.hom.series 0) := by
  have h₁ := congrFun (congrArg Hom.series e.hom_inv_id) 0
  have h₂ := congrFun (congrArg Hom.series e.inv_hom_id) 0
  rw [comp_series, id_series, LinearSeries.comp, LinearSeries.const, if_pos rfl,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h₁ h₂
  exact Function.bijective_iff_has_inverse.2
    ⟨e.inv.series 0, LinearMap.congr_fun h₁, LinearMap.congr_fun h₂⟩

/-- The series of a braiding is invertible. -/
theorem isUnit_of_braiding {R : PowerSeries (EnvelopingPower k g 2)}
    {c : ∀ X Y : TopologicallyFreeModule k g, X.tensor Y ≅ Y.tensor X}
    (hc : ∀ X Y, (c X Y).hom.series = X.braidingSeries Y R) : IsUnit R := by
  have h := bijective_series_zero (c (regular k g) (regular k g))
  rw [hc] at h
  refine isUnit_of_bijective (pairAction (regular k g) (regular k g)) (o := outer)
    (e := (1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g))
    outer_regular (by rw [outer_tmul, map_one, map_one, one_mul]) ?_
  exact (Function.Bijective.of_comp_iff' (TensorProduct.comm k _ _).bijective _).1 h

/-- The series of an associativity constraint is invertible. -/
theorem isUnit_of_associator {Φ : PowerSeries (EnvelopingPower k g 3)}
    {α : ∀ X Y Z : TopologicallyFreeModule k g, (X.tensor Y).tensor Z ≅ X.tensor (Y.tensor Z)}
    (hα : ∀ X Y Z, (α X Y Z).hom.series = X.associatorSeries Y Z Φ) : IsUnit Φ := by
  have h := bijective_series_zero (α (regular k g) (regular k g) (regular k g))
  rw [hα] at h
  let o : Fin 3 → UniversalEnvelopingAlgebra k g →ₗ[k] EnvelopingPower k g 3 := fun j =>
    (single j).toLinearMap
  refine isUnit_of_bijective (tripleAction (regular k g) (regular k g) (regular k g))
    (o := tensorMul (tensorMul (o 0) (o 1)) (o 2))
    (e := ((1 : UniversalEnvelopingAlgebra k g) ⊗ₜ[k] (1 : UniversalEnvelopingAlgebra k g)) ⊗ₜ[k]
      (1 : UniversalEnvelopingAlgebra k g)) (fun u v => ?_) ?_ ?_
  · have ho : tensorMul (o 0) (tensorMul (o 1) (o 2)) ∘ₗ (TensorProduct.assoc k _ _ _).toLinearMap =
        tensorMul (tensorMul (o 0) (o 1)) (o 2) :=
      TensorProduct.ext_threefold fun a b c => (mul_assoc (o 0 a) (o 1 b) (o 2 c)).symm
    have h := tensorMul_associatorSeries_regular (PowerSeries.C u) 0 v
    rw [PowerSeries.coeff_zero_C, associatorSeries, actSeries, Finset.Nat.antidiagonal_zero,
      Finset.sum_singleton, PowerSeries.coeff_zero_C] at h
    exact (LinearMap.congr_fun ho _).symm.trans h
  · change single 0 1 * single 1 1 * single 2 1 = 1
    rw [map_one, map_one, map_one, one_mul, one_mul]
  · exact (Function.Bijective.of_comp_iff' (TensorProduct.assoc k _ _ _).bijective _).1 h

/-- The actions of a series on a tensor product of two official modules are the same. -/
theorem actSeries_pairAction (X Y : TopologicallyFreeLieModule k g)
    (R : PowerSeries (EnvelopingPower k g 2)) (N : ℕ) :
    actSeries ((ofOfficial X).pairAction (ofOfficial Y)) R N =
      PowerSeries.coeff N (TopologicallyFreeLieModule.actSeries₂ X Y R) := by
  rw [actSeries, pairAction_ofOfficial]
  exact (PowerSeries.coeff_extend _ R N).symm

/-- The series of a braiding has invariant coefficients, if the enveloping algebra is free. -/
theorem isInvariantSeries_of_braiding [Module.Free k (UniversalEnvelopingAlgebra k g)]
    {R : PowerSeries (EnvelopingPower k g 2)}
    {c : ∀ X Y : TopologicallyFreeModule k g, X.tensor Y ≅ Y.tensor X}
    (hc : ∀ X Y, (c X Y).hom.series = X.braidingSeries Y R) : IsInvariantSeries R := by
  intro n x
  let X := ofOfficial (TopologicallyFreeLieModule.regular k g)
  have hf : (c X X ≪≫ flipIso X X).hom.series = actSeries (pairAction X X) R := by
    refine (LinearSeries.comp_const _ _).trans (funext fun N => ?_)
    rw [hc]
    exact LinearMap.ext fun v => (TensorProduct.comm k X.space X.space).symm_apply_apply _
  have h : LinearSeries.comp ((X.tensor X).actionSeries x) (c X X ≪≫ flipIso X X).hom.series =
      LinearSeries.comp (c X X ≪≫ flipIso X X).hom.series ((X.tensor X).actionSeries x) :=
    (c X X ≪≫ flipIso X X).hom.comm x
  rw [hf, actionSeries_tensor_eq] at h
  have h₁ : actSeries (pairAction X X) (R * PowerSeries.C (∑ i, leg i x)) =
      actSeries (pairAction X X) (PowerSeries.C (∑ i, leg i x) * R) :=
    (actSeries_mul _ _ _).trans (h.trans (actSeries_mul _ _ _).symm)
  have h₂ := TopologicallyFreeLieModule.actSeries₂_regular_injective k g
    (PowerSeries.ext fun N => (actSeries_pairAction _ _ _ N).symm.trans
      ((congrFun h₁ N).trans (actSeries_pairAction _ _ _ N)))
  have h₃ := congrArg (PowerSeries.coeff n) h₂
  rw [PowerSeries.coeff_mul_C, PowerSeries.coeff_C_mul] at h₃
  exact h₃.symm

end Published2.Links.TopologicallyFree
