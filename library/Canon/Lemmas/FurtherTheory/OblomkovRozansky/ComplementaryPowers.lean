/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.OblomkovRozansky.FreeHilbertBundle
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

/-!
# Complementary exterior powers of the tautological bundle

A form of top degree contracts the exterior powers of the fibre `V` of the tautological bundle to
those of its dual in the complementary degrees.  So with the determinant of the dual bundle `ℬ` the
`k`-th exterior power of the tautological bundle is the `(n - k)`-th exterior power of `ℬ`, with the
actions of `B × T_sc`.

## Main results

* `FurtherTheory.ComplementaryPowers.fibrePowerRep`: the exterior powers of the fibre `V`.
* `FurtherTheory.ComplementaryPowers.nonempty_complement_iso`: the isomorphism for the products of a
  periodic complex with the bundles.
-/

noncomputable section

open CategoryTheory MatrixFactorization Module OblomkovRozansky
open OblomkovRozansky.FreeTriple (functions)
open scoped TensorProduct

namespace FurtherTheory.ComplementaryPowers

variable {n k l : ℕ}

/-! ### Exterior powers of complementary degrees -/

/-- The pairing of the exterior powers of a space with those of its dual is perfect. -/
theorem bijective_pairingDual (n l : ℕ) :
    Function.Bijective (exteriorPower.pairingDual ℂ (Fin n → ℂ) l) := by
  classical
  let b := Pi.basisFun ℂ (Fin n)
  have := Fintype.ofFinite (Set.powersetCard (Fin n) l)
  let B := b.dualBasis.exteriorPower l
  let C := (b.exteriorPower l).dualBasis
  have h : exteriorPower.pairingDual ℂ (Fin n → ℂ) l = (B.equiv C (Equiv.refl _)).toLinearMap :=
    B.ext fun s => by
      rw [LinearEquiv.coe_coe, Basis.equiv_apply, Equiv.refl_apply, exteriorPower.basis_apply,
        Basis.coe_dualBasis, Basis.coe_dualBasis, exteriorPower.basis_coord]
      rfl
  rw [h]
  exact (B.equiv C (Equiv.refl _)).bijective

/-- The product of two exterior powers of complementary degrees. -/
def topWedge (h : k + l = n) :
    ⋀[ℂ]^k (Fin n → ℂ) →ₗ[ℂ] ⋀[ℂ]^l (Fin n → ℂ) →ₗ[ℂ] ⋀[ℂ]^n (Fin n → ℂ) :=
  LinearMap.mk₂ ℂ (fun x y => ⟨x.1 * y.1, by
      have := Submodule.mul_mem_mul x.2 y.2
      rwa [← pow_add, h] at this⟩)
    (fun _ _ _ => Subtype.ext (add_mul _ _ _)) (fun _ _ _ => Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ => Subtype.ext (mul_add _ _ _)) fun _ _ _ => Subtype.ext (mul_smul_comm _ _ _)

theorem coe_exteriorPower_map (k : ℕ) (g : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ)
    (x : ⋀[ℂ]^k (Fin n → ℂ)) :
    (exteriorPower.map k g x : ExteriorAlgebra ℂ (Fin n → ℂ)) = ExteriorAlgebra.map g x :=
  LinearMap.congr_fun (f := (⋀[ℂ]^k (Fin n → ℂ)).subtype ∘ₗ exteriorPower.map k g)
    (g := (ExteriorAlgebra.map g).toLinearMap ∘ₗ (⋀[ℂ]^k (Fin n → ℂ)).subtype)
    (exteriorPower.linearMap_ext (AlternatingMap.ext fun v => by
      simp [exteriorPower.ιMulti_apply_coe])) x

theorem topWedge_map (h : k + l = n) (g : (Fin n → ℂ) →ₗ[ℂ] Fin n → ℂ) (x : ⋀[ℂ]^k (Fin n → ℂ))
    (y : ⋀[ℂ]^l (Fin n → ℂ)) : topWedge h (exteriorPower.map k g x) (exteriorPower.map l g y) =
      exteriorPower.map n g (topWedge h x y) := by
  refine Subtype.ext ?_
  rw [coe_exteriorPower_map]
  show (exteriorPower.map k g x : ExteriorAlgebra ℂ (Fin n → ℂ)) * (exteriorPower.map l g y).1 =
    ExteriorAlgebra.map g (x.1 * y.1)
  rw [map_mul, coe_exteriorPower_map, coe_exteriorPower_map]

/-- The product is a perfect pairing. -/
theorem eq_zero_of_topWedge (h : k + l = n) {x : ⋀[ℂ]^k (Fin n → ℂ)}
    (hx : ∀ y, topWedge h x y = 0) : x = 0 := by
  classical
  let b := Pi.basisFun ℂ (Fin n)
  refine (b.exteriorPower k).forall_coord_eq_zero_iff.1 fun s => ?_
  have hs : (s.valᶜ).card = l := by
    rw [Finset.card_compl, Fintype.card_fin, s.2]
    omega
  let t : Set.powersetCard (Fin n) l := ⟨s.valᶜ, hs⟩
  have hst : Disjoint s.val t.val := disjoint_compl_right
  have e : (x : ExteriorAlgebra ℂ (Fin n → ℂ)) * b.ExteriorAlgebra t = 0 := by
    rw [ExteriorAlgebra.basis_eq_coe_basis]
    exact congrArg Subtype.val (hx (b.exteriorPower l t))
  have hsum : (x : ExteriorAlgebra ℂ (Fin n → ℂ)) =
      ∑ u, (b.exteriorPower k).repr x u • b.ExteriorAlgebra (u : Finset (Fin n)) := by
    conv_lhs => rw [← (b.exteriorPower k).sum_repr x]
    rw [AddSubmonoidClass.coe_finsetSum]
    exact Finset.sum_congr rfl fun u _ => by
      rw [ExteriorAlgebra.basis_eq_coe_basis]
      rfl
  rw [hsum, Finset.sum_mul, Finset.sum_eq_single s, smul_mul_assoc,
    ExteriorAlgebra.basis_mul_of_disjoint b s t hst] at e
  · rw [smul_eq_zero, smul_eq_zero_iff_eq] at e
    exact e.resolve_right (b.ExteriorAlgebra.ne_zero _)
  · intro u _ hu
    rw [smul_mul_assoc, ExteriorAlgebra.basis_mul_of_not_disjoint, smul_zero]
    exact fun hut => hu (Subtype.ext (Finset.eq_of_subset_of_card_le
      (disjoint_compl_right_iff.1 hut) (s.2.trans u.2.symm).le))
  · exact fun h => absurd (Finset.mem_univ s) h

/-- The contraction of a form `ω` of top degree with `x`: the functional `y ↦ ⟨ω, x ∧ y⟩`. -/
def contraction (h : k + l = n) : ⋀[ℂ]^n (Dual ℂ (Fin n → ℂ)) ⊗[ℂ] ⋀[ℂ]^k (Fin n → ℂ) →ₗ[ℂ]
    Dual ℂ (⋀[ℂ]^l (Fin n → ℂ)) :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun ω x => exteriorPower.pairingDual ℂ (Fin n → ℂ) n ω ∘ₗ topWedge h x)
    (fun _ _ _ => by rw [map_add, LinearMap.add_comp])
    (fun _ _ _ => by rw [map_smul, LinearMap.smul_comp])
    (fun _ _ _ => by rw [map_add, LinearMap.comp_add])
    fun _ _ _ => by rw [map_smul, LinearMap.comp_smul])

theorem contraction_tmul (h : k + l = n) (ω : ⋀[ℂ]^n (Dual ℂ (Fin n → ℂ)))
    (x : ⋀[ℂ]^k (Fin n → ℂ)) (y : ⋀[ℂ]^l (Fin n → ℂ)) :
    contraction h (ω ⊗ₜ x) y = exteriorPower.pairingDual ℂ (Fin n → ℂ) n ω (topWedge h x y) :=
  rfl

theorem bijective_contraction (h : k + l = n) : Function.Bijective (contraction h) := by
  have h₁ : finrank ℂ (⋀[ℂ]^n (Dual ℂ (Fin n → ℂ))) = 1 := by
    rw [exteriorPower.finrank_eq, Subspace.dual_finrank_eq, finrank_fin_fun, Nat.choose_self]
  have h₂ : finrank ℂ (⋀[ℂ]^n (Fin n → ℂ)) = 1 := by
    rw [exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_self]
  have hr : finrank ℂ (⋀[ℂ]^n (Dual ℂ (Fin n → ℂ)) ⊗[ℂ] ⋀[ℂ]^k (Fin n → ℂ)) =
      finrank ℂ (Dual ℂ (⋀[ℂ]^l (Fin n → ℂ))) := by
    rw [finrank_tensorProduct, h₁, one_mul, Subspace.dual_finrank_eq, exteriorPower.finrank_eq,
      exteriorPower.finrank_eq, finrank_fin_fun, Nat.choose_symm_of_eq_add h.symm]
  suffices hi : Function.Injective (contraction h) by
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (V := ⋀[ℂ]^n (Dual ℂ (Fin n → ℂ)) ⊗[ℂ] ⋀[ℂ]^k (Fin n → ℂ)) hr).1 hi⟩
  have := nontrivial_of_finrank_eq_succ (n := 0) h₁
  obtain ⟨ω, hω⟩ := exists_ne (0 : ⋀[ℂ]^n (Dual ℂ (Fin n → ℂ)))
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  obtain ⟨x, rfl⟩ : ∃ x, z = ω ⊗ₜ x := by
    clear hz
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
    | tmul u x =>
      obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' ω hω).1 h₁ u
      exact ⟨c • x, TensorProduct.smul_tmul _ _ _⟩
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, (TensorProduct.tmul_add _ _ _).symm⟩
  suffices hx : ∀ y, topWedge h x y = 0 by
    rw [eq_zero_of_topWedge h hx, TensorProduct.tmul_zero]
  intro y
  by_contra hy
  refine hω ((bijective_pairingDual n n).1 (LinearMap.ext fun u => ?_))
  obtain ⟨c, rfl⟩ := (finrank_eq_one_iff_of_nonzero' _ hy).1 h₂ u
  rw [map_smul, ← contraction_tmul, hz, map_zero]
  simp

/-- The forms of top degree times the `k`-th exterior power of a space are the exterior power of the
complementary degree of its dual. -/
def complementEquiv (h : k + l = n) :
    ⋀[ℂ]^n (Dual ℂ (Fin n → ℂ)) ⊗[ℂ] ⋀[ℂ]^k (Fin n → ℂ) ≃ₗ[ℂ] ⋀[ℂ]^l (Dual ℂ (Fin n → ℂ)) :=
  (LinearEquiv.ofBijective _ (bijective_contraction h)).trans
    (LinearEquiv.ofBijective _ (bijective_pairingDual n l)).symm

theorem pairingDual_complementEquiv (h : k + l = n)
    (z : ⋀[ℂ]^n (Dual ℂ (Fin n → ℂ)) ⊗[ℂ] ⋀[ℂ]^k (Fin n → ℂ)) :
    exteriorPower.pairingDual ℂ (Fin n → ℂ) l (complementEquiv h z) = contraction h z :=
  (LinearEquiv.ofBijective _ (bijective_pairingDual n l)).apply_symm_apply _

/-! ### The exterior powers of the fibre -/

/-- The action of `B × T_sc` on the `k`-th exterior power of the fibre `V` of the tautological
bundle. -/
def fibrePowerRep (n k : ℕ) :
    Representation ℂ (EquivGroup Unit n 1) (⋀[ℂ]^k (Fin n → ℂ)) where
  toFun h := exteriorPower.map k (tautologicalRep n h)
  map_one' := by rw [map_one]; exact exteriorPower.map_id
  map_mul' g h := by rw [map_mul]; exact exteriorPower.map_comp _ _

theorem isRationalRep_fibrePowerRep (n k : ℕ) :
    IsRationalRep unitFunctions (fibrePowerRep n k) := by
  intro x
  have hspan : x ∈ Submodule.span ℂ (Set.range (exteriorPower.ιMulti ℂ k)) := by
    rw [exteriorPower.ιMulti_span]
    trivial
  induction hspan using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, rfl⟩ := hy
    let b := Pi.basisFun ℂ (Fin n)
    convert Submodule.sum_mem (regularMaps (equivGroupRing unitFunctions n 1) (⋀[ℂ]^k (Fin n → ℂ)))
      fun (r : Fin k → Fin n) (_ : r ∈ Finset.univ) =>
        smul_vec_mem_regularMaps (R := equivGroupRing unitFunctions n 1)
          (Subalgebra.prod_mem _ fun i (_ : i ∈ Finset.univ) =>
            regularMaps_complex.1 (linearMap_comp_mem_regularMaps (b.coord (r i))
              (isRationalRep_tautologicalRep (v i))))
          (exteriorPower.ιMulti ℂ k fun i => b (r i)) using 1
    funext h
    simp only [fibrePowerRep, MonoidHom.coe_mk, OneHom.coe_mk, exteriorPower.map_apply_ιMulti,
      Finset.sum_apply, Finset.prod_apply]
    conv_lhs => rw [show (⇑(tautologicalRep n h) ∘ v) =
      fun i => ∑ l, b.coord l (tautologicalRep n h (v i)) • b l from
        funext fun i => (b.sum_repr _).symm]
    show (exteriorPower.ιMulti ℂ k).toMultilinearMap _ = _
    rw [MultilinearMap.map_sum]
    exact Finset.sum_congr rfl fun r _ => by
      rw [MultilinearMap.map_smul_univ]
      rfl
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => simpa [Pi.add_def] using add_mem hy hz
  | smul c y _ hy => simpa [Pi.smul_def] using Submodule.smul_mem _ c hy

/-- The exterior powers of the dual bundle pair invariantly with those of the bundle. -/
theorem pairingDual_exteriorDualRep (k : ℕ) (h : EquivGroup Unit n 1)
    (x : ⋀[ℂ]^k (Dual ℂ (Fin n → ℂ))) (y : ⋀[ℂ]^k (Fin n → ℂ)) :
    exteriorPower.pairingDual ℂ (Fin n → ℂ) k (exteriorDualRep n k h x) (fibrePowerRep n k h y) =
      exteriorPower.pairingDual ℂ (Fin n → ℂ) k x y := by
  have key : ((exteriorPower.pairingDual ℂ (Fin n → ℂ) k).compl₂ (fibrePowerRep n k h)) ∘ₗ
      exteriorDualRep n k h = exteriorPower.pairingDual ℂ (Fin n → ℂ) k := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun f => ?_)
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp [exteriorDualRep, fibrePowerRep, exteriorPower.pairingDual_ιMulti_ιMulti,
      Dual.transpose_apply]
  exact LinearMap.congr_fun (LinearMap.congr_fun key x) y

theorem complementEquiv_rep (h : k + l = n) (g : EquivGroup Unit n 1)
    (ω : ⋀[ℂ]^n (Dual ℂ (Fin n → ℂ))) (x : ⋀[ℂ]^k (Fin n → ℂ)) :
    complementEquiv h (exteriorDualRep n n g ω ⊗ₜ fibrePowerRep n k g x) =
      exteriorDualRep n l g (complementEquiv h (ω ⊗ₜ x)) := by
  refine (bijective_pairingDual n l).1 (LinearMap.ext fun y => ?_)
  obtain ⟨y, rfl⟩ : ∃ y', fibrePowerRep n l g y' = y :=
    ⟨fibrePowerRep n l g⁻¹ y, Representation.self_inv_apply _ _ _⟩
  rw [pairingDual_complementEquiv, pairingDual_exteriorDualRep, pairingDual_complementEquiv,
    contraction_tmul, contraction_tmul, ← pairingDual_exteriorDualRep n g ω (topWedge h x y)]
  exact congrArg _ (topWedge_map h (tautologicalRep n g) x y)

/-! ### Products of a complex with the bundles -/

/-- The products with two bundles are that with a third, if the fibres multiply to its fibre. -/
theorem nonempty_tensorRep_iso (P : PeriodicComplex n) {U U' U'' : Type} [AddCommGroup U]
    [Module ℂ U] [AddCommGroup U'] [Module ℂ U'] [AddCommGroup U''] [Module ℂ U'']
    {ρ : Representation ℂ (EquivGroup Unit n 1) U} (hρ : IsRationalRep unitFunctions ρ)
    {σ : Representation ℂ (EquivGroup Unit n 1) U'} (hσ : IsRationalRep unitFunctions σ)
    {τ : Representation ℂ (EquivGroup Unit n 1) U''} (hτ : IsRationalRep unitFunctions τ)
    (e : U ⊗[ℂ] U' ≃ₗ[ℂ] U'') (he : ∀ h u u', e (ρ h u ⊗ₜ σ h u') = τ h (e (u ⊗ₜ u'))) :
    Nonempty ((P.tensorRep ρ hρ).tensorRep σ hσ ≅ P.tensorRep τ hτ) := by
  let E : (P.carrier ⊗[ℂ] U) ⊗[ℂ] U' ≃ₗ[functions n] P.carrier ⊗[ℂ] U'' :=
    (TensorProduct.AlgebraTensorModule.assoc ℂ ℂ (functions n) P.carrier U U').trans
      (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl (functions n) P.carrier) e)
  have hE : ∀ m u u', E ((m ⊗ₜ u) ⊗ₜ u') = m ⊗ₜ e (u ⊗ₜ u') := fun _ _ _ => rfl
  have h₁ : ∀ h z, E (((P.tensorRep ρ hρ).tensorRep σ hσ).rep h z) =
      (P.tensorRep τ hτ).rep h (E z) := fun h => LinearMap.congr_fun
    (f := E.toLinearMap.restrictScalars ℂ ∘ₗ (P.rep.tprod ρ).tprod σ h)
    (g := P.rep.tprod τ h ∘ₗ E.toLinearMap.restrictScalars ℂ)
    (TensorProduct.ext_threefold fun m u u' => by simp [hE, he])
  have h₂ : ∀ f : P.carrier →ₗ[functions n] P.carrier, ∀ z,
      E (TensorProduct.AlgebraTensorModule.map
        (TensorProduct.AlgebraTensorModule.map f LinearMap.id) LinearMap.id z) =
      TensorProduct.AlgebraTensorModule.map f LinearMap.id (E z) := fun f => LinearMap.congr_fun
    (f := (E.toLinearMap ∘ₗ TensorProduct.AlgebraTensorModule.map
      (TensorProduct.AlgebraTensorModule.map f LinearMap.id) LinearMap.id).restrictScalars ℂ)
    (g := (TensorProduct.AlgebraTensorModule.map f LinearMap.id ∘ₗ
      E.toLinearMap).restrictScalars ℂ)
    (TensorProduct.ext_threefold fun m u u' => by simp [hE])
  exact ⟨{
    hom := ⟨E.toLinearMap, h₁, h₂ P.sign, h₂ P.differential⟩
    inv := ⟨E.symm.toLinearMap,
      fun h z => E.symm_apply_eq.2 (by
        rw [h₁]; exact congrArg _ (E.apply_symm_apply z).symm),
      fun z => E.symm_apply_eq.2 ((congrArg _ (E.apply_symm_apply z).symm).trans (h₂ _ _).symm),
      fun z => E.symm_apply_eq.2 ((congrArg _ (E.apply_symm_apply z).symm).trans (h₂ _ _).symm)⟩
    hom_inv_id := PeriodicComplex.Hom.ext (LinearMap.ext E.symm_apply_apply)
    inv_hom_id := PeriodicComplex.Hom.ext (LinearMap.ext E.apply_symm_apply) }⟩

/-- **Complementary exterior powers.** With the determinant of its dual `ℬ`, the exterior powers of
the tautological bundle are those of `ℬ` in the complementary degrees. -/
theorem nonempty_complement_iso (P : PeriodicComplex n) (h : k + l = n) :
    Nonempty ((P.tensorExteriorDual n).tensorRep (fibrePowerRep n k)
      (isRationalRep_fibrePowerRep n k) ≅ P.tensorExteriorDual l) :=
  nonempty_tensorRep_iso P (isRationalRep_exteriorDualRep n) (isRationalRep_fibrePowerRep n k)
    (isRationalRep_exteriorDualRep l) (complementEquiv h) (complementEquiv_rep h)

end FurtherTheory.ComplementaryPowers
