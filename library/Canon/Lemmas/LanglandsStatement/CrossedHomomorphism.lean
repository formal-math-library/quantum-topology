import Canon.ClassicalLanglands.BunBorel
import Canon.ClassicalLanglands.Pinning

/-!
# Crossed homomorphisms on a Borel subgroup

A crossed homomorphism that is not zero determines its character.  If it vanishes on the torus and
has derivative `1` at the vector of a root, the character is that root on the torus.

## Main results

* `HopfAlgebra.comul_eq_of_crossed`
* `HopfAlgebra.Pinning.torus_eq_single_of_crossed`
-/

noncomputable section

open scoped TensorProduct
open Coalgebra (comul counit)

universe u

namespace HopfAlgebra

/-- The multiplier of a non-zero crossed homomorphism is a character. -/
theorem comul_eq_of_crossed {k A : Type u} [Field k] [CommRing A] [Bialgebra k A] {ξ a : A}
    (hc : comul (R := k) a = ξ ⊗ₜ[k] a + a ⊗ₜ[k] 1) (ha : a ≠ 0) :
    comul (R := k) ξ = ξ ⊗ₜ[k] ξ := by
  have h := Coalgebra.coassoc_apply (R := k) a
  simp only [hc, map_add, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, Bialgebra.comul_one,
    Algebra.TensorProduct.one_def, TensorProduct.tmul_add, TensorProduct.add_tmul,
    TensorProduct.assoc_tmul] at h
  have h1 : TensorProduct.assoc k A A A (comul (R := k) ξ ⊗ₜ[k] a) =
      TensorProduct.assoc k A A A ((ξ ⊗ₜ[k] ξ) ⊗ₜ[k] a) := by
    rw [TensorProduct.assoc_tmul]
    linear_combination (norm := abel) h
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero k ha
  have h2 := congrArg ((TensorProduct.rid k (A ⊗[k] A)).toLinearMap ∘ₗ φ.lTensor (A ⊗[k] A))
    ((TensorProduct.assoc k A A A).injective h1)
  simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul] at h2
  exact (smul_right_injective _ hφ) h2

section Characters

variable (k : Type u) [Field k] [IsAlgClosed k] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X]

omit [Module.Finite ℤ X] in
/-- The points of a split torus separate its characters. -/
theorem eq_of_forall_torus_point {x y : X}
    (h : ∀ s : Multiplicative X →* k, s (Multiplicative.ofAdd x) = s (Multiplicative.ofAdd y)) :
    x = y := by
  classical
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℤ (sub_ne_zero.mpr hne)
  have hm : (φ (x - y)).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hφ
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    (((Polynomial.X ^ (φ (x - y)).natAbs - Polynomial.C 1 : Polynomial k).roots.toFinset) ∪ {0})
  rw [Finset.mem_union, not_or, Finset.mem_singleton] at hc
  have hne' := Polynomial.X_pow_sub_C_ne_zero (Nat.pos_of_ne_zero hm) (1 : k)
  let a : kˣ := Units.mk0 c hc.2
  have h1 := h ((Units.coeHom k).comp ((zpowersHom kˣ a).comp φ.toAddMonoidHom.toMultiplicative))
  simp only [MonoidHom.comp_apply, AddMonoidHom.toMultiplicative_apply_apply, toAdd_ofAdd,
    LinearMap.toAddMonoidHom_coe, zpowersHom_apply, Units.coeHom_apply] at h1
  have h2 : a ^ φ (x - y) = 1 := by
    rw [map_sub, zpow_sub, Units.ext h1, mul_inv_cancel]
  have h3 : a ^ (φ (x - y)).natAbs = 1 := by
    rcases Int.natAbs_eq (φ (x - y)) with e | e
    · rw [e, zpow_natCast] at h2
      exact h2
    · rw [e, zpow_neg, zpow_natCast, inv_eq_one] at h2
      exact h2
  refine hc.1 (Multiset.mem_toFinset.2 ((Polynomial.mem_roots hne').2 ?_))
  have h4 := congrArg Units.val h3
  simp [a, Polynomial.IsRoot] at h4 ⊢
  rw [h4, sub_self]

end Characters

namespace Pinning

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X)

/-- The multiplier of a crossed homomorphism that vanishes on the torus and has derivative `1` at
the vector of `α` is `α` on the torus. -/
theorem torus_eq_single_of_crossed {α : X} {ξ a : H ⧸ P.borel}
    (hc : comul (R := k) a = ξ ⊗ₜ[k] a + a ⊗ₜ[k] 1)
    (h0 : Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
      P.borel_le_ker_torus a = 0)
    (hn : ∀ b : H, Ideal.Quotient.mk P.borel b = a →
      PointDerivation.toForm k H (P.rootVector α) b = 1) :
    Ideal.Quotient.liftₐ P.borel (P.torus : H →ₐ[k] AddMonoidAlgebra k X)
      P.borel_le_ker_torus ξ = AddMonoidAlgebra.single α 1 := by
  let τ : H ⧸ P.borel →ₐ[k] AddMonoidAlgebra k X := Ideal.Quotient.liftₐ P.borel
    (P.torus : H →ₐ[k] AddMonoidAlgebra k X) P.borel_le_ker_torus
  have hτ : ∀ y : H, τ (Ideal.Quotient.mk P.borel y) = P.torus y := fun _ => rfl
  have hmk : ∀ y : H, comul (R := k) (Ideal.Quotient.mk P.borel y) =
      TensorProduct.map (Ideal.Quotient.mkₐ k P.borel).toLinearMap
        (Ideal.Quotient.mkₐ k P.borel).toLinearMap (comul (R := k) y) := fun y =>
    (CoalgHomClass.map_comp_comul_apply
      (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) y).symm
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a
  have ha : a ≠ 0 := fun h => by
    have := hn 0 ((map_zero _).trans h.symm)
    rw [map_zero] at this
    exact zero_ne_one this
  have hεa : counit (R := k) a = 0 := by
    subst hb
    rw [hτ] at h0
    have := congrArg (counit (R := k)) h0
    rw [map_zero, CoalgHomClass.counit_comp_apply] at this
    exact (CoalgHomClass.counit_comp_apply
      (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) b).trans this
  have hεξ : counit (R := k) ξ = 1 := by
    have e := Coalgebra.rTensor_counit_comul (R := k) a
    rw [hc, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hεa,
      TensorProduct.zero_tmul, add_zero] at e
    have e' := congrArg (TensorProduct.lid k _) e
    rw [TensorProduct.lid_tmul, TensorProduct.lid_tmul] at e'
    exact smul_left_injective k ha e'
  have hξ := comul_eq_of_crossed hc ha
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective ξ
  have hg : IsGroupLikeElem k (τ ξ) := by
    refine ⟨?_, ?_⟩
    · rw [← hx, hτ, CoalgHomClass.counit_comp_apply]
      exact (CoalgHomClass.counit_comp_apply
        (Bialgebra.Quotient.mkBialgHom (R := k) P.borel) x).symm.trans
          ((congrArg (counit (R := k)) hx).trans hεξ)
    · have e := congrArg (TensorProduct.map τ.toLinearMap τ.toLinearMap) hξ
      rw [← hx, hmk, ← LinearMap.comp_apply, ← TensorProduct.map_comp] at e
      rw [← hx, hτ, ← CoalgHomClass.map_comp_comul_apply P.torus x]
      exact e
  obtain ⟨β, hβ⟩ := AddMonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.1 hg
  refine hβ.symm.trans (congrArg (AddMonoidAlgebra.single · 1) (Eq.symm ?_))
  refine eq_of_forall_torus_point k fun s => ?_
  let g := P.torusPoint s
  let g₀ : H ⧸ P.borel →ₐ[k] k := (AddMonoidAlgebra.lift k k X s).comp τ
  let g₁ : H ⧸ P.borel →ₐ[k] k := pointInv g₀
  have hgξ : g₀ ξ = s (Multiplicative.ofAdd β) := by
    show AddMonoidAlgebra.lift k k X s (τ ξ) = _
    rw [← hβ]
    simp
  have hga : g₀ a = 0 := by
    show AddMonoidAlgebra.lift k k X s (τ a) = _
    rw [show τ a = 0 from h0, map_zero]
  have hinv : g₁ a = 0 := by
    have e := congrArg (fun f : WithConv (H ⧸ P.borel →ₐ[k] k) => f.ofConv a)
      (show WithConv.toConv g₀ * WithConv.toConv g₁ = 1 from mul_inv_cancel _)
    simp [AlgHom.convMul_apply, AlgHom.convOne_def, hc, hga, hgξ, hεa] at e
    exact e.resolve_left fun h =>
      (IsUnit.map s (Group.isUnit (Multiplicative.ofAdd β))).ne_zero h
  have hr : ∀ y, Ideal.Quotient.mk P.borel (rightShift (pointInv g) y) =
      rightShift g₁ (Ideal.Quotient.mk P.borel y) := fun y => by
    simp only [rightShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hmk]
    induction comul (R := k) y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q =>
      simp [g₁, g₀, g, τ, pointInv, BorelTorus.torusPoint, Algebra.smul_def]
      rfl
  have hl : ∀ y, Ideal.Quotient.mk P.borel (leftShift g y) =
      leftShift g₀ (Ideal.Quotient.mk P.borel y) := fun y => by
    simp only [leftShift, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hmk]
    induction comul (R := k) y using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | tmul p q =>
      simp [g₀, g, τ, BorelTorus.torusPoint, Algebra.smul_def]
      rfl
  have hR : rightShift g₁ a = a := by
    simp [rightShift, hc, hinv]
  have hL : leftShift g₀ a = s (Multiplicative.ofAdd β) • a := by
    simp [leftShift, hc, hga, hgξ]
  have hmem : pointConjugation g b - s (Multiplicative.ofAdd β) • b ∈ P.borel := by
    rw [← Ideal.Quotient.eq, pointConjugation, AlgHom.comp_apply, hl, hr, hb, hR, hL, ← hb]
    exact (map_smul (Ideal.Quotient.mkₐ k P.borel) _ b).symm
  have hz : ∀ z ∈ P.borel, PointDerivation.toForm k H (P.rootVector α) z = 0 := fun z hz => by
    have e := hn (b + z) (by rw [map_add, hb, Ideal.Quotient.eq_zero_iff_mem.2 hz, add_zero])
    rwa [map_add, hn b hb, add_eq_left] at e
  have e := hz _ hmem
  rw [map_sub, map_smul, hn b hb, smul_eq_mul, mul_one, sub_eq_zero, ← PointDerivation.adjoint_apply,
    P.mem_weightSpace.1 (P.rootVector_mem α) s, map_smul, LinearMap.smul_apply, hn b hb,
    smul_eq_mul, mul_one] at e
  exact e

end Pinning

end HopfAlgebra

end
