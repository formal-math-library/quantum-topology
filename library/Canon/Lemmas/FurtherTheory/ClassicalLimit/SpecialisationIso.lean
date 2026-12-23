/-
The specialisation at `q = 1` as an isomorphism of `U_1` with `U(𝔤)`.
-/
import Canon.QuantumGroup.SymmetricPairClassical
import Canon.Lemmas.FurtherTheory.ClassicalLimit.Specialisation
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The specialisation `U_1 ≅ U(𝔤)` by elements

* `FurtherTheory.ClassicalLimit.Uq.IsQuotientSpecialisation.exists_algEquiv`: in finite type the
  specialisation is `x ↦ 1 ⊗ x` followed by an isomorphism of `U_1` with `U(𝔤)`.
* `FurtherTheory.ClassicalLimit.Uq.specialise_algEquiv_ext`: there is at most one.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherTheory.ClassicalLimit

open QuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

namespace Uq

open QuantumGroup.Uq

/-- `a • 1 = evalAt a` in `ℂ` over the local ring at `1`. -/
theorem evalOne_smul (a : classicalRing) (z : ℂ) : a • z = classicalEval a * z :=
  rfl

variable (C) in
omit [Fintype I] [DecidableEq I] in
/-- Every element of `U_1` is `1 ⊗ x`. -/
theorem exists_one_tmul_eq (t : ℂ ⊗[classicalRing] classicalForm C) :
    ∃ x, t = 1 ⊗ₜ x := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, (TensorProduct.tmul_zero _ _).symm⟩
  | add a b ha hb =>
    obtain ⟨x, rfl⟩ := ha
    obtain ⟨y, rfl⟩ := hb
    exact ⟨x + y, (TensorProduct.tmul_add _ _ _).symm⟩
  | tmul c x =>
    refine ⟨algebraMap ℂ classicalRing c • x, ?_⟩
    rw [← TensorProduct.smul_tmul, evalOne_smul, AlgHom.commutes, mul_one,
      Algebra.algebraMap_self, RingHom.id_apply]

omit [Fintype I] [DecidableEq I] in
/-- `specialise` evaluates the scalars at `1`. -/
theorem specialise_algebraMap (a : classicalRing) :
    specialise C (algebraMap _ (classicalForm C) a) =
      algebraMap ℂ (ClassicalSpecialisation C) (classicalEval a) := by
  change (1 : ℂ) ⊗ₜ[classicalRing] algebraMap _ (classicalForm C) a = _
  rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, evalOne_smul, mul_one]
  exact (Algebra.TensorProduct.algebraMap_apply _).symm

omit [Fintype I] [DecidableEq I] in
/-- The element over the letter `h_i` is a multiple of `(K_i - 1) / (q_i - 1)` by a scalar of value
`1` at `1`. -/
theorem classicalGenerator_H_eq (i : I) :
    ∃ g : classicalRing, classicalEval g = 1 ∧
      classicalGenerator C (.H i) = g • ⟨_, smul_K_single_sub_one_mem_classicalForm i⟩ := by
  obtain ⟨g, hg, hg1⟩ := exists_geom_classicalRing (C.d i)
  rw [zpow_natCast] at hg
  have hd : (C.d i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (C.d_pos i).ne'
  refine ⟨algebraMap ℂ classicalRing (C.d i : ℂ)⁻¹ * g, ?_, Subtype.ext ?_⟩
  · rw [map_mul, AlgHom.commutes, hg1, Int.cast_natCast]
    exact inv_mul_cancel₀ hd
  change _ = (algebraMap ℂ (RatFunc ℂ) (C.d i : ℂ)⁻¹ * (g : RatFunc ℂ)) •
    ((((RatFunc.X : RatFunc ℂ) ^ C.d i - 1)⁻¹) •
      (K (RatFunc ℂ) (genericParameter ℂ) (RootDatum.rootLattice C) (Finsupp.single i 1) - 1))
  have hne := X_pow_sub_one_ne_zero (C.d_pos i).ne'
  rw [← hg] at hne
  rw [smul_smul, ← hg, mul_inv, mul_assoc, mul_left_comm (g : RatFunc ℂ),
    mul_inv_cancel₀ (right_ne_zero_of_mul hne), mul_one, map_inv₀, map_natCast, ← mul_inv]
  rfl

omit [Fintype I] [DecidableEq I] in
/-- The class over the letter `h_i` is that of `(K_i - 1) / (q_i - 1)`. -/
theorem specialise_classicalGenerator_H (i : I) :
    specialise C (classicalGenerator C (.H i)) =
      specialise C ⟨_, smul_K_single_sub_one_mem_classicalForm i⟩ := by
  obtain ⟨g, hg, e⟩ := classicalGenerator_H_eq (C := C) i
  rw [e, map_smul_of_classical specialise_algebraMap, hg, one_smul]

/-- A specialisation takes the element over a letter of Serre's presentation to the generator of
that name. -/
theorem IsQuotientSpecialisation.apply_classicalGenerator {sp : classicalForm C →+* C.Enveloping}
    (hsp : IsQuotientSpecialisation C sp) (x : CartanMatrix.Generators I) :
    sp (classicalGenerator C x) = CartanDatum.Enveloping.ofGenerator C x := by
  rcases x with i | i | i
  · obtain ⟨g, hg, e⟩ := classicalGenerator_H_eq (C := C) i
    rw [e, hsp.apply_smul, hsp.apply_smul_K_single_sub_one, hg, one_smul]
    rfl
  · exact hsp.apply_E i
  · exact hsp.apply_F i

/-- In finite type the specialisation is `x ↦ 1 ⊗ x` followed by an isomorphism of algebras of
`U_1 = ℂ ⊗_A U_A`, for evaluation at `1`, with `U(𝔤)`. -/
theorem IsQuotientSpecialisation.exists_algEquiv
    {sp : classicalForm C →+* C.Enveloping} (hsp : IsQuotientSpecialisation C sp) :
    ∃ φ : ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping,
      ∀ x, φ (specialise C x) = sp x := by
  let alg : Algebra classicalRing C.Enveloping :=
    ((algebraMap ℂ C.Enveloping).comp classicalEval.toRingHom).toAlgebra'
      fun a x => Algebra.commutes (classicalEval a) x
  have : IsScalarTower classicalRing ℂ C.Enveloping :=
    IsScalarTower.of_algebraMap_eq fun a => rfl
  let ψ : classicalForm C →ₐ[classicalRing] C.Enveloping :=
    { sp with commutes' := fun a => hsp.apply_algebraMap a }
  let Φ : ℂ ⊗[classicalRing] classicalForm C →ₐ[ℂ] C.Enveloping :=
    Algebra.TensorProduct.lift (Algebra.ofId ℂ C.Enveloping) ψ
      fun c x => Algebra.commutes c (ψ x)
  have hΦ : ∀ x, Φ (1 ⊗ₜ x) = sp x := fun x =>
    (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans (by rw [map_one, one_mul]; rfl)
  have hsurj : Function.Surjective Φ := fun u =>
    ⟨1 ⊗ₜ (hsp.1 u).choose, (hΦ _).trans (hsp.1 u).choose_spec⟩
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
    obtain ⟨x, rfl⟩ := exists_one_tmul_eq C t
    rw [hΦ] at ht
    obtain ⟨y, z, hx⟩ := (hsp.2.2.2 x).1 ht
    obtain ⟨a, ha, ha1⟩ := X_mem_classicalRing_one
    let u : I → classicalRing := fun i => a ^ C.d i - 1
    let v : I → classicalForm C := fun i =>
      ⟨_, smul_K_single_sub_one_mem_classicalForm i⟩ * z i
    have hu : ∀ i, (1 : ℂ) ⊗ₜ[classicalRing]
        (u i • v i) = 0 := fun i => by
      rw [← TensorProduct.smul_tmul, evalOne_smul, map_sub, map_pow, ha1, one_pow, map_one,
        sub_self, zero_mul, TensorProduct.zero_tmul]
    rw [show x = (a - 1) • y +
        ∑ i, u i • v i from Subtype.ext ?_,
      TensorProduct.tmul_add, TensorProduct.tmul_sum, Finset.sum_eq_zero fun i _ => hu i,
      add_zero, ← TensorProduct.smul_tmul, evalOne_smul, map_sub, ha1, map_one, sub_self,
      zero_mul, TensorProduct.zero_tmul]
    rw [hx]
    simp only [AddMemClass.coe_add, AddSubmonoidClass.coe_finsetSum]
    refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => ?_)
    · exact congrArg (· •
          (y : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
        (RootDatum.rootLattice C))) (congrArg (fun r : RatFunc ℂ => r - 1) ha.symm)
    · have hc : (u i : RatFunc ℂ) = RatFunc.X ^ C.d i - 1 := by simp [u, ha]
      exact (by rw [hc, ← smul_mul_assoc, smul_inv_smul₀
          (X_pow_sub_one_ne_zero (C.d_pos i).ne')] :
        _ = (u i : RatFunc ℂ) • (((RatFunc.X : RatFunc ℂ) ^ C.d i - 1)⁻¹ •
          (K (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C) (Finsupp.single i 1) - 1) *
          (z i : Uq (RatFunc ℂ) (Units.mk0 (RatFunc.X : RatFunc ℂ) RatFunc.X_ne_zero)
            (RootDatum.rootLattice C))))
  exact ⟨AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩, hΦ⟩

omit [Fintype I] in
/-- Two isomorphisms of `U_1` with `U(𝔤)` that agree on the generators are equal. -/
theorem specialise_algEquiv_ext {φ ψ : ClassicalSpecialisation C ≃ₐ[ℂ] C.Enveloping}
    (h : ∀ x, φ (specialise C (classicalGenerator C x)) =
      ψ (specialise C (classicalGenerator C x))) : φ = ψ := by
  have e : φ.toAlgHom.toRingHom.comp (specialise C) = ψ.toAlgHom.toRingHom.comp (specialise C) :=
    ringHom_ext_classicalForm
      (fun a => (congrArg φ (specialise_algebraMap a)).trans (φ.commutes _))
      (fun a => (congrArg ψ (specialise_algebraMap a)).trans (ψ.commutes _))
      (fun i => h (.E i)) (fun i => h (.F i)) fun i => by
        have e := h (.H i)
        rwa [specialise_classicalGenerator_H] at e
  refine AlgEquiv.ext fun t => ?_
  obtain ⟨x, rfl⟩ := exists_one_tmul_eq C t
  exact RingHom.congr_fun e x

end Uq

end FurtherTheory.ClassicalLimit

end
