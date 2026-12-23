/-
The skein of the solid torus as the tensor product of its oriented halves, given freeness.
-/
import Canon.Lemmas.Homfly.FramedSkein.Spanning.IdempotentClosure
import Canon.Lemmas.Homfly.TorusPlethysm.GradedEndomorphism
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# The skein of the solid torus as a polynomial algebra

If the curves `A_m`, `m ≠ 0`, satisfy no polynomial relation, then `C` is the polynomial algebra
on them, `C⁺` and `C⁻` those on the curves of one sign, multiplication from their tensor product
is bijective, and `C⁺` is the algebra of symmetric functions by `Q_μ ↦ s_μ`.

## Main results

* `Homfly.FramedAnnulus.exists_algEquiv_schur`
* `Homfly.FramedAnnulus.exists_algEquiv_windingClosure`
* `Homfly.FramedAnnulus.bijective_mul_parts`
-/

noncomputable section

open scoped TensorProduct

namespace Homfly.FramedAnnulus

open MvPolynomial

variable {K : Type*} [Field K] {v s : Kˣ}

/-- The curve `A_(j+1)`, or `A_(-j-1)`, of a number. -/
def signedIndex (b : Bool) (j : ℕ) : {m : ℤ // m ≠ 0} :=
  ⟨bif b then ((j + 1 : ℕ) : ℤ) else -((j + 1 : ℕ) : ℤ), by cases b <;> simp <;> omega⟩

/-- Every non-zero integer has one sign and one size. -/
theorem bijective_signedIndex :
    Function.Bijective (Sum.elim (signedIndex true) (signedIndex false)) := by
  refine ⟨fun a b h => ?_, fun m => ?_⟩
  · have h' := congrArg Subtype.val h
    rcases a with i | i <;> rcases b with k | k <;> simp [signedIndex] at h' ⊢ <;> omega
  · obtain ⟨m, hm⟩ := m
    rcases lt_or_gt_of_ne hm with h | h
    · exact ⟨Sum.inr (m.natAbs - 1), Subtype.ext (by simp [signedIndex]; omega)⟩
    · exact ⟨Sum.inl (m.natAbs - 1), Subtype.ext (by simp [signedIndex]; omega)⟩

/-- Polynomials in the variables of the two signs multiply to all polynomials, bijectively. -/
theorem bijective_lift_rename :
    Function.Bijective (Algebra.TensorProduct.lift
      (rename (R := K) (signedIndex true)) (rename (R := K) (signedIndex false))
      fun _ _ => Commute.all _ _) := by
  let e := (tensorEquivSum K ℕ ℕ K).trans
    (renameEquiv K (Equiv.ofBijective _ bijective_signedIndex))
  suffices h : Algebra.TensorProduct.lift (rename (R := K) (signedIndex true))
      (rename (R := K) (signedIndex false)) (fun _ _ => Commute.all _ _) = e.toAlgHom by
    rw [h]
    exact e.bijective
  refine Algebra.TensorProduct.ext (algHom_ext fun j => ?_) (algHom_ext fun j => ?_) <;>
    simp [e, rename_X]

variable {Θ : MvPolynomial {m : ℤ // m ≠ 0} K →ₐ[K] AnnulusAlgebra v s}
  (hΘ : ∀ m, Θ (X m) = windingClosure v s m)

include hΘ in
/-- The range on the variables of one sign is the half of that sign. -/
theorem range_comp_rename :
    (Θ.comp (rename (signedIndex true))).range = positiveSubalgebra v s ∧
    (Θ.comp (rename (signedIndex false))).range = negativeSubalgebra v s := by
  have h : ∀ b, (Θ.comp (rename (signedIndex b))).range =
      Algebra.adjoin K (Set.range fun j => windingClosure v s (signedIndex b j)) := fun b => by
    rw [← Algebra.map_top, ← adjoin_range_X, AlgHom.map_adjoin, ← Set.range_comp]
    refine congrArg _ (congrArg Set.range (funext fun j => ?_))
    simp [hΘ, rename_X]
  exact ⟨(h true).trans (positiveSubalgebra_eq_adjoin v s).symm,
    (h false).trans (negativeSubalgebra_eq_adjoin v s).symm⟩

variable (hinj : Function.Injective Θ)

include hinj in
/-- The maps on the variables of one sign are injective. -/
theorem injective_comp_rename (b : Bool) : Function.Injective (Θ.comp (rename (signedIndex b))) :=
  hinj.comp (rename_injective _ fun i k h => by
    have h' := congrArg Subtype.val h
    cases b <;> simp [signedIndex] at h' <;> omega)

include hΘ hinj in
/-- **`C` is the polynomial algebra on the curves `A_m`, and each half that on its curves.** -/
theorem exists_algEquiv_windingClosure :
    (∃ Φ : MvPolynomial {m : ℤ // m ≠ 0} K ≃ₐ[K] AnnulusAlgebra v s,
      ∀ m, Φ (X m) = windingClosure v s m) ∧
    Nonempty (negativeSubalgebra v s ≃ₐ[K] MvPolynomial ℕ K) ∧
    Nonempty (AnnulusAlgebra v s ≃ₐ[K] MvPolynomial ℕ K ⊗[K] MvPolynomial ℕ K) := by
  have hsurj : Function.Surjective Θ := AlgHom.range_eq_top _ |>.1
    (eq_top_of_windingClosure_mem fun m hm => ⟨X ⟨m, hm⟩, hΘ _⟩)
  let Φ := AlgEquiv.ofBijective Θ ⟨hinj, hsurj⟩
  refine ⟨⟨Φ, hΘ⟩, ⟨(Subalgebra.equivOfEq _ _ (range_comp_rename hΘ).2).symm.trans
    (AlgEquiv.ofInjective _ (injective_comp_rename hinj false)).symm⟩,
    ⟨Φ.symm.trans (AlgEquiv.ofBijective _ bijective_lift_rename).symm⟩⟩

include hΘ hinj in
/-- **Multiplication `C⁺ ⊗ C⁻ → C` is bijective.** -/
theorem bijective_mul_parts :
    Function.Bijective (TensorProduct.lift
      (((Algebra.lmul K (AnnulusAlgebra v s)).toLinearMap.comp
        (positiveSubalgebra v s).val.toLinearMap).compl₂
          (negativeSubalgebra v s).val.toLinearMap)) := by
  let ep : MvPolynomial ℕ K ≃ₐ[K] positiveSubalgebra v s :=
    (AlgEquiv.ofInjective _ (injective_comp_rename hinj true)).trans
      (Subalgebra.equivOfEq _ _ (range_comp_rename hΘ).1)
  let en : MvPolynomial ℕ K ≃ₐ[K] negativeSubalgebra v s :=
    (AlgEquiv.ofInjective _ (injective_comp_rename hinj false)).trans
      (Subalgebra.equivOfEq _ _ (range_comp_rename hΘ).2)
  set L := TensorProduct.lift (((Algebra.lmul K (AnnulusAlgebra v s)).toLinearMap.comp
    (positiveSubalgebra v s).val.toLinearMap).compl₂ (negativeSubalgebra v s).val.toLinearMap)
  let M := Algebra.TensorProduct.lift (rename (R := K) (signedIndex true))
    (rename (R := K) (signedIndex false)) fun _ _ => Commute.all _ _
  have h : L.comp (TensorProduct.congr ep.toLinearEquiv en.toLinearEquiv).toLinearMap =
      Θ.toLinearMap.comp M.toLinearMap := by
    refine TensorProduct.ext' fun p q => ?_
    simp [L, M, ep, en, map_mul]
  have hb : Function.Bijective (L.comp
      (TensorProduct.congr ep.toLinearEquiv en.toLinearEquiv).toLinearMap) := by
    rw [h]
    exact (show Function.Bijective Θ from ⟨hinj, AlgHom.range_eq_top _ |>.1
      (eq_top_of_windingClosure_mem fun m hm => ⟨X ⟨m, hm⟩, hΘ _⟩)⟩).comp bijective_lift_rename
  exact (Function.Bijective.of_comp_iff _ (LinearEquiv.bijective _)).1 hb

include hΘ hinj in
/-- **`Q_μ ↦ s_μ` is an isomorphism of `C⁺` with the symmetric functions.** -/
theorem exists_algEquiv_schur [CharZero K] (hs : Transcendental ℤ (s : K)) :
    ∃ Φ : positiveSubalgebra v s ≃ₐ[K] MvPolynomial ℕ K,
      ∀ μ : YoungDiagram, (∃ Q, IsIdempotentClosure v s μ Q) ∧
        ∀ Q, IsIdempotentClosure v s μ Q → ∃ hQ : Q ∈ positiveSubalgebra v s,
          Φ ⟨Q, hQ⟩ = SymmetricFunction.schur K μ := by
  obtain ⟨F, hF, hval, hdeg⟩ := exists_algHom_schur s v hs
  choose q hq hqe using hdeg
  set G := Θ.comp (rename (signedIndex true)) with hG
  have hGX : ∀ i, G (X i) = closure _ _ _ (crossingWord (i + 1) i) := fun i => by
    rw [hG, AlgHom.comp_apply, rename_X, hΘ, ← windingClosure_natCast_succ]
    rfl
  have e : F = G.comp (aeval q) := algHom_ext fun j => by
    rw [AlgHom.comp_apply, aeval_X]
    exact hqe j G hGX
  have hGinj : Function.Injective G := injective_comp_rename hinj true
  have hsurj : Function.Surjective (aeval q) := fun p => by
    have hp : G p ∈ F.range := hF ▸ (range_comp_rename hΘ).1 ▸ ⟨p, rfl⟩
    obtain ⟨r, hr⟩ := hp
    exact ⟨r, hGinj (by rw [← AlgHom.comp_apply, ← e]; exact hr)⟩
  have hFinj : Function.Injective F := by
    rw [e]
    exact hGinj.comp (aeval_injective_of_surjective hq hsurj)
  refine ⟨(Subalgebra.equivOfEq _ _ hF).symm.trans (AlgEquiv.ofInjective F hFinj).symm,
    fun μ => ⟨exists_isIdempotentClosure s v hs μ, fun Q hQ => ?_⟩⟩
  obtain rfl := hval μ Q hQ
  refine ⟨hF ▸ ⟨_, rfl⟩, ?_⟩
  rw [AlgEquiv.trans_apply, AlgEquiv.symm_apply_eq]
  exact Subtype.ext rfl

end Homfly.FramedAnnulus
