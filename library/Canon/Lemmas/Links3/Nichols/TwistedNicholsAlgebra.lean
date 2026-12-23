/-
The Nichols algebras of twist-equivalent braidings of diagonal type.
-/
import Canon.Published3.Nichols.Algebra

/-!
# Twisting a Nichols algebra of diagonal type

Let `σ` be a bilinear form with the values `σ i j` on the generators.  The twist of the free algebra
by `σ` multiplies a word by the product of the `(σ i j)⁻¹` over the pairs of letters `i` before `j`.
It carries the ideal of the Nichols algebra of `q` onto that of the twisted braiding.

## Main definitions and results

* `Published3.Links.NicholsTwist.twist σ`: the twist of the free algebra.
* `Published3.Links.NicholsTwist.twistEquiv`: the linear isomorphism of the Nichols algebras.
-/

namespace Published3.Links.NicholsTwist

open FreeAlgebra Nichols

variable {I k : Type*} [Field k]

/-- Induction over the words, from the left. -/
theorem freeAlgebra_induction_left {P : FreeAlgebra k I → Prop} (h1 : P 1)
    (hadd : ∀ a b, P a → P b → P (a + b)) (hsmul : ∀ (r : k) a, P a → P (r • a))
    (hι : ∀ j a, P a → P (ι k j * a)) (a : FreeAlgebra k I) : P a := by
  suffices h : ∀ b, P b → P (a * b) by simpa using h 1 h1
  induction a with
  | grade0 r => exact fun b hb => by simpa [Algebra.algebraMap_eq_smul_one] using hsmul r b hb
  | grade1 j => exact hι j
  | mul a a' ha ha' => exact fun b hb => mul_assoc a a' b ▸ ha _ (ha' b hb)
  | add a a' ha ha' => exact fun b hb => add_mul a a' b ▸ hadd _ _ (ha b hb) (ha' b hb)

/-- The **twist** of the free algebra by the bilinear form with the values `σ i j` on the
generators: the linear map that multiplies a word by the product of the `(σ i j)⁻¹` over the pairs
of letters `i` before `j`. -/
noncomputable def twist (σ : I → I → kˣ) : FreeAlgebra k I →ₗ[k] FreeAlgebra k I :=
  LinearMap.applyₗ 1 ∘ₗ (FreeAlgebra.lift k fun j => (LinearMap.mulLeft k (ι k j) ∘ₗ
    (rescale fun l => (σ j l)⁻¹).toLinearMap : Module.End k (FreeAlgebra k I))).toLinearMap

variable (σ : I → I → kˣ)

@[simp] theorem twist_one : twist σ (1 : FreeAlgebra k I) = 1 := by
  simp [twist]

theorem twist_ι_mul (j : I) (a : FreeAlgebra k I) :
    twist σ (ι k j * a) = ι k j * rescale (fun l => (σ j l)⁻¹) (twist σ a) := by
  simp [twist]

@[simp] theorem twist_ι (j : I) : twist σ (ι k j) = ι k j := by
  simpa using twist_ι_mul σ j 1

/-- The twist does not touch the constant term. -/
@[simp] theorem algebraMapInv_twist (a : FreeAlgebra k I) :
    algebraMapInv (twist σ a) = algebraMapInv a := by
  induction a using freeAlgebra_induction_left with
  | h1 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul r a ha => simp [ha]
  | hι j a ha => simp [twist_ι_mul, algebraMapInv]

/-- A change of scale commutes with the twist. -/
theorem twist_rescale (c : I → kˣ) (a : FreeAlgebra k I) :
    twist σ (rescale c a) = rescale c (twist σ a) := by
  induction a using freeAlgebra_induction_left with
  | h1 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul r a ha => simp [ha]
  | hι j a ha => simp [twist_ι_mul, ha, rescale_comm c]

/-- The twist by the inverse form is the inverse of the twist. -/
theorem twist_inv_twist (a : FreeAlgebra k I) :
    twist (fun i j => (σ i j)⁻¹) (twist σ a) = a := by
  induction a using freeAlgebra_induction_left with
  | h1 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul r a ha => simp [ha]
  | hι j a ha =>
    rw [twist_ι_mul, twist_ι_mul, twist_rescale, ha]
    have h : (rescale (k := k) fun l => (σ j l)⁻¹⁻¹).comp (rescale fun l => (σ j l)⁻¹) =
        AlgHom.id k _ := by
      ext l
      simp [smul_smul]
    exact congrArg _ (DFunLike.congr_fun h a)

theorem twist_twist_inv (a : FreeAlgebra k I) : twist σ (twist (fun i j => (σ i j)⁻¹) a) = a := by
  simpa using twist_inv_twist (fun i j => (σ i j)⁻¹) a

variable [DecidableEq I] {q q' : I → I → kˣ} {σ}

/-- The skew derivatives of a twisted element, for the twisted braiding. -/
theorem rightDerivation_twist (h : ∀ i j, q' i j = σ i j * (σ j i)⁻¹ * q i j) (i : I)
    (a : FreeAlgebra k I) : rightDerivation q' i (twist σ a) =
      rescale (fun l => (σ l i)⁻¹) (twist σ (rightDerivation q i a)) := by
  induction a using freeAlgebra_induction_left with
  | h1 => simp
  | hadd a b ha hb => simp [ha, hb]
  | hsmul r a ha => simp [ha]
  | hι j a ha =>
    have hs : ∀ b : FreeAlgebra k I, rescale (q' i) (rescale (fun l => (σ i l)⁻¹) b) =
        rescale (fun l => (σ l i)⁻¹) (rescale (q i) b) := fun b => by
      have h' : (rescale (q' i)).comp (rescale fun l => (σ i l)⁻¹) =
          (rescale fun l => (σ l i)⁻¹).comp (rescale (q i)) := by
        ext l
        simp only [AlgHom.comp_apply, Function.comp_apply, rescale_ι, map_smul, smul_smul, h i l,
          ← Units.val_mul]
        rw [mul_assoc (σ i l), inv_mul_cancel_left, mul_comm]
      exact DFunLike.congr_fun h' b
    rw [twist_ι_mul, rightDerivation_mul, rightDerivation_mul, rightDerivation_rescale, ha,
      map_add, map_add, twist_ι_mul, map_mul, rescale_ι, rightDerivation_ι, rightDerivation_ι,
      rescale_comm (fun l => (σ j l)⁻¹)]
    split_ifs with hij
    · subst hij
      simp [hs, twist_rescale]
    · simp

/-- The twist carries the ideal of the Nichols algebra of `q` onto that of the twisted braiding. -/
theorem twist_mem_nicholsIdeal_iff (h : ∀ i j, q' i j = σ i j * (σ j i)⁻¹ * q i j)
    (a : FreeAlgebra k I) : twist σ a ∈ nicholsIdeal q' ↔ a ∈ nicholsIdeal q := by
  refine forall_congr' fun w => ?_
  induction w using List.reverseRecOn generalizing a with
  | nil => simp
  | append_singleton w i ih =>
    rw [wordDerivation_concat, wordDerivation_concat, rightDerivation_twist h,
      wordDerivation_rescale, map_smul, algebraMapInv_rescale, smul_eq_zero, ih]
    exact or_iff_right (List.prod_ne_zero (by simp))

/-- The linear isomorphism of the Nichols algebras of `q` and of the twisted braiding that the twist
of the free algebra induces. -/
noncomputable def twistEquiv (h : ∀ i j, q' i j = σ i j * (σ j i)⁻¹ * q i j) :
    NicholsAlgebra q ≃ₗ[k] NicholsAlgebra q' :=
  (Submodule.Quotient.restrictScalarsEquiv k (nicholsIdeal q)).symm ≪≫ₗ
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofLinearMap (twist σ) (twist fun i j => (σ i j)⁻¹)
      (LinearMap.ext (twist_twist_inv σ)) (LinearMap.ext (twist_inv_twist σ))) (by
        ext a
        refine ⟨?_, fun ha => ⟨twist (fun i j => (σ i j)⁻¹) a, ?_, ?_⟩⟩
        · rintro ⟨b, hb, rfl⟩
          exact (twist_mem_nicholsIdeal_iff h b).2 hb
        · refine (twist_mem_nicholsIdeal_iff h _).1 ?_
          simpa [twist_twist_inv] using ha
        · exact twist_twist_inv σ a) ≪≫ₗ
    Submodule.Quotient.restrictScalarsEquiv k (nicholsIdeal q')

theorem twistEquiv_mk (h : ∀ i j, q' i j = σ i j * (σ j i)⁻¹ * q i j) (a : FreeAlgebra k I) :
    twistEquiv h (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (twist σ a) :=
  rfl

end Published3.Links.NicholsTwist
