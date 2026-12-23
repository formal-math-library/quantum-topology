/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.BasicBundle.TangentWords
import Canon.Lemmas.FurtherProofs.BundlePicard.Exponents
import Canon.Lemmas.FurtherProofs.BundlePicard.PoleGeneration

/-!
# The invariant form at a long root

The bracket of opposite root vectors is the vector of the coroot.  So an invariant form at opposite
root vectors is inverse to the square lengths of the roots, and for the form with the value `1` at
the highest root its value at a long root is the inverse of an integer.

## Main definitions

* `HopfAlgebra.CellDatum.corootVector`: the tangent vector of a coroot.

## Main results

* `HopfAlgebra.CellDatum.lie_rootVector_opp`: **the bracket of opposite root vectors.**
* `HopfAlgebra.CellDatum.exists_mul_form_eq_one`: **the form at a long root.**
-/

noncomputable section

open HopfAlgebra WithConv TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The integral powers of a unit near one. -/
theorem Units.val_zpow_of_mul_self_eq_zero {R : Type*} [CommRing R] {b : Rˣ} {r : R}
    (hb : (b : R) = 1 + r) (hr : r * r = 0) (n : ℤ) : ((b ^ n : Rˣ) : R) = 1 + n * r := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast, Units.val_pow_eq_pow_val, hb, one_add_pow_of_mul_self_eq_zero hr,
      Int.cast_natCast]
  · rw [zpow_neg, zpow_natCast]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [Units.val_pow_eq_pow_val, hb, one_add_pow_of_mul_self_eq_zero hr]
    push_cast
    linear_combination -(m : R) ^ 2 * hr

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]

section

variable (D : CellDatum ℂ H ι X Y) {R : Type*} [CommRing R] [Algebra ℂ R]

/-- The tangent vector of a coroot. -/
def corootVector (i : ι) : PointDerivation ℂ H :=
  torusLie D.torus ((Int.castAddHom ℂ).comp (D.P.coroot' i).toAddMonoidHom)

/-- Coroots to first order. -/
theorem toConvForm_cotor_of_sq_eq_zero (i : ι) {b : Rˣ} {r : R} (hb : (b : R) = 1 + r)
    (hr : r * r = 0) : (D.cotor i b).toConvForm = 1 + r • convMap (Algebra.ofId ℂ R)
      (toConv (PointDerivation.toForm ℂ H (D.corootVector i))) := by
  have key (f : AddMonoidAlgebra ℂ X) :
      AddMonoidAlgebra.lift ℂ R X (cocharacterPoint (D.P.coroot' i) b) f =
        algebraMap ℂ R (Coalgebra.counit f) + r * algebraMap ℂ R (characterForm
          ((Int.castAddHom ℂ).comp (D.P.coroot' i).toAddMonoidHom) f) := by
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, hp, hq]; ring
    | single x c =>
      rw [AddMonoidAlgebra.lift_single, characterForm_single, AddMonoidAlgebra.counit_single]
      have h1 : cocharacterPoint (D.P.coroot' i) b (Multiplicative.ofAdd x) =
          1 + (D.P.coroot' i x : ℤ) * r := Units.val_zpow_of_mul_self_eq_zero hb hr _
      rw [h1, Algebra.smul_def]
      simp
      ring
  refine WithConv.ofConv_injective (LinearMap.ext fun a => (key (D.torus a)).trans ?_)
  rw [show Coalgebra.counit (R := ℂ) (D.torus a) = Coalgebra.counit (R := ℂ) a by simp]
  rfl

/-- Opposite root elements to first order. -/
theorem x_mul_x_opp_of_sq_eq_zero (i : ι) {s t : R} (hs : s * s = 0) (ht : t * t = 0) {b : Rˣ}
    (hb : (b : R) = 1 + s * t) :
    D.x i s * D.x (D.opp i) t * D.x i (-s) = D.x (D.opp i) t * D.cotor i b := by
  have hst : s * t * (s * t) = 0 := by linear_combination t * t * hs
  have hb' : (↑b⁻¹ : R) = 1 - s * t :=
    Units.inv_eq_of_mul_eq_one_right (by rw [hb]; linear_combination -hst)
  have h1 (r : R) (hr : r * r = 0) {v : Rˣ} (hv : (v : R) = 1 + s * (1 + r)) :
      D.x i s * D.x (D.opp i) (1 + r) * D.x i (-s) =
        D.x (D.opp i) (1 + r - s * (1 + 2 * r)) * D.cotor i v := by
    have hv' : (↑v⁻¹ : R) = 1 - s * (1 + r) :=
      Units.inv_eq_of_mul_eq_one_right (by rw [hv]; linear_combination -(1 + r) ^ 2 * hs)
    have h := D.x_mul_x_opp_mul_x i
      ⟨1 + r, 1 - r, by linear_combination -hr, by linear_combination -hr⟩ v
    simp only [hv, hv', Units.inv_mk] at h
    rw [show (1 + s * (1 + r) - 1) * (1 - r) = s by linear_combination -s * hr,
      show (1 - s * (1 + r) - 1) * (1 - r) = -s by linear_combination s * hr,
      show (1 - s * (1 + r)) * (1 + r) = 1 + r - s * (1 + 2 * r) by linear_combination -s * hr] at h
    exact h
  let u : Rˣ := ⟨1 + s, 1 - s, by linear_combination -hs, by linear_combination -hs⟩
  have h2 := h1 0 (mul_zero 0) (v := u) (by simp [u])
  rw [mul_zero, add_zero, mul_one] at h2
  have h3 := h1 t ht (v := b * u) (by
    simp only [u, Units.val_mul, hb]
    linear_combination t * hs)
  have h4 (r : R) : D.cotor i b * D.x (D.opp i) r * (D.cotor i b)⁻¹ =
      D.x (D.opp i) ((↑b⁻¹ : R) ^ 2 * r) := by
    rw [cotor, tor_x]
    simp [cocharacterPoint, opp]
  have h5 : D.x (D.opp i) t = D.x (D.opp i) (1 + t) * (D.x (D.opp i) 1)⁻¹ := by
    rw [x_inv, ← x_add, add_neg_cancel_comm]
  rw [← x_inv] at h2 h3 ⊢
  have h6 : D.x i s * D.x (D.opp i) t * (D.x i s)⁻¹ = D.x (D.opp i) (1 + t - s * (1 + 2 * t)) *
      (D.cotor i b * D.x (D.opp i) (s - 1) * (D.cotor i b)⁻¹) * D.cotor i b := by
    rw [h5, ← neg_sub 1 s, ← x_inv, eq_mul_inv_of_mul_eq h2.symm,
      eq_mul_inv_of_mul_eq (h3.trans (congrArg _ (D.cotor_mul i b u))).symm]
    group
  rw [h6, h4, ← x_add, hb']
  congr 2
  linear_combination (t * t * s - 2 * t - t * t) * hs

/-- The bracket of opposite root vectors over an algebra. -/
theorem mul_algebraMap_lie_sub (i : ι) {s t : R} (hs : s * s = 0) (ht : t * t = 0) (a : H) :
    s * t * algebraMap ℂ R (PointDerivation.toForm ℂ H
      (⁅D.rootVector i, D.rootVector (D.opp i)⁆ - D.corootVector i) a) = 0 := by
  have hst : s * t * (s * t) = 0 := by linear_combination t * t * hs
  let b : Rˣ := ⟨1 + s * t, 1 - s * t, by linear_combination -hst, by linear_combination -hst⟩
  have h := congrArg Points.toConvForm (D.x_mul_x_opp_of_sq_eq_zero i hs ht (b := b) rfl)
  rw [Points.toConvForm_mul, Points.toConvForm_mul, Points.toConvForm_mul,
    D.toConvForm_x_of_sq_eq_zero _ hs, D.toConvForm_x_of_sq_eq_zero _ ht,
    D.toConvForm_x_of_sq_eq_zero _ (by rw [neg_mul_neg, hs]),
    D.toConvForm_cotor_of_sq_eq_zero i rfl hst] at h
  have hc (x : PointDerivation ℂ H) : convMap (Algebra.ofId ℂ R)
      (toConv (PointDerivation.toForm ℂ H x)) = tangentForm H R (1 ⊗ₜ x) := by
    rw [tangentForm_tmul, one_smul]
  have h1 := tangentForm_mul_sub_mul (H := H) (1 : R) 1 (D.rootVector i) (D.rootVector (D.opp i))
  have h2 : (s * t) • convMap (Algebra.ofId ℂ R) (toConv (PointDerivation.toForm ℂ H
      (⁅D.rootVector i, D.rootVector (D.opp i)⁆ - D.corootVector i))) = 0 := by
    rw [hc, TensorProduct.tmul_sub, map_sub, ← mul_one (1 : R), ← h1, mul_one]
    simp only [hc] at h
    rw [← sub_eq_zero] at h
    rw [← h]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_smul,
      smul_add, smul_sub]
    match_scalars <;> grind
  exact LinearMap.congr_fun (congrArg WithConv.ofConv h2) a

/-- **The bracket of opposite root vectors** is the vector of the coroot. -/
theorem lie_rootVector_opp (i : ι) :
    ⁅D.rootVector i, D.rootVector (D.opp i)⁆ = D.corootVector i := by
  rw [← sub_eq_zero]
  refine PointDerivation.ext fun a => ?_
  have h := congrArg (fun x => x.snd.snd) (D.mul_algebraMap_lie_sub (R := DualNumber (DualNumber ℂ))
    i (s := DualNumber.eps) (t := TrivSqZeroExt.inl DualNumber.eps) DualNumber.eps_mul_eps
    ((TrivSqZeroExt.inl_mul _ _ _).symm.trans
      ((congrArg TrivSqZeroExt.inl DualNumber.eps_mul_eps).trans (TrivSqZeroExt.inl_zero _))) a)
  have h1 (c : ℂ) : algebraMap ℂ (DualNumber (DualNumber ℂ)) c =
      TrivSqZeroExt.inl (TrivSqZeroExt.inl c) := rfl
  rw [h1] at h
  simpa using h

end

variable {D : CellDatum ℂ H ι X Y}

section

variable {κ : LinearMap.BilinForm ℂ (PointDerivation ℂ H)}
  (hκ : κ.lieInvariant (PointDerivation ℂ H))

include hκ

/-- The form at the vectors of two coroots. -/
theorem form_corootVector (i j : ι) : κ (D.corootVector i) (D.corootVector j) =
    D.P.pairing i j * κ (D.rootVector i) (D.rootVector (D.opp i)) := by
  have h1 : ⁅D.corootVector j, D.rootVector (D.opp i)⁆ =
      -(D.P.pairing i j : ℂ) • D.rootVector (D.opp i) := by
    rw [corootVector, (D.isRootHom _).lie_torusLie fun _ => rfl]
    simp [opp]
  rw [← lie_rootVector_opp, ← lie_skew, map_neg, LinearMap.neg_apply, hκ, ← lie_skew, h1]
  simp

variable (hκs : κ.IsSymm)

include hκs

/-- The form at opposite root vectors is inverse to the square lengths of the roots. -/
theorem pairing_mul_form (i j : ι) :
    D.P.pairing i j * κ (D.rootVector i) (D.rootVector (D.opp i)) =
      D.P.pairing j i * κ (D.rootVector j) (D.rootVector (D.opp j)) := by
  rw [← form_corootVector hκ, ← form_corootVector hκ, hκs.eq]

/-- The form at opposite root vectors is invariant under reflections. -/
theorem form_reflectionPerm (j i : ι) :
    κ (D.rootVector (D.P.reflectionPerm j i)) (D.rootVector (D.opp (D.P.reflectionPerm j i))) =
      κ (D.rootVector i) (D.rootVector (D.opp i)) := by
  have h1 : D.corootVector (D.P.reflectionPerm j i) =
      D.corootVector i - (D.P.pairing j i : ℂ) • D.corootVector j := by
    simp only [corootVector, ← torusLieHom_apply, ← map_smul, ← map_sub]
    congr 1
    ext x
    simp [RootPairing.coreflection_apply]
  have h2 := form_corootVector (D := D) hκ (D.P.reflectionPerm j i) (D.P.reflectionPerm j i)
  have h3 := pairing_mul_form (D := D) hκ hκs i j
  rw [h1] at h2
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, form_corootVector hκ,
    RootPairing.pairing_same, smul_eq_mul] at h2
  push_cast at h2
  linear_combination -h2 / 2 - D.P.pairing j i / 2 * h3

end

/-- **The form at the vectors of a long root** and of its negative is the inverse of an integer. -/
theorem exists_mul_form_eq_one [LieAlgebra.IsSimple ℂ (PointDerivation ℂ H)] {I : Type}
    [Fintype I] {A : LieAlgebra.AffineDatum I (PointDerivation ℂ H)}
    (hA : ∀ a, ∃ z : I → ℂ, ∀ i, ⁅A.gen.h i, D.rootVector a⁆ = z i • D.rootVector a) {i : ι}
    (hi : ∀ j, j ≠ D.opp i → -1 ≤ D.P.pairing j i) :
    ∃ k : ℤ, k * A.form (D.rootVector i) (D.rootVector (D.opp i)) = 1 := by
  obtain ⟨a, ha⟩ := D.exists_E_mem_span hA
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ha
  have hb : A.form (D.rootVector a) (D.rootVector (D.opp a)) = 1 := by
    have h1 := A.E_lie_E_lie (D.rootVector (D.opp a))
    have h2 : ⁅D.rootVector a, D.corootVector a⁆ = (-2 : ℂ) • D.rootVector a := by
      rw [← lie_skew, corootVector, (D.isRootHom _).lie_torusLie fun _ => rfl]
      simp
    have h3 : (c ^ 2 * (A.form (D.rootVector a) (D.rootVector (D.opp a)) - 1)) •
        D.rootVector a = 0 := by
      rw [← hc] at h1
      simp only [smul_lie, lie_smul, lie_rootVector_opp, h2, map_smul, LinearMap.smul_apply,
        smul_eq_mul] at h1
      linear_combination (norm := module) (1 / 2 : ℂ) • h1
    have h4 := A.E_ne_zero
    rw [← hc, smul_ne_zero_iff] at h4
    simpa [h4.1, h4.2, sub_eq_zero] using h3
  have hopp (l : ι) : D.P.root (D.opp l) = -D.P.root l := by
    rw [opp, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  obtain ⟨i', hi', h1, h2⟩ := forall_mem_of_pairing_ne_zero (D := D)
    (J := {j | ∃ i', (∀ j, j ≠ D.opp i' → -1 ≤ D.P.pairing j i') ∧
      A.form (D.rootVector i') (D.rootVector (D.opp i')) =
        A.form (D.rootVector i) (D.rootVector (D.opp i)) ∧ D.P.pairing j i' ≠ 0})
    (fun j ⟨i', hi', h1, h2⟩ l hl => by
      by_cases h3 : D.P.pairing l i' = 0
      · refine ⟨D.P.reflectionPerm j i', fun m hm => ?_, ?_, ?_⟩
        · rw [RootPairing.pairing_reflectionPerm]
          refine hi' _ fun h4 => hm ?_
          rw [← D.P.reflectionPerm_self j m, h4]
          exact D.P.root.injective (by
            rw [RootPairing.root_reflectionPerm, hopp, hopp, map_neg,
              RootPairing.root_reflectionPerm])
        · rw [form_reflectionPerm A.form_inv A.form_symm, h1]
        · rw [← RootPairing.root'_coroot_eq_pairing, ← D.P.reflectionPerm_coroot, map_sub, map_smul,
            RootPairing.root'_coroot_eq_pairing, RootPairing.root'_coroot_eq_pairing, h3, zero_sub,
            neg_ne_zero]
          exact mul_ne_zero h2 hl
      · exact ⟨i', hi', h1, h3⟩)
    (i := i) ⟨i, hi, rfl, by simp⟩ a
  by_cases h3 : a = D.opp i'
  · refine ⟨1, ?_⟩
    rw [Int.cast_one, one_mul, ← h1, ← form_reflectionPerm A.form_inv A.form_symm i' i', ← hb, h3]
  by_cases h4 : D.opp a = D.opp i'
  · rw [← D.opp_opp a, h4, opp_opp] at hb
    exact ⟨1, by rw [Int.cast_one, one_mul, ← h1, hb]⟩
  have h5 := hi' _ h3
  have h6 := hi' _ h4
  have h7 := pairing_mul_form (D := D) A.form_inv A.form_symm a i'
  rw [opp, RootPairing.pairing_reflectionPerm_self_left] at h6
  rw [hb, h1, mul_one] at h7
  rcases (by omega : D.P.pairing a i' = 1 ∨ D.P.pairing a i' = -1) with h8 | h8
  · exact ⟨D.P.pairing i' a, by rw [← h7, h8, Int.cast_one]⟩
  · exact ⟨-D.P.pairing i' a, by rw [Int.cast_neg, neg_mul, ← h7, h8]; simp⟩

end HopfAlgebra.CellDatum
