import Canon.Lemmas.QuantumTorus.FlipRelations

/-!
# Dilogarithm twists in all directions

For an alternating form `ω` on `ℤ ^ J` and a vector `v`, the skew field of fractions of the quantum
torus of `ω` has the automorphism that multiplies every generator `e y` by the dilogarithm ratio
`F_(ω y v) (e v)`: the conjugation by the quantum dilogarithm of `e v`. This file gives it for all
vectors `v` at once, with its relations.

## Main definitions and results

* `FurtherTheorems.QuantumDouble.twist`: the automorphism, with the values `twist_e`.
* `FurtherTheorems.QuantumDouble.twist_comm`: twists in orthogonal directions commute.
* `FurtherTheorems.QuantumDouble.twist_neg_twist`: twists in opposite directions.
* `FurtherTheorems.QuantumDouble.exists_signed_twists`: a twist and an inverse twist with a sign.
* `FurtherTheorems.QuantumDouble.map_twist_twist_symm`: isometries carry twists to twists.
-/

noncomputable section

namespace FurtherTheorems.QuantumDouble

open Skein Skein.QuantumTorus Skein.QuantumTorus.FractionField

variable {R : Type*} [CommRing R] [IsDomain R] {t : Rˣ} {J J' : Type*}
  {ω : (J → ℤ) →+ (J → ℤ) →+ ℤ}

/-- Some additive functional is positive on a non-zero vector. -/
theorem exists_pos_functional {v : J → ℤ} (hv : v ≠ 0) : ∃ ℓ : (J → ℤ) →+ ℤ, 0 < ℓ v := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
  rcases lt_or_gt_of_ne hj with h | h
  · exact ⟨-Pi.evalAddMonoidHom (fun _ => ℤ) j, by simpa using h⟩
  · exact ⟨Pi.evalAddMonoidHom (fun _ => ℤ) j, h⟩

/-- There is an automorphism with the values of the twist. -/
theorem exists_twist (hω : ∀ x, ω x x = 0) (v : J → ℤ) :
    ∃ τ : FractionField R t ω ≃ₐ[R] FractionField R t ω, ∀ y, τ (toFractionField t ω (e t ω y)) =
      dilogRatio t (toFractionField t ω (e t ω v)) (ω y v) * toFractionField t ω (e t ω y) := by
  by_cases hv : v = 0
  · subst hv
    exact ⟨AlgEquiv.refl, fun y => by simp [dilogRatio_zero]⟩
  · obtain ⟨ℓ, hℓ⟩ := exists_pos_functional hv
    exact ⟨mutationEquiv t v (ω.flip v) (isDirection_flip hω v) ℓ hℓ, fun y =>
      mutationEquiv_e _ _ _ _ _ _ y⟩

/-- The **twist** in the direction `v`: the automorphism of the skew field of fractions with
`e y ↦ F_(ω y v) (e v) * e y`. -/
def twist (hω : ∀ x, ω x x = 0) (v : J → ℤ) : FractionField R t ω ≃ₐ[R] FractionField R t ω :=
  (exists_twist hω v).choose

/-- The values of the twist on the generators. -/
theorem twist_e (hω : ∀ x, ω x x = 0) (v y : J → ℤ) :
    twist (R := R) (t := t) hω v (toFractionField t ω (e t ω y)) =
      dilogRatio t (toFractionField t ω (e t ω v)) (ω y v) * toFractionField t ω (e t ω y) :=
  (exists_twist hω v).choose_spec y

/-- The twist fixes the generators orthogonal to its direction. -/
theorem twist_e_of_eq_zero (hω : ∀ x, ω x x = 0) {v y : J → ℤ} (h : ω y v = 0) :
    twist (R := R) (t := t) hω v (toFractionField t ω (e t ω y)) =
      toFractionField t ω (e t ω y) := by
  rw [twist_e, h, dilogRatio_zero, one_mul]

/-- Twists in orthogonal directions commute. -/
theorem twist_comm (hω : ∀ x, ω x x = 0) {v w : J → ℤ} (h : ω v w = 0)
    (z : FractionField R t ω) : twist hω v (twist hω w z) = twist hω w (twist hω v z) := by
  have h' : ω w v = 0 := by rw [form_antisymm hω, h, neg_zero]
  have key := DilogTwist.comp_comm (ι := toFractionField (R := R) t ω)
    (fun x => by
      obtain ⟨P, Q, -, hx⟩ := exists_eq_mul_inv x
      exact ⟨P, Q, hx⟩)
    (isDirection_flip hω w) (v₁ := v) (s₁ := ω.flip v) h' h
    (A₁ := (twist (R := R) (t := t) hω v).toAlgHom) (A₂ := (twist (R := R) (t := t) hω w).toAlgHom)
    (fun y => twist_e hω v y) (fun y => twist_e hω w y)
  exact DFunLike.congr_fun key z

/-- The factors of the dilogarithm of a generator `e v`, `v ≠ 0`, do not vanish. -/
theorem dilogFactor_e_ne_zero {v : J → ℤ} (hv : v ≠ 0) (a : ℤ) :
    dilogFactor t (toFractionField (R := R) t ω (e t ω v)) a ≠ 0 := by
  have h : dilogFactor t (toFractionField (R := R) t ω (e t ω v)) a =
      toFractionField t ω (1 + ((t ^ (2 * a + 1) : Rˣ) : R) • e t ω v) := by
    rw [dilogFactor, map_add, map_one, map_smul]
  rw [h]
  exact toFractionField_ne_zero (one_add_smul_e_ne_zero _ hv)

/-- The twists in opposite directions compose to a monomial map. -/
theorem twist_neg_twist (hω : ∀ x, ω x x = 0) (v y : J → ℤ) :
    twist hω (-v) (twist hω v (toFractionField t ω (e t ω y))) =
      toFractionField (R := R) t ω (e t ω (y + ω y v • v)) := by
  have hE : IsTwisted t ω fun x => toFractionField (R := R) t ω (e t ω x) :=
    isTwisted_toFractionField_e _ _
  by_cases hv : v = 0
  · subst hv
    rw [neg_zero, smul_zero, add_zero, twist_e_of_eq_zero hω (map_zero _),
      twist_e_of_eq_zero hω (map_zero _)]
  have hmap : ∀ x s, twist (R := R) (t := t) hω (-v) (dilogRatio t x s) =
      dilogRatio t (twist hω (-v) x) s := fun x s =>
    DilogTwist.map_ratio (twist hω (-v)).toAlgHom t x s
  rw [twist_e, map_mul, hmap, twist_e_of_eq_zero hω (by rw [map_neg, hω, neg_zero]), twist_e,
    map_neg, hE.map_neg hω, ← mul_assoc,
    (DilogTwist.commute_ratio_ratio (Commute.refl _).inv_right₀ _ _).eq,
    DilogTwist.ratio_inv_neg_mul_ratio (hE.ne_zero v) (dilogFactor_e_ne_zero hv), hE.zpow hω,
    smul_mul_assoc, hE.mul, smul_smul, ← Units.val_mul, ← zpow_add, map_zsmul,
    AddMonoidHom.smul_apply, form_antisymm hω v y, smul_eq_mul, mul_neg, add_neg_cancel, zpow_zero, Units.val_one, one_smul,
    add_comm]

/-- The inverse of the twist in the opposite direction is the twist after a monomial map. -/
theorem twist_e_eq_symm (hω : ∀ x, ω x x = 0) (v y : J → ℤ) :
    twist hω v (toFractionField t ω (e t ω y)) =
      (twist hω (-v)).symm (toFractionField (R := R) t ω (e t ω (y + ω y v • v))) := by
  rw [← twist_neg_twist hω v y, AlgEquiv.symm_apply_apply]

/-- The inverse of the twist, as the twist in the opposite direction after a monomial map. -/
theorem twist_symm_e_eq (hω : ∀ x, ω x x = 0) (v y : J → ℤ) :
    (twist hω v).symm (toFractionField t ω (e t ω y)) =
      twist hω (-v) (toFractionField (R := R) t ω (e t ω (y - ω y v • v))) := by
  rw [AlgEquiv.symm_apply_eq]
  have h := twist_neg_twist (R := R) (t := t) hω (-v) (y - ω y v • v)
  rw [neg_neg] at h
  rw [h]
  congr 2
  rw [map_neg, map_sub, map_zsmul, AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, hω, smul_zero,
    sub_zero, neg_smul, smul_neg, neg_neg, sub_add_cancel]

/-- The values of the inverse of the twist on the generators. -/
theorem twist_symm_e (hω : ∀ x, ω x x = 0) (v y : J → ℤ) :
    (twist (R := R) (t := t) hω v).symm (toFractionField t ω (e t ω y)) =
      (dilogRatio t (toFractionField t ω (e t ω v)) (ω y v))⁻¹ * toFractionField t ω (e t ω y) := by
  have hmap : ∀ x s, twist (R := R) (t := t) hω v (dilogRatio t x s) =
      dilogRatio t (twist hω v x) s := fun x s =>
    DilogTwist.map_ratio (twist hω v).toAlgHom t x s
  have h0 : dilogRatio t (toFractionField (R := R) t ω (e t ω v)) (ω y v) ≠ 0 := by
    by_cases hv : v = 0
    · rw [hv, map_zero, dilogRatio_zero]
      exact one_ne_zero
    · exact dilogRatio_ne_zero (dilogFactor_e_ne_zero hv) _
  refine (AlgEquiv.symm_apply_eq _).2 ?_
  rw [map_mul, map_inv₀, hmap, twist_e_of_eq_zero hω (hω v), twist_e, inv_mul_cancel_left₀ h0]

/-- The twist on a generator with the value `1` against the direction. -/
theorem twist_e_of_eq_one (hω : ∀ x, ω x x = 0) {v y : J → ℤ} (h : ω y v = 1) :
    twist (R := R) (t := t) hω v (toFractionField t ω (e t ω y)) =
      toFractionField t ω (e t ω y) + toFractionField t ω (e t ω (y + v)) := by
  rw [twist_e, h, dilogRatio_one, add_mul, one_mul, smul_mul_assoc, toFractionField_e_mul,
    smul_smul, ← Units.val_mul, ← zpow_one_add, form_antisymm hω, h, add_neg_cancel, zpow_zero,
    Units.val_one, one_smul, add_comm v]

/-- The inverse of the twist on a generator with the value `-1` against the direction. -/
theorem twist_symm_e_of_eq_neg_one (hω : ∀ x, ω x x = 0) {v y : J → ℤ} (h : ω y v = -1) :
    (twist (R := R) (t := t) hω v).symm (toFractionField t ω (e t ω y)) =
      toFractionField t ω (e t ω y) + toFractionField t ω (e t ω (y + v)) := by
  rw [twist_symm_e, h, dilogRatio_neg_one, inv_inv, add_mul, one_mul, smul_mul_assoc,
    toFractionField_e_mul, smul_smul, ← Units.val_mul, form_antisymm hω, h, neg_neg, zpow_one,
    inv_mul_cancel, Units.val_one, one_smul, add_comm v]

omit [IsDomain R] in
/-- What commutes with an automorphism commutes with its inverse. -/
theorem comm_symm {A : Type*} [Ring A] [Algebra R A] {Φ τ : A ≃ₐ[R] A}
    (h : ∀ z, Φ (τ z) = τ (Φ z)) (z : A) : Φ (τ.symm z) = τ.symm (Φ z) := by
  refine ((AlgEquiv.symm_apply_eq _).2 ?_).symm
  rw [← h, AlgEquiv.apply_symm_apply]

/-- **Signed twists.** For two orthogonal directions `u`, `w` and a sign `s`, the twist by `u` and
the inverse twist by `w` are, up to a monomial map, automorphisms that add to a generator its shift
by `s u` or `s w`: for `s = 1` the twists themselves, for `s = -1` the inverse ones in the opposite
directions. -/
theorem exists_signed_twists (hω : ∀ x, ω x x = 0) {u w : J → ℤ} (huw : ω u w = 0) {s : ℤ}
    (hs : s = 1 ∨ s = -1) :
    ∃ A B : FractionField R t ω ≃ₐ[R] FractionField R t ω,
      (∀ y, ω y u = 0 → A (toFractionField t ω (e t ω y)) = toFractionField t ω (e t ω y)) ∧
      (∀ y, ω y u = 1 → A (toFractionField t ω (e t ω y)) =
        toFractionField t ω (e t ω y) + toFractionField t ω (e t ω (y + s • u))) ∧
      (∀ y, ω y w = 0 → B (toFractionField t ω (e t ω y)) = toFractionField t ω (e t ω y)) ∧
      (∀ y, ω y w = -1 → B (toFractionField t ω (e t ω y)) =
        toFractionField t ω (e t ω y) + toFractionField t ω (e t ω (y + s • w))) ∧
      (∀ Φ : FractionField R t ω ≃ₐ[R] FractionField R t ω,
        (∀ z, Φ (twist hω u z) = twist hω u (Φ z)) →
        (∀ z, Φ (twist hω (-u) z) = twist hω (-u) (Φ z)) → ∀ z, Φ (A z) = A (Φ z)) ∧
      (∀ v, ω v w = 0 → ∀ z, B (twist hω v z) = twist hω v (B z)) ∧
      ∀ y, twist hω u ((twist hω w).symm (toFractionField t ω (e t ω y))) =
        A (B (toFractionField t ω
          (e t ω (if s = 1 then y else y - ω y w • w + ω y u • u)))) := by
  rcases hs with rfl | rfl
  · refine ⟨twist hω u, (twist hω w).symm, fun y h => twist_e_of_eq_zero hω h, fun y h => ?_,
      fun y h => ?_, fun y h => ?_, fun Φ h _ => h, fun v h z => ?_, fun y => by rw [if_pos rfl]⟩
    · rw [one_smul, twist_e_of_eq_one hω h]
    · exact (AlgEquiv.symm_apply_eq _).2 (twist_e_of_eq_zero hω h).symm
    · rw [one_smul, twist_symm_e_of_eq_neg_one hω h]
    · exact (comm_symm (twist_comm hω h) z).symm
  · have hc : ∀ z, twist (R := R) (t := t) hω (-w) (twist hω (-u) z) =
        twist hω (-u) (twist hω (-w) z) := twist_comm hω (by
      rw [map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg, form_antisymm hω, huw, neg_zero])
    refine ⟨(twist hω (-u)).symm, twist hω (-w), fun y h => ?_, fun y h => ?_, fun y h => ?_,
      fun y h => ?_, fun Φ _ h => comm_symm h, fun v h => ?_, fun y => ?_⟩
    · exact (AlgEquiv.symm_apply_eq _).2 (twist_e_of_eq_zero hω (by rw [map_neg, h, neg_zero])).symm
    · rw [neg_one_smul, twist_symm_e_of_eq_neg_one hω (by rw [map_neg, h])]
    · exact twist_e_of_eq_zero hω (by rw [map_neg, h, neg_zero])
    · rw [neg_one_smul, twist_e_of_eq_one hω (by rw [map_neg, h, neg_neg])]
    · exact twist_comm hω (by
        rw [map_neg, AddMonoidHom.neg_apply, form_antisymm hω, h, neg_zero, neg_zero])
    · have h1 : ω w u = 0 := by rw [form_antisymm hω, huw, neg_zero]
      rw [twist_symm_e_eq, if_neg (by norm_num), twist_comm hω (v := u) (w := -w)
        (by rw [map_neg, huw, neg_zero]), twist_e_eq_symm, comm_symm hc, map_sub, map_zsmul,
        AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, h1, smul_zero, sub_zero]

/-- The values of the composite of a twist with the inverse of a twist in an orthogonal
direction. -/
theorem twist_twist_symm_e (hω : ∀ x, ω x x = 0) {v w : J → ℤ} (hwv : ω w v = 0) (y : J → ℤ) :
    twist (R := R) (t := t) hω v ((twist hω w).symm (toFractionField t ω (e t ω y))) =
      (dilogRatio t (toFractionField t ω (e t ω w)) (ω y w))⁻¹ *
        (dilogRatio t (toFractionField t ω (e t ω v)) (ω y v) * toFractionField t ω (e t ω y)) := by
  have hmap : ∀ x s, twist (R := R) (t := t) hω v (dilogRatio t x s) =
      dilogRatio t (twist hω v x) s := fun x s =>
    DilogTwist.map_ratio (twist hω v).toAlgHom t x s
  rw [twist_symm_e, map_mul, map_inv₀, hmap, twist_e_of_eq_zero hω hwv, twist_e]

/-- **Isometries carry twists to twists**: if an algebra isomorphism sends the generators `e x` to
`Φ (e (S x))` for an isometry `S`, it carries the twists in two orthogonal directions `v`, `w` to
the twists in the directions `S v`, `S w`. -/
theorem map_twist_twist_symm {ω' : (J' → ℤ) →+ (J' → ℤ) →+ ℤ} (hω : ∀ x, ω x x = 0)
    (hω' : ∀ x, ω' x x = 0) {φ : FractionField R t ω' ≃ₐ[R] FractionField R t ω}
    {Φ : FractionField R t ω ≃ₐ[R] FractionField R t ω} {S : (J' → ℤ) →+ (J → ℤ)}
    (hS : ∀ x y, ω (S x) (S y) = ω' x y)
    (hφ : ∀ x, φ (toFractionField t ω' (e t ω' x)) = Φ (toFractionField t ω (e t ω (S x))))
    {v w : J' → ℤ} (hwv : ω' w v = 0) (y : J' → ℤ) :
    φ (twist hω' v ((twist hω' w).symm (toFractionField t ω' (e t ω' y)))) =
      Φ (twist hω (S v) ((twist hω (S w)).symm (toFractionField t ω (e t ω (S y))))) := by
  have h1 : ∀ x s, φ (dilogRatio t x s) = dilogRatio t (φ x) s := fun x s =>
    DilogTwist.map_ratio φ.toAlgHom t x s
  have h2 : ∀ x s, Φ (dilogRatio t x s) = dilogRatio t (Φ x) s := fun x s =>
    DilogTwist.map_ratio Φ.toAlgHom t x s
  rw [twist_twist_symm_e hω' hwv, twist_twist_symm_e hω (by rw [hS, hwv]), map_mul, map_mul,
    map_mul, map_mul, map_inv₀, map_inv₀, h1, h1, h2, h2, hφ, hφ, hφ, hS, hS]

end FurtherTheorems.QuantumDouble
