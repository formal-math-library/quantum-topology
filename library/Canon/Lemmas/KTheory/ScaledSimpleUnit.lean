/-
The complex `R → R`, `x ↦ a x`: its simple stabilizations, and determinants of classes of units.
-/
import Canon.Lemmas.KTheory.ScaledSimple
import Canon.Lemmas.KTheory.TorsionUnique

/-!
# The complex `R → R`, `x ↦ a x`

* `BasedChainComplex.isUnit_of_simpleStabilization_scaledSimple`: if the complex `R → R`,
  `x ↦ a x`, in the degrees `1` and `0` has a simple stabilization, then `a` is a unit.
* `BasedChainComplex.isoTorsion_eq_unitClass_of_scaledSimple`: every simple stabilization of
  this complex, for a unit `a`, has the torsion `[a]`.
* `BasedChainComplex.isoTorsion_eq_inv_unitClass_of_scaledSimple_two`: one degree higher, the
  torsion is `[a]⁻¹`.
* `AlgebraicKTheory.ReducedK₁.det_unitClass`, `AlgebraicKTheory.mk_units_eq_iff`: the determinant
  of the class of a unit, and equality of classes of units up to sign.
-/

universe u

open CategoryTheory AlgebraicKTheory BasedModule

noncomputable section

namespace BasedChainComplex

variable {R : Type u} [Ring R]

/-- If the complex `R → R`, `x ↦ a x`, in the degrees `1` and `0` has a simple stabilization,
then `a` is a unit: the complex is acyclic, so the multiplication by `a` is bijective. -/
theorem isUnit_of_simpleStabilization_scaledSimple (a : R)
    (s : (scaledSimple (oneRank 1) (oneRank_finite 1) a).SimpleStabilization) : IsUnit a := by
  have hk1 : oneRank 1 ((-1 : ℤ) + 1 + 1) = 1 := if_pos (by norm_num)
  let i₀ : Fin (oneRank 1 ((-1 : ℤ) + 1 + 1)) := ⟨0, by rw [hk1]; exact Nat.one_pos⟩
  -- the multiplication by `a` is onto
  have hz := scaledSimple_d_apply (R := R) (oneRank 1) (oneRank_finite 1) a (-1) 0 (fun _ => 1)
  rw [map_zero] at hz
  obtain ⟨y, hy⟩ := s.exists_d_eq (-1) ((0, fun _ => 1) :
    (Fin (oneRank 1 ((-1 : ℤ) + 1)) → Rᵐᵒᵖ) × (Fin (oneRank 1 ((-1 : ℤ) + 1 + 1)) → Rᵐᵒᵖ)) hz
  have hy' := hy.symm.trans
    (scaledSimple_d_apply (R := R) (oneRank 1) (oneRank_finite 1) a (-1 + 1) y.1 y.2)
  have h1 : (1 : Rᵐᵒᵖ) = y.1 i₀ * MulOpposite.op a := congrFun (congrArg Prod.snd hy') i₀
  have hab : a * MulOpposite.unop (y.1 i₀) = 1 := by
    have h2 := congrArg MulOpposite.unop h1
    rw [MulOpposite.unop_mul, MulOpposite.unop_op, MulOpposite.unop_one] at h2
    exact h2.symm
  -- the multiplication by `a` is one to one
  have hw := scaledSimple_d_apply (R := R) (oneRank 1) (oneRank_finite 1) a (-1 + 1)
    (fun _ => MulOpposite.op (MulOpposite.unop (y.1 i₀) * a - 1)) 0
  have hw0 : scaleMap (oneRank 1 ((-1 : ℤ) + 1 + 1)) a
      (fun _ => MulOpposite.op (MulOpposite.unop (y.1 i₀) * a - 1)) = 0 := by
    funext i
    rw [scaleMap_apply, ← MulOpposite.op_mul, mul_sub, ← mul_assoc, hab, one_mul, mul_one,
      sub_self]
    rfl
  rw [hw0] at hw
  obtain ⟨v, hv⟩ := s.exists_d_eq (-1 + 1) _ hw
  have hv' := hv.symm.trans
    (scaledSimple_d_apply (R := R) (oneRank 1) (oneRank_finite 1) a (-1 + 1 + 1) v.1 v.2)
  have h3 : MulOpposite.op (MulOpposite.unop (y.1 i₀) * a - 1) = 0 :=
    congrFun (congrArg Prod.fst hv') i₀
  have hba : MulOpposite.unop (y.1 i₀) * a = 1 :=
    sub_eq_zero.1 (MulOpposite.op_injective h3)
  exact ⟨⟨a, MulOpposite.unop (y.1 i₀), hab, hba⟩, rfl⟩

/-- Every simple stabilization of the complex `R → R`, `x ↦ a x`, in the degrees `1` and `0`,
for a unit `a`, has the torsion `[a]`. -/
theorem isoTorsion_eq_unitClass_of_scaledSimple (a : R) (u : Rˣ) (hu : (u : R) = a)
    (s : (scaledSimple (oneRank 1) (oneRank_finite 1) a).SimpleStabilization) :
    isoTorsion s.iso s.rank_eq = ReducedK₁.unitClass u := by
  subst hu
  exact (isoTorsion_eq_of_simpleStabilization _ s
    (scaledSimpleStab (oneRank 1) (oneRank_finite 1) u)).trans
      (isoTorsion_scaledSimpleStab_oneRank u)

attribute [local instance] AlgebraicKTheory.ReducedK₁.commGroup in
/-- The complex `R → R`, `x ↦ u x`, in the degrees `2` and `1`, for a unit `u`: the torsion of
its simple stabilization is the inverse of the class of `u`. -/
theorem isoTorsion_scaledSimpleStab_oneRank_two (u : Rˣ) :
    isoTorsion (scaledSimpleStab (oneRank 2) (oneRank_finite 2) u).iso
      (scaledSimpleStab (oneRank 2) (oneRank_finite 2) u).rank_eq =
        (ReducedK₁.unitClass u)⁻¹ := by
  rw [isoTorsion_scaledSimpleStab, finprod_eq_single _ (1 : ℤ) fun n hn => ?_]
  · rw [show oneRank 2 ((1 : ℤ) + 1) = 1 from if_pos one_add_one_eq_two, scalarClass_one,
      Int.negOnePow_one, Units.val_neg, Units.val_one, zpow_neg_one]
    rfl
  · rw [show oneRank 2 (n + 1) = 0 from if_neg fun h => hn (by omega), scalarClass_zero,
      QuotientGroup.mk_one, one_zpow]

/-- Every simple stabilization of the complex `R → R`, `x ↦ a x`, in the degrees `2` and `1`,
for a unit `a`, has the torsion `[a]⁻¹`. -/
theorem isoTorsion_eq_inv_unitClass_of_scaledSimple_two (a : R) (u : Rˣ) (hu : (u : R) = a)
    (s : (scaledSimple (oneRank 2) (oneRank_finite 2) a).SimpleStabilization) :
    isoTorsion s.iso s.rank_eq = (ReducedK₁.unitClass u)⁻¹ := by
  subst hu
  exact (isoTorsion_eq_of_simpleStabilization _ s
    (scaledSimpleStab (oneRank 2) (oneRank_finite 2) u)).trans
      (isoTorsion_scaledSimpleStab_oneRank_two u)

end BasedChainComplex

namespace AlgebraicKTheory

/-- The determinant of the class of a unit of a commutative ring is the class of the unit. -/
theorem ReducedK₁.det_unitClass {S : Type u} [CommRing S] (u : Sˣ) :
    ReducedK₁.det S (ReducedK₁.unitClass u) = QuotientGroup.mk u := by
  show (QuotientGroup.mk (Matrix.GeneralLinearGroup.det
    (Units.map (Matrix.scalar (Fin 1) : S →+* Matrix (Fin 1) (Fin 1) S).toMonoidHom u)) :
      Sˣ ⧸ Subgroup.zpowers (-1 : Sˣ)) = QuotientGroup.mk u
  refine congrArg _ (Units.ext ?_)
  simp [Matrix.det_unique]

/-- Two units of a commutative ring have the same class up to sign exactly when they agree or
are opposite. -/
theorem mk_units_eq_iff {S : Type u} [CommRing S] (a b : Sˣ) :
    (QuotientGroup.mk a : Sˣ ⧸ Subgroup.zpowers (-1 : Sˣ)) = QuotientGroup.mk b ↔
      b = a ∨ b = -a := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 h)
    rcases Int.even_or_odd k with hk' | hk'
    · left
      rw [hk'.neg_one_zpow] at hk
      exact (inv_mul_eq_one.1 hk.symm).symm
    · right
      rw [hk'.neg_one_zpow] at hk
      rw [← mul_inv_cancel_left a b, ← hk, mul_neg_one]
  · rintro (rfl | rfl)
    · rfl
    · refine QuotientGroup.eq.2 (Subgroup.mem_zpowers_iff.2 ⟨1, ?_⟩)
      rw [zpow_one, mul_neg, inv_mul_cancel]

/-- In `ℚˣ/±1` the class of `2` is not the class of `1`. -/
theorem mk_two_ne_one :
    (QuotientGroup.mk (Units.mk0 (2 : ℚ) two_ne_zero) : ℚˣ ⧸ Subgroup.zpowers (-1 : ℚˣ)) ≠ 1 := by
  intro h
  rw [← QuotientGroup.mk_one, mk_units_eq_iff] at h
  rcases h with h | h
  · exact absurd (congrArg Units.val h) (by norm_num)
  · exact absurd (congrArg Units.val h) (by norm_num)

/-- In `ℚˣ/±1` the class of `2` is not its own inverse. -/
theorem mk_two_ne_inv :
    (QuotientGroup.mk (Units.mk0 (2 : ℚ) two_ne_zero) : ℚˣ ⧸ Subgroup.zpowers (-1 : ℚˣ)) ≠
      (QuotientGroup.mk (Units.mk0 (2 : ℚ) two_ne_zero))⁻¹ := by
  intro h
  rw [← QuotientGroup.mk_inv, mk_units_eq_iff] at h
  rcases h with h | h
  · exact absurd (congrArg Units.val h) (by norm_num)
  · exact absurd (congrArg Units.val h) (by norm_num)

/-- Over `ℚ` the class of the unit `2` in the reduced `K₁` is not trivial. -/
theorem ReducedK₁.unitClass_two_ne_one :
    ReducedK₁.unitClass (Units.mk0 (2 : ℚ) two_ne_zero) ≠ 1 := fun h =>
  mk_two_ne_one (by rw [← ReducedK₁.det_unitClass, h, map_one])

/-- Over `ℚ` the class of the unit `2` in the reduced `K₁` is not its own inverse. -/
theorem ReducedK₁.unitClass_two_ne_inv :
    ReducedK₁.unitClass (Units.mk0 (2 : ℚ) two_ne_zero) ≠
      (ReducedK₁.unitClass (Units.mk0 (2 : ℚ) two_ne_zero))⁻¹ := fun h =>
  mk_two_ne_inv (by
    have h1 := congrArg (ReducedK₁.det ℚ) h
    rwa [map_inv, ReducedK₁.det_unitClass] at h1)

end AlgebraicKTheory
