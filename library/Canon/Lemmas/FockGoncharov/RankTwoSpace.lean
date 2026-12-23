import Canon.Skein.Cluster.FockGoncharov.PositiveSpace
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# A two-chart positive space of rank two

The plane torus `𝔾_m²` with two charts glued by the positive birational map
`x ↦ x, y ↦ y (1 + x)`: the smallest positive space with a transition that is not monomial. The
examples for `Canon.Skein.Cluster.FockGoncharov.Scheme` are about it.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Module

namespace SchemeSanity

/-- The chaotic groupoid on `α`: exactly one morphism between any two objects. -/
def Chaotic (α : Type) : Type := α

/-- The groupoid structure of `Chaotic α`. -/
instance (α : Type) : Groupoid (Chaotic α) where
  Hom _ _ := Unit
  id _ := ()
  comp _ _ := ()
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl
  inv _ := ()
  inv_comp _ := rfl
  comp_inv _ := rfl

/-- An element of `α` as an object of `Chaotic α`. -/
def Chaotic.of {α : Type} (a : α) : Chaotic α := a

/-- The unique morphism `a ⟶ b` of `Chaotic α`. -/
def Chaotic.hom {α : Type} (a b : Chaotic α) : a ⟶ b := ()

/-- A chaotic groupoid on a non-empty type is connected. -/
instance (α : Type) [Nonempty α] : IsConnected (Chaotic α) :=
  IsConnected.of_induct (j₀ := Chaotic.of (Classical.arbitrary α)) fun _ h0 h j =>
    (h (Chaotic.hom _ j)).1 h0

namespace RankTwo

/-- Ring maps out of `ℚ[ℤⁿ]` agreeing on the coordinates `x_j` agree. -/
theorem laurent_ringHom_ext {n : ℕ} {S : Type*} [CommRing S] {f g : (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) →+* S}
    (h : ∀ j, f ((AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ))) = g ((AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)))) : f = g := by
  classical
  refine AddMonoidAlgebra.ringHom_ext (fun q => ?_) (fun v => ?_)
  · exact RingHom.congr_fun (Subsingleton.elim (f.comp AddMonoidAlgebra.singleZeroRingHom)
      (g.comp AddMonoidAlgebra.singleZeroRingHom)) q
  let H : AddSubgroup (Fin n →₀ ℤ) :=
    { carrier := {v | f (.single v 1) = g (.single v 1)}
      zero_mem' := by
        change f (.single 0 1) = g (.single 0 1)
        rw [← AddMonoidAlgebra.one_def, map_one, map_one]
      add_mem' := fun {v w} hv hw => by
        change f (.single (v + w) 1) = g (.single (v + w) 1)
        rw [← one_mul (1 : ℚ), ← AddMonoidAlgebra.single_mul_single, map_mul, map_mul]
        exact congrArg₂ _ hv hw
      neg_mem' := fun {v} hv => by
        have e : (AddMonoidAlgebra.single v 1 : (AddMonoidAlgebra ℚ (Fin n →₀ ℤ))) * .single (-v) 1 = 1 := by
          rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
            ← AddMonoidAlgebra.one_def]
        change f (.single (-v) 1) = g (.single (-v) 1)
        calc f (.single (-v) 1) = f (.single (-v) 1) * (g (.single v 1) * g (.single (-v) 1)) := by
              rw [← map_mul, e, map_one, mul_one]
          _ = g (.single (-v) 1) := by
              rw [← hv, ← mul_assoc, mul_comm (f _), ← map_mul, e, map_one, one_mul] }
  change v ∈ H
  induction v using Finsupp.induction_linear with
  | zero => exact H.zero_mem
  | add v w hv hw => exact H.add_mem hv hw
  | single j k =>
    rw [← Finsupp.smul_single_one]
    exact H.zsmul_mem (h j) k

/-- `1 + x`. -/
def u2 : (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) := 1 + (AddMonoidAlgebra.single (Finsupp.single 0 (1 : ℤ)) (1 : ℚ))

/-- `ℚ[ℤ²][(1 + x)⁻¹]`. -/
abbrev S2 : Type := Localization.Away u2

/-- The unit `x_j` of `ℚ[ℤ²][(1 + x)⁻¹]`. -/
def xUnit (j : Fin 2) : S2ˣ :=
  ⟨algebraMap _ _ ((AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ))), algebraMap _ _ (AddMonoidAlgebra.single (-Finsupp.single j 1) 1 : (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))), by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul,
      ← AddMonoidAlgebra.one_def, map_one], by
    rw [← map_mul, AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul,
      ← AddMonoidAlgebra.one_def, map_one]⟩

/-- The unit `1 + x`. -/
def uUnit : S2ˣ := (IsLocalization.Away.algebraMap_isUnit u2).unit

/-- `X^v ↦ x^{v₀} (y c)^{v₁}`. -/
def twistHom (c : S2ˣ) : Multiplicative (Fin 2 →₀ ℤ) →* S2 where
  toFun v := ((xUnit 0 ^ (v.toAdd 0) * (xUnit 1 * c) ^ (v.toAdd 1) : S2ˣ) : S2)
  map_one' := by simp
  map_mul' v w := by
    simp only [toAdd_mul, Finsupp.coe_add, Pi.add_apply, zpow_add, Units.val_mul]
    ring

/-- `x ↦ x, y ↦ y c` on `ℚ[ℤ²]`. -/
def twist (c : S2ˣ) : (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) →+* S2 :=
  (AddMonoidAlgebra.lift ℚ S2 (Fin 2 →₀ ℤ) (twistHom c)).toRingHom

/-- The map `twist c` sends the coordinate `x₀` to `x₀` and the coordinate `x₁` to `x₁ c`. -/
theorem twist_x (c : S2ˣ) (j : Fin 2) :
    twist c ((AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ))) = if j = 0 then (xUnit 0 : S2) else xUnit 1 * c := by
  rw [twist, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AddMonoidAlgebra.lift_single,
    one_smul]
  fin_cases j <;> simp [twistHom]

/-- The map `twist c` sends `1 + x` to its image in `ℚ[ℤ²][(1 + x)⁻¹]`. -/
theorem twist_u2 (c : S2ˣ) : twist c u2 = algebraMap _ _ u2 := by
  change twist c (1 + (AddMonoidAlgebra.single (Finsupp.single 0 (1 : ℤ)) (1 : ℚ))) = algebraMap _ _ (1 + (AddMonoidAlgebra.single (Finsupp.single 0 (1 : ℤ)) (1 : ℚ)))
  rw [map_add, map_one, twist_x, if_pos rfl, map_add, map_one]
  rfl

/-- The extension of `twist c` to `ℚ[ℤ²][(1 + x)⁻¹]`. -/
def twistLoc (c : S2ˣ) : S2 →+* S2 :=
  IsLocalization.Away.lift u2 (g := twist c) (by
    rw [twist_u2]; exact IsLocalization.Away.algebraMap_isUnit u2)

/-- On the image of a Laurent polynomial `a` the map `twistLoc c` takes the value `twist c a`. -/
theorem twistLoc_algebraMap (c : S2ˣ) (a : (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))) :
    twistLoc c (algebraMap _ _ a) = twist c a :=
  IsLocalization.lift_eq _ _

/-- The map `twistLoc c` fixes the unit `1 + x`. -/
theorem twistLoc_uUnit (c : S2ˣ) : twistLoc c (uUnit : S2) = uUnit := by
  change twistLoc c (algebraMap _ _ u2) = algebraMap _ _ u2
  rw [twistLoc_algebraMap, twist_u2]

/-- The map `twistLoc c` fixes the inverse of the unit `1 + x`. -/
theorem twistLoc_uUnit_inv (c : S2ˣ) : twistLoc c (↑uUnit⁻¹ : S2) = ↑uUnit⁻¹ := by
  calc twistLoc c (↑uUnit⁻¹ : S2) = twistLoc c ↑uUnit⁻¹ * (twistLoc c ↑uUnit * ↑uUnit⁻¹) := by
        rw [twistLoc_uUnit, Units.mul_inv, mul_one]
    _ = ↑uUnit⁻¹ := by rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

/-- The map `twistLoc c` sends the unit `x₀` to `x₀` and the unit `x₁` to `x₁ c`. -/
theorem twistLoc_x (c : S2ˣ) (j : Fin 2) :
    twistLoc c (xUnit j : S2) = if j = 0 then (xUnit 0 : S2) else xUnit 1 * c :=
  (twistLoc_algebraMap c _).trans (twist_x c j)

/-- If `twistLoc c` fixes `d` and `c * d = 1`, then `twistLoc c` composed with `twistLoc d` is the
identity. -/
theorem twistLoc_comp {c d : S2ˣ} (hd : twistLoc c (d : S2) = d) (hcd : c * d = 1) :
    (twistLoc c).comp (twistLoc d) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers u2) (laurent_ringHom_ext fun j => ?_)
  simp only [RingHom.comp_apply, RingHom.id_apply]
  change twistLoc c (twistLoc d (xUnit j)) = xUnit j
  rw [twistLoc_x]
  fin_cases j
  · simp [twistLoc_x]
  · simp only [Fin.mk_one, one_ne_zero, if_false, map_mul, twistLoc_x, hd, mul_assoc]
    rw [← Units.val_mul, hcd, Units.val_one, mul_one]

/-- `x ↦ x, y ↦ y(1 + x)` on `ℚ[ℤ²][(1 + x)⁻¹]`. -/
def rankTwoLoc : S2 ≃+* S2 :=
  RingEquiv.ofRingHom (twistLoc uUnit) (twistLoc uUnit⁻¹)
    (twistLoc_comp (twistLoc_uUnit_inv _) (mul_inv_cancel _))
    (twistLoc_comp (twistLoc_uUnit _) (inv_mul_cancel _))

/-- The function field `ℚ(x, y)` of `𝔾_m²`. -/
abbrev K2 : Type := (torusScheme ℚ (Fin 2 →₀ ℤ)).functionField

/-- The Laurent polynomial `1 + x` is not zero. -/
theorem u2_ne_zero : u2 ≠ 0 := by
  intro h
  have h0 := congrArg (fun a : (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) => a.coeff 0) h
  simp only [u2, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.add_apply, AddMonoidAlgebra.coeff_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h0
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (Finsupp.single_ne_zero.mpr one_ne_zero).symm,
    add_zero] at h0
  exact one_ne_zero h0

/-- The image of `1 + x` in the function field `ℚ(x, y)` is a unit. -/
theorem isUnit_algebraMap_u2 : IsUnit (algebraMap ((AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))) K2 u2) :=
  isUnit_iff_ne_zero.mpr ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 u2_ne_zero)

/-- The function field `ℚ(x, y)` is an algebra over `ℚ[ℤ²][(1 + x)⁻¹]`, by the map that extends the
inclusion of the Laurent polynomials. -/
instance : Algebra S2 K2 :=
  (IsLocalization.Away.lift u2 (g := algebraMap ((AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))) K2) isUnit_algebraMap_u2).toAlgebra

/-- The algebra structures of `ℚ[ℤ²]`, `ℚ[ℤ²][(1 + x)⁻¹]` and `ℚ(x, y)` are compatible. -/
instance : IsScalarTower ((AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))) S2 K2 :=
  IsScalarTower.of_algebraMap_eq fun _ => (IsLocalization.lift_eq _ _).symm

/-- The function field `ℚ(x, y)` is the field of fractions of `ℚ[ℤ²][(1 + x)⁻¹]`. -/
instance : IsFractionRing S2 K2 :=
  IsFractionRing.isFractionRing_of_isDomain_of_isLocalization (Submonoid.powers u2) S2 K2

/-- `x ↦ x, y ↦ y(1 + x)` on `ℚ(x, y)`. -/
def rankTwoPullback : K2 ≃+* K2 := IsFractionRing.ringEquivOfRingEquiv rankTwoLoc

/-- On the image of a Laurent polynomial `a` the automorphism `rankTwoPullback` takes the value of
`twist uUnit a` in `ℚ(x, y)`. -/
theorem rankTwoPullback_algebraMap (a : (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))) :
    rankTwoPullback (algebraMap _ _ a) = algebraMap S2 K2 (twist uUnit a) := by
  rw [IsScalarTower.algebraMap_apply ((AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))) S2 K2, rankTwoPullback,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact congrArg _ (twistLoc_algebraMap _ _)

/-- The automorphism `rankTwoPullback` fixes the coordinate `x`. -/
theorem rankTwoPullback_x0 :
    rankTwoPullback (algebraMap _ _ ((AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : ℚ)))) = algebraMap _ _ ((AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : ℚ))) := by
  rw [rankTwoPullback_algebraMap, twist_x, if_pos rfl]
  exact (IsScalarTower.algebraMap_apply ((AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))) S2 K2 _).symm

/-- The automorphism `rankTwoPullback` sends the coordinate `y` to `y (1 + x)`. -/
theorem rankTwoPullback_x1 : rankTwoPullback (algebraMap _ _ ((AddMonoidAlgebra.single (Finsupp.single (1 : Fin 2) (1 : ℤ)) (1 : ℚ)))) =
    algebraMap _ _ ((AddMonoidAlgebra.single (Finsupp.single (1 : Fin 2) (1 : ℤ)) (1 : ℚ))) * (1 + algebraMap _ _ ((AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : ℚ)))) := by
  rw [rankTwoPullback_algebraMap, twist_x, if_neg (by decide), map_mul]
  change algebraMap S2 K2 (algebraMap _ _ ((AddMonoidAlgebra.single (Finsupp.single (1 : Fin 2) (1 : ℤ)) (1 : ℚ)))) *
    algebraMap S2 K2 (algebraMap _ _ u2) = _
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, u2, map_add, map_one]

/-- The image of each coordinate `x_j` in `ℚ(x, y)` is a positive rational function on the torus. -/
theorem algebraMap_x_mem (j : Fin 2) :
    algebraMap ((AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))) K2 ((AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ))) ∈ latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ) :=
  ((PositiveTorus.standard 2).character (Finsupp.single j 1)).2

/-- Every coefficient of the Laurent polynomial `1 + x` is non-negative. -/
theorem coeff_u2_nonneg (m : Fin 2 →₀ ℤ) : 0 ≤ u2.coeff m := by
  simp only [u2, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.one_def,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

/-- The function `1 + x` of `ℚ(x, y)` is a positive rational function on the torus. -/
theorem one_add_x0_mem : (1 + algebraMap ((AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))) K2 ((AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : ℚ)))) ∈
    latticeTorus.positiveRationalFunctions (Fin 2 →₀ ℤ) := by
  refine ⟨u2, 1, u2_ne_zero, one_ne_zero, coeff_u2_nonneg, fun m => ?_, ?_⟩
  · simp only [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [map_one, mul_one, u2, map_add, map_one]

/-- The function `1 + x` of `ℚ(x, y)` is not zero. -/
theorem one_add_x0_ne_zero : (1 + algebraMap ((AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ))) K2 ((AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : ℚ)))) ≠ 0 :=
  latticeTorus.ne_zero_of_mem_positiveRationalFunctions one_add_x0_mem

/-- The inverse of `rankTwoPullback` sends the coordinate `y` to `y (1 + x)⁻¹`. -/
theorem rankTwoPullback_symm_x1 : rankTwoPullback.symm (algebraMap _ _ ((AddMonoidAlgebra.single (Finsupp.single (1 : Fin 2) (1 : ℤ)) (1 : ℚ)))) =
    algebraMap _ _ ((AddMonoidAlgebra.single (Finsupp.single (1 : Fin 2) (1 : ℤ)) (1 : ℚ))) * (1 + algebraMap _ _ ((AddMonoidAlgebra.single (Finsupp.single (0 : Fin 2) (1 : ℤ)) (1 : ℚ))))⁻¹ := by
  rw [RingEquiv.symm_apply_eq, map_mul, map_inv₀, map_add, map_one, rankTwoPullback_x0,
    rankTwoPullback_x1, mul_assoc, mul_inv_cancel₀ one_add_x0_ne_zero, mul_one]

/-- `x ↦ x, y ↦ y(1 + x)`, a positive birational automorphism of `𝔾_m²`. -/
def rankTwoIso : PositiveBirationalIso (PositiveTorus.standard 2) (PositiveTorus.standard 2) where
  pullback := rankTwoPullback
  mapsTo_pullback := latticeTorus.mapsTo_positiveRationalFunctions_of_basis
    rankTwoPullback.toRingHom <| Fin.forall_fin_two.mpr
      ⟨by
        change rankTwoPullback _ ∈ _
        rw [rankTwoPullback_x0]; exact algebraMap_x_mem 0,
      by
        change rankTwoPullback _ ∈ _
        rw [rankTwoPullback_x1]
        exact latticeTorus.mul_mem_positiveRationalFunctions (algebraMap_x_mem 1) one_add_x0_mem⟩
  mapsTo_pullback_symm := latticeTorus.mapsTo_positiveRationalFunctions_of_basis
    rankTwoPullback.symm.toRingHom <| Fin.forall_fin_two.mpr
      ⟨by
        change rankTwoPullback.symm _ ∈ _
        rw [rankTwoPullback.symm_apply_eq.mpr rankTwoPullback_x0.symm]
        exact algebraMap_x_mem 0,
      by
        change rankTwoPullback.symm _ ∈ _
        rw [rankTwoPullback_symm_x1]
        exact latticeTorus.mul_mem_positiveRationalFunctions (algebraMap_x_mem 1)
          (latticeTorus.inv_mem_positiveRationalFunctions one_add_x0_mem)⟩

/-- The coordinate `l(X^v) ∈ A` of a tropical point. -/
def coord {H : PositiveTorus} {A : Type} [AddCommGroup A] [LinearOrder A] [IsOrderedAddMonoid A]
    (l : H.Point (Tropical Aᵒᵈ)) (v : H.Λ) : A :=
  OrderDual.ofDual (Tropical.untrop (l.toFun (H.character v)))

/-- `𝔾_m²` as an object of the groupoid of positive birational isomorphisms. -/
abbrev std2B : PositiveTorus.Birational := PositiveTorus.standard 2

/-- The chart maps of the two-chart space: `true ↦ ψ`, `false ↦ 𝟙`. -/
def chartMap : Bool → (std2B ⟶ std2B)
  | true => rankTwoIso
  | false => 𝟙 std2B

/-- `𝔾_m²` with two charts glued by `x ↦ x, y ↦ y(1 + x)` (from chart `true` to chart `false`). -/
def rankTwoSpace : PositiveSpace.{0} where
  G := Chaotic Bool
  ψ :=
    { obj := fun _ => std2B
      map := fun {a b} _ => chartMap a ≫ Groupoid.inv (chartMap b)
      map_id := fun a => Groupoid.comp_inv (chartMap a)
      map_comp := fun {a b c} _ _ => by
        rw [Category.assoc, ← Category.assoc (Groupoid.inv (chartMap b)), Groupoid.inv_comp,
          Category.id_comp] }

/-- The evaluation `x ↦ -1, y ↦ 1` of `ℚ[ℤ²]`. -/
def evalNegOne : (AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)) →+* ℚ :=
  (AddMonoidAlgebra.lift ℚ ℚ (Fin 2 →₀ ℤ)
    { toFun := fun v => (-1 : ℚ) ^ (v.toAdd 0)
      map_one' := by simp
      map_mul' := fun v w => by simp [zpow_add₀] }).toRingHom

/-- The evaluation `evalNegOne` at `x = -1`, `y = 1` sends `1 + x` to zero. -/
theorem evalNegOne_u2 : evalNegOne u2 = 0 := by
  simp [evalNegOne, u2, AddMonoidAlgebra.lift_single]

end RankTwo

end SchemeSanity
