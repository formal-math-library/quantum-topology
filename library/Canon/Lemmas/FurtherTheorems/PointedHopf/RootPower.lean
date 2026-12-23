import Canon.Lemmas.FurtherTheorems.PointedHopf.LinkedHopf
import Canon.FurtherTheorems.PointedHopf.RootVector

/-!
# The root vectors of `U(D, λ)`

The root vectors of `U(D, λ)` are those of the positive components of the datum, up to nonzero
scalars.  In particular they do not depend on the choice of the elements of the free algebra that
represent them.

## Main statements

* `FurtherTheorems.PointedHopf.FiniteCartanDatum.IsRootVector.exists_eq_smul`: the root vectors.
* `FurtherTheorems.PointedHopf.FiniteCartanDatum.IsRootVector.lift_eq_rootVector`: independence of the
  choice.
* `FurtherTheorems.PointedHopf.exists_rootPower_eq`: their powers.
-/

noncomputable section

open FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

variable {θ : ℕ} {Γ k : Type*} [CommGroup Γ] [Field k] {D : FiniteCartanDatum θ Γ k}

namespace FiniteCartanDatum

/-- The scalars of the cocycle are not zero. -/
theorem cocycle_ne_zero (ζ : kˣ) (i j : Fin θ) : D.cocycle ζ i j ≠ 0 := by
  rw [cocycle]
  split_ifs
  exacts [Units.ne_zero _, one_ne_zero]

/-- The cocycle relates the braiding of the datum to the one of the quantum group. -/
theorem baseBraiding_mul_cocycle {ζ : kˣ} {i : Fin θ} (hi : D.χ i (D.g i) = ζ ^ (2 * D.d i))
    (j : Fin θ) : baseBraiding D.toCartanDatum ζ i j * D.cocycle ζ i j =
      D.toDatum.braiding i j * D.cocycle ζ j i := by
  have hs : D.pairing j i = D.pairing i j := (D.symm i j).symm
  have h2 : D.χ j (D.g i) * D.χ i (D.g j) = ζ ^ (2 * D.pairing i j) := by
    rw [D.cartan_condition, hi, ← zpow_natCast, ← zpow_mul]
    congr 1
    push_cast
    exact mul_assoc _ _ _
  change ((ζ ^ D.pairing i j : kˣ) : k) * _ = ((D.χ j (D.g i) : kˣ) : k) * _
  rw [cocycle, cocycle]
  obtain hij | rfl | hij := lt_trichotomy i j
  · rw [if_pos hij.le, if_neg hij.not_ge, ← Units.val_mul, mul_one, mul_left_comm,
      ← zpow_add, add_neg_cancel, zpow_zero, mul_one]
  · rw [if_pos le_rfl]
    congr 2
    rw [hi, ← zpow_natCast, QuantumGroup.CartanDatum.pairing, D.cartan_diag]
    congr 1
    push_cast
    ring
  · rw [if_pos hij.le, if_neg hij.not_ge, ← Units.val_mul, mul_one, hs, ← mul_assoc, h2,
      ← zpow_add]
    congr 2
    ring

variable [IsAlgClosed k] [CharZero k] [D.HasOddOrders]
  (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
    orderOf (D.χ i (D.g i)) ≠ 3)
  {w : List (Fin θ)} (hw : D.IsLongestWord w)

/-- **The root vectors of `U(D, λ)`.**  The elements that represent a root vector have, up to one
scalar, the value of the root vector of the positive components. -/
theorem IsRootVector.exists_eq_smul (lam : D.LinkingParameters) (r : Fin w.length) :
    ∃ c : kˣ, ∀ x, D.IsRootVector w r x → lift k (LinkedHopfAlgebra.x lam) x =
      (c : k) • lift k (LinkedHopfAlgebra.x lam) ((componentsOf (D.isCartanType h3) hw).rootVec
        (PositiveComponents.position (D.isCartanType h3) D.cartan_condition hw r)) := by
  by_cases hr : ∃ x, D.IsRootVector w r x
  · obtain ⟨_, _, ζ, hodd, hζ, _⟩ := hr
    obtain ⟨c, hc⟩ := PositiveComponents.exists_eq_smul_rootVec (D := D.toDatum) (D.isCartanType h3)
      D.cartan_condition hw hodd hζ (D.cocycle_ne_zero ζ)
      fun a b ha _ => D.baseBraiding_mul_cocycle (hζ a ha) b
    refine ⟨c, fun x ⟨hx, ζ', hodd', hζ', e⟩ => hc x hx ?_ _
      (LinkedHopfAlgebra.isRealisation (D.isCartanType h3) hw lam).rel⟩
    obtain rfl : ζ' = ζ :=
      (PositiveComponents.ofWord_ζ (D := D.toDatum) (D.isCartanType h3) D.cartan_condition hw hodd'
        hζ').symm.trans (PositiveComponents.ofWord_ζ (D := D.toDatum) (D.isCartanType h3)
          D.cartan_condition hw hodd hζ)
    exact (D.isOddCartanType.eq_posRootVector_iff hw r hodd hζ).2 e
  · exact ⟨1, fun x hx => absurd ⟨x, hx⟩ hr⟩

end FiniteCartanDatum

variable [IsAlgClosed k] [CharZero k] [D.HasOddOrders]
  (h3 : ∀ i j m, D.cartan i j = -2 → m ≠ i → m ≠ j → D.component m = D.component i →
    orderOf (D.χ i (D.g i)) ≠ 3)
  (lam : D.LinkingParameters) {w : List (Fin θ)} (hw : D.IsLongestWord w)

/-- **The root vector does not depend on the element of the free algebra** that represents it. -/
theorem FiniteCartanDatum.IsRootVector.lift_eq_rootVector {r : Fin w.length}
    {x : FreeAlgebra k (Fin θ)} (hx : D.IsRootVector w r x) :
    lift k (LinkedHopfAlgebra.x lam) x = rootVector h3 lam hw r := by
  obtain ⟨c, hc⟩ := FiniteCartanDatum.IsRootVector.exists_eq_smul h3 hw lam r
  exact (hc x hx).trans (hc _ (D.exists_isRootVector r h3 hw).choose_spec).symm

/-- The positions of the word as positive roots. -/
def positionEquiv : Fin w.length ≃ (componentsOf (D.isCartanType h3) hw).Position :=
  .ofBijective _ (PositiveComponents.position_bijective (D.isCartanType h3) D.cartan_condition hw)

/-- **The powers `z_r` of the root vectors** are those of the positive components, up to nonzero
scalars. -/
theorem exists_rootPower_eq (r : Fin w.length) : ∃ c : kˣ, rootPower h3 lam hw r =
    (c : k) • lift k (LinkedHopfAlgebra.x lam)
      ((componentsOf (D.isCartanType h3) hw).rootPower (positionEquiv h3 hw r)) := by
  obtain ⟨c, hc⟩ := FiniteCartanDatum.IsRootVector.exists_eq_smul h3 hw lam r
  have e : ((componentsOf (D.isCartanType h3) hw).part (positionEquiv h3 hw r).1).l =
      D.rootOrder w r :=
    PositiveComponents.l_position (D := D.toDatum) (D.isCartanType h3) D.cartan_condition hw r
  refine ⟨c ^ D.rootOrder w r, ?_⟩
  rw [PositiveComponents.rootPower, e, map_pow, Units.val_pow_eq_pow_val, ← smul_pow]
  exact congrArg (· ^ _) (hc _ (D.exists_isRootVector r h3 hw).choose_spec)

end FurtherTheorems.PointedHopf
