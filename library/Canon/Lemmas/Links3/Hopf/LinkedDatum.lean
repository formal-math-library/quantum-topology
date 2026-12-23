/-
Data of finite Cartan type with linked vertices.
-/
import Canon.Lemmas.Links3.Hopf.CartanTypeExamples
import Canon.Lemmas.QuantumGroup.UhComp.PairMatrices
import Canon.Lemmas.RootSystem.SmallRank

/-!
# Data with linked vertices

The quantum group of `sl₂` with both of its halves comes from a datum of type `A₁ × A₁` over the
infinite cyclic group.

## Main definition

* `Published3.Links.CartanType.slTwoDatum v`: this datum.
-/

namespace Published3.Links.CartanType

open _root_.QuantumGroup CartanDatum

variable {k Γ : Type*} [Field k] [CommGroup Γ]

theorem isFiniteType_typeA1A1 : typeA1A1.IsFiniteType :=
  isFiniteType_of_fin_two _ (by decide)

/-- A datum of type `A₁ × A₁` from two elements and two characters of a group. -/
def datumA1A1 (g : Fin 2 → Γ) (χ : Fin 2 → Γ →* kˣ) (h1 : ∀ i, χ i (g i) ≠ 1)
    (h : χ 1 (g 0) * χ 0 (g 1) = 1) : CartanTypeDatum k Γ typeA1A1 where
  g := g
  χ := χ
  isFiniteType := isFiniteType_typeA1A1
  ne_one := h1
  cartan := by
    have h0 : ∀ i, typeA1A1.cartan i i = 2 := typeA1A1.cartan_diag
    have h2 : typeA1A1.cartan 0 1 = 0 := rfl
    have h3 : typeA1A1.cartan 1 0 = 0 := rfl
    refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
    · rw [h0, zpow_two]
    · rw [h2, zpow_zero]
      exact h
    · rw [h3, zpow_zero, mul_comm]
      exact h
    · rw [h0, zpow_two]

/-- The datum of the quantum group of `sl₂`. -/
def slTwoDatum (v : kˣ) (hv : v ^ 2 ≠ 1) : CartanTypeDatum k (Multiplicative ℤ) typeA1A1 :=
  datumA1A1 (fun _ => .ofAdd 1) ![zpowersHom kˣ (v ^ 2), (zpowersHom kˣ (v ^ 2))⁻¹]
    (Fin.forall_fin_two.2 ⟨by simpa using hv, by simpa using hv⟩) (by simp)

/-- The datum of the quantum group of `sl₂` at `v = 2`, over the rational numbers. -/
def rationalSlTwoDatum : CartanTypeDatum ℚ (Multiplicative ℤ) typeA1A1 :=
  slTwoDatum (Units.mk0 2 two_ne_zero) fun h => absurd (congrArg Units.val h) (by norm_num)

end Published3.Links.CartanType
