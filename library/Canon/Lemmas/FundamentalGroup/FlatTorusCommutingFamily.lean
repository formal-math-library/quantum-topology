/-
The homomorphisms from the fundamental group of the torus `ℝᵈ / ℤᵈ` to a group are the families
of `d` commuting elements.
-/
import Canon.Lemmas.FundamentalGroup.FlatTorus

/-!
# Homomorphisms from the fundamental group of a torus to a group

The fundamental group of the torus `ℝᵈ / ℤᵈ` is `ℤᵈ`, so its homomorphisms to a group `G`, which
need not be commutative, are the families of `d` elements of `G` which commute with each other:
the values on the generators.

## Main definitions and results

* `Manifold.FlatTorus.commutingFamilyEquiv d G`: the families of `d` commuting elements of `G`
  are the homomorphisms from `ℤᵈ` to `G`.
* `Manifold.FlatTorus.card_monoidHom_fundamentalGroup_eq_card_commutingFamily`: the number of
  the homomorphisms from the fundamental group of the torus, at any base point, is the number
  of these families.
* `Manifold.FlatTorus.card_commutingFamily_three_perm_three`: the symmetric group on three
  letters has forty-eight triples of commuting elements.
-/

namespace Manifold

namespace FlatTorus

variable {d : ℕ}

/-- **The homomorphisms from `ℤᵈ` to a group**, which need not be commutative, are the families
of `d` elements which commute with each other: a family goes to the homomorphism which takes
its values on the generators. -/
noncomputable def commutingFamilyEquiv (d : ℕ) (G : Type*) [Group G] :
    {g : Fin d → G // ∀ i j, g i * g j = g j * g i} ≃ ((Fin d → Multiplicative ℤ) →* G) :=
  ((Equiv.piCongrRight fun _ : Fin d => zpowersHom G).subtypeEquiv fun g =>
    ⟨fun h i j _ x y => by
      change Commute (g i ^ Multiplicative.toAdd x) (g j ^ Multiplicative.toAdd y)
      exact Commute.zpow_zpow (h i j) _ _,
    fun h i j => by
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · have := h hij (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
        change Commute (g i ^ (1 : ℤ)) (g j ^ (1 : ℤ)) at this
        rwa [zpow_one, zpow_one] at this⟩).trans
    MonoidHom.noncommPiCoprodEquiv

/-- **The number of the homomorphisms from the fundamental group of the torus `ℝᵈ / ℤᵈ`**, at
any base point, to a group `G` is the number of the families of `d` elements of `G` which
commute with each other. -/
theorem card_monoidHom_fundamentalGroup_eq_card_commutingFamily (G : Type*) [Group G]
    (x : FlatTorus d) :
    Nat.card (FundamentalGroup (FlatTorus d) x →* G) =
      Nat.card {g : Fin d → G // ∀ i j, g i * g j = g j * g i} := by
  have := pathConnectedSpace d
  rw [Nat.card_congr (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (X := FlatTorus d)
    x 0).monoidHomCongrLeftEquiv, Nat.card_congr (windingEquiv d).monoidHomCongrLeftEquiv,
    Nat.card_congr (commutingFamilyEquiv d G)]

/-- The symmetric group on three letters has forty-eight triples of elements which commute
with each other. -/
theorem card_commutingFamily_three_perm_three :
    Nat.card {g : Fin 3 → Equiv.Perm (Fin 3) // ∀ i j, g i * g j = g j * g i} = 48 := by
  rw [Nat.card_eq_fintype_card]
  decide

end FlatTorus

end Manifold
