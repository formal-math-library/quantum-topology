/-
Maps of the coefficients of knot contact homology, and the unit of the loop along a thin knot.
-/
import Canon.Lemmas.KnotContact.SliceGauge
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.Family
import Canon.Lemmas.FurtherProofs.KnotContact.Top.Conormal

/-!
# Units of the coefficients

The coefficients are the universal commutative ring with three units.  The loop along a thin knot
has the unit that the framing of its braid word prescribes.

## Main results

* `KnotContact.exists_ringHom_coefficientUnit`: maps to other rings with three units.
* `KnotContact.Thin.Blocks.IsClosed.prod_coefficientUnit`: the unit of the loop along the knot.
-/

noncomputable section

namespace KnotContact

/-- Any three units of a commutative ring are the values of a map of the coefficients. -/
theorem exists_ringHom_coefficientUnit {S : Type*} [CommRing S] (u : Fin 3 → Sˣ) :
    ∃ f : Coefficient →+* S, ∀ i, f (coefficientUnit i) = u i := by
  let g : (Fin 3 →₀ ℤ) →+ Additive Sˣ :=
    Finsupp.liftAddHom fun i => zmultiplesHom (Additive Sˣ) (Additive.ofMul (u i))
  let h : Multiplicative (Fin 3 →₀ ℤ) →* S :=
    (Units.coeHom S).comp (AddMonoidHom.toMultiplicativeLeft g)
  refine ⟨(AddMonoidAlgebra.lift ℤ S (Fin 3 →₀ ℤ) h).toRingHom, fun i => ?_⟩
  simp [coefficientUnit, h, g]

/-- The unit of the loop along a thin knot is that of the framing of its word. -/
theorem Thin.Blocks.IsClosed.prod_coefficientUnit {n M : ℕ} {β : Thin.Blocks n} (h : β.IsClosed M)
    (hn : 0 < n) : ∏ i, coefficientUnit i ^ β.loopClass i =
      longitudeUnit (coefficientUnit 0) (coefficientUnit 1) (coefficientUnit 2) 1 n
        (Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
          (Braid.BraidGroup.mk n (FreeGroup.mk β.reduceOption)))) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hn
  have h1 := even_exponentSum_sub (Braid.BraidGroup.mk (m + 1) (FreeGroup.mk β.reduceOption))
    fun i j => by
      have := h.sameCycle i j
      rwa [Thin.Blocks.slot, List.take_of_length_le h.length_eq.le,
        Braid.strandPerm_eq_toPerm_inv, Equiv.Perm.sameCycle_inv] at this
  have h2 : ∀ e : ℤ, Even (e - (m + 1 : ℕ) + 1) →
      ((m + 1 : ℕ) - e - 1) / 2 = -((e - (m + 1 : ℕ) + 1) / 2) := fun e he => by
    obtain ⟨a, ha⟩ := he
    omega
  rw [Fin.prod_univ_three, longitudeUnit, inv_one, mul_one, ← h2 _ h1]
  simp only [Thin.Blocks.loopClass, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zpow_one]

end KnotContact
