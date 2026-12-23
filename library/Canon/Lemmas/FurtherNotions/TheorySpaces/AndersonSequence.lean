import Canon.Lemmas.FurtherNotions.TheorySpaces.AndersonSpectrum
import Canon.Lemmas.StableHomotopy.AndersonSequence
import Canon.Lemmas.StableHomotopy.IntegerShift

/-!
# Maps into the suspensions of the Anderson dual of the sphere spectrum

Freed and Hopkins classify deformation classes of theories in dimension `n` by maps into the
suspension `Σ^{n+1} Iℤ(1)`. Its universal property is the exact sequence (5.17) between these maps
and the homotopy groups of their source in the degrees `n` and `n + 1`.

## Main results

* `FurtherNotions.TheorySpaces.isAndersonDual_iterate_suspension_andersonDual`
* `FurtherNotions.TheorySpaces.exists_shortExact_iterate_suspension_andersonDual`
-/

open CategoryTheory Abelian SequentialSpectrum FurtherNotions.CharacterDual

noncomputable section

namespace FurtherNotions.TheorySpaces

/-- The suspensions of `Iℤ(1)` have the property that describes them. -/
theorem isAndersonDual_iterate_suspension_andersonDual (m : ℕ) :
    (suspension^[m] andersonDual).IsAndersonDual m := by
  induction m with
  | zero => exact isExponentialFiber_andersonDual.isAndersonDual
  | succ m ih =>
    obtain ⟨H, I, θ, ε, f, hH, hR, hI, hf, ⟨i⟩⟩ := ih
    obtain ⟨j⟩ := nonempty_iso_suspension_shift (X := fiber f) m
    rw [Function.iterate_succ_apply', Nat.cast_succ]
    exact ⟨H, I, θ, ε, f, hH, hR, hI, hf, ⟨hoSuspension.mapIso i ≪≫ j⟩⟩

/-- **The universal property (5.17) of `Σ^{n+1} Iℤ(1)`**: its homotopy group in degree `n + 1` is
`ℤ(1)`, and for every spectrum `B` the homomorphisms that maps `B → Σ^{n+1} Iℤ(1)` induce there are
the last map of an exact sequence
`0 → Ext¹ (π_n B, ℤ(1)) → [B, Σ^{n+1} Iℤ(1)] → Hom (π_{n+1} B, ℤ(1)) → 0`, natural in `B`. -/
theorem exists_shortExact_iterate_suspension_andersonDual (n : ℕ) :
    ∃ (κ : (suspension^[n + 1] andersonDual).homotopyGroup (n + 1) ≃* Multiplicative Periods)
      (δ : ∀ B : SequentialSpectrum.{0}, Ext (ModuleCat.of ℤ (Additive (B.homotopyGroup n)))
        (ModuleCat.of ℤ Periods) 1 →+ HomotopyClasses B (suspension^[n + 1] andersonDual)),
      (∀ B, Function.Injective (δ B) ∧
        (∀ g, (∃ e, δ B e = g) ↔
          κ.toMonoidHom.comp ((hoHomotopyGroupCommGrp (n + 1)).map g).hom = 1) ∧
        Function.Surjective fun g : HomotopyClasses B (suspension^[n + 1] andersonDual) =>
          κ.toMonoidHom.comp ((hoHomotopyGroupCommGrp (n + 1)).map g).hom) ∧
      ∀ (B B' : SequentialSpectrum.{0}) (b : HomotopyClasses B' B) e,
        δ B' ((Ext.mk₀ (ModuleCat.ofHom (MonoidHom.toAdditive
          ((hoHomotopyGroupCommGrp n).map b).hom).toIntLinearMap)).comp e (zero_add 1)) =
            b ≫ δ B e := by
  have hK : (suspension^[n + 1] andersonDual).IsAndersonDual (n + 1) :=
    isAndersonDual_iterate_suspension_andersonDual (n + 1)
  generalize suspension^[n + 1] andersonDual = K at hK ⊢
  have h := hK.exists_shortExact
  rw [add_sub_cancel_right] at h
  exact h

end FurtherNotions.TheorySpaces
