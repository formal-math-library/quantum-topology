/-
The crossed box in the regime.
-/
import Canon.Lemmas.FloerLinks.Webster.BoxCrossingPair
import Canon.Lemmas.FloerLinks.Webster.Proofs.BoxRigid

/-!
# Crossing the ends of a box

In finite type, with `w` the longest element, the crossing of `μ` and `μ*` sends the box of
`(μ, μ*)` to a shift of the box of `(μ*, μ)` (Webster, Proposition 7.11).

## Main results

* `FloerLinks.Webster.exists_isCrossedBox`
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I}

/-- **Crossing the ends of a box gives a shift of the exchanged box.** -/
theorem exists_isCrossedBox (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (hequiv : HasCrossingEquivalences C k Q w D)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (μ : I → ℕ)
    (hkills : ∀ [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q
          ![μ, dualWeight C w μ] (content C w μ))
          (crossingBimodule C D Q ![μ, dualWeight C w μ] (0 : Fin (2 - 1)) (content C w μ)).carrier)]
        (L' : Mod C Q D (![μ, dualWeight C w μ] ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹)
          (content C w μ)),
      IsKilledBy (lastBlockIdems Q _ (content C w μ)) L' →
      KillsMaps (lastBlockIdems Q ![μ, dualWeight C w μ] (content C w μ))
        (tensorWith (crossingBimodule C D Q ![μ, dualWeight C w μ] (0 : Fin (2 - 1))
          (content C w μ))) L') :
    ∃ a t : ℤ, IsCrossedBox C Q D w μ a t :=
  have ⟨hkilled, hne, hend, hidem⟩ := boxModule_rigid hC hw (D := D) (Q := Q)
    (dualWeight C w μ) μ (dualWeight_involutive hw μ).symm
  exists_isCrossedBox_of_killsMaps hw hequiv hres μ
    (fun _ _ hM hN hM0 hN0 => exists_hom_of_isKilledBy hC hw hM hN hM0 hN0)
    (fun _ hM hM0 _ hM' => exists_iso_boxModule hC hw hM hM0 hM')
    ⟨hne, hend, hidem, hkilled⟩ hkills

end FloerLinks.Webster

end
