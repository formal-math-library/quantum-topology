/-
Crossed cups at the left end of a row, from their blocks.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.CrossedCupBlocks
import Canon.Lemmas.FloerLinks.Webster.Proofs.CrossedBox
import Canon.Lemmas.FloerLinks.Webster.Proofs.CrossingKillsMaps

/-!
# Crossing the ends of a cup at the left end of a row

In finite type, with `w` the longest element, crossing the ends of a box gives the exchanged box,
shifted. So crossed cups at the left end of a row are reversed cups, shifted, as soon as a box
that does so makes each block of a crossed cup do so.

## Main results

* `FloerLinks.Webster.exists_isCrossedBox_of_isLongestWord`: the shifts of the boxes exist.
* `FloerLinks.Webster.exists_hasOrientedReversedFirstCups`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR KLR.CupCap QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D : ℕ} [NeZero D]
  {w : List I}

/-- Crossing the two labels of a box keeps a black last strand: maps to a module killed by the
black last idempotents are killed. -/
theorem killsMaps_boxCrossing
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (μ : I → ℕ) [Module.Finite k (RestrictScalars k (TensorProductAlgebra Q
          ![μ, dualWeight C w μ] (content C w μ))
          (crossingBimodule C D Q ![μ, dualWeight C w μ] (0 : Fin (2 - 1)) (content C w μ)).carrier)]
    (L : Mod C Q D (![μ, dualWeight C w μ] ∘ ⇑(crossingPerm (0 : Fin (2 - 1)))⁻¹)
          (content C w μ))
    (hL : IsKilledBy (lastBlockIdems Q _ (content C w μ)) L) :
    KillsMaps (lastBlockIdems Q ![μ, dualWeight C w μ] (content C w μ))
        (tensorWith (crossingBimodule C D Q ![μ, dualWeight C w μ] (0 : Fin (2 - 1))
          (content C w μ))) L :=
  killsMaps_crossing (l := 1) ![μ, dualWeight C w μ] (0 : Fin (2 - 1)) (content C w μ)
    (hres _ _) L hL

/-- **Every box has a shift by which crossing its ends exchanges them.** -/
theorem exists_isCrossedBox_of_isLongestWord (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (hequiv : HasCrossingEquivalences C k Q w D)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν) :
    ∃ a t : (I → ℕ) → ℤ, ∀ μ, IsCrossedBox C Q D w μ (a μ) (t μ) := by
  have h : ∀ μ, ∃ a t : ℤ, IsCrossedBox C Q D w μ a t := fun μ =>
    exists_isCrossedBox hC hw hequiv hres μ fun {_} L hL => killsMaps_boxCrossing hres μ L hL
  exact ⟨fun μ => (h μ).choose, fun μ => (h μ).choose_spec.choose,
    fun μ => (h μ).choose_spec.choose_spec⟩

/-- **Crossed cups at the left end of a row are reversed cups, shifted**, if crossed boxes make
their blocks so. The shifts are those of the box of the label of the left end. -/
theorem exists_hasOrientedReversedFirstCups (hC : C.IsFiniteType) (hw : C.IsLongestWord w)
    (hequiv : HasCrossingEquivalences C k Q w D)
    (hres : ∀ {m : ℕ} (ls : Fin m → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
    (hblocks : ∀ a t : (I → ℕ) → ℤ, (∀ μ, IsCrossedBox C Q D w μ (a μ) (t μ)) →
      HasCrossedCupBlocks C k Q w D (fun x => a (labels C w (fun _ : Fin 1 => x) 0))
        fun x => t (labels C w (fun _ : Fin 1 => x) 0)) :
    ∃ A T : (I → ℕ) × Bool → ℤ, HasOrientedReversedFirstCups C k Q w D A T :=
  (exists_isCrossedBox_of_isLongestWord hC hw hequiv hres).elim fun a ⟨t, h⟩ =>
    ⟨fun x => a (labels C w (fun _ : Fin 1 => x) 0),
      fun x => t (labels C w (fun _ : Fin 1 => x) 0),
      hasOrientedReversedFirstCups_of_blocks hw hres
        (a := fun x => a (labels C w (fun _ : Fin 1 => x) 0))
        (t := fun x => t (labels C w (fun _ : Fin 1 => x) 0)) (hblocks a t h)⟩

end FloerLinks.Webster

end
