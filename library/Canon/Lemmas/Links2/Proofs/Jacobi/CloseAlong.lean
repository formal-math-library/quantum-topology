/-
Closing up all the legs of a uni-trivalent graph along an involution, and the contraction of legs.
-/
import Canon.Lemmas.Jacobi.CloseLegs
import Canon.Lemmas.Jacobi.Triangle

/-!
# Closing up all the legs is a contraction

The contraction `Jacobi.Space.contract` glues the legs of uni-trivalent graphs along an involution,
leaves the fixed legs, and gives a scalar `δ` for every circle without vertices that arises. The map
`Jacobi.Space.closeAlong` glues all the legs in pairs along a permutation and drops the circles. It
is the contraction for `δ = 1` if the permutation is an involution without fixed points, and zero
otherwise. Together with the numbers of circles it gives the contractions for all `δ`.

## Main statements

* `Published2.Links.CloseAlong.closeAlong_eq_contract`, `contract_eq_closeAlong`
* `Published2.Links.CloseAlong.closeAlong_eq_zero`
* `Published2.Links.CloseAlong.contract_cls_eq_closeAlong`
-/

noncomputable section

open Jacobi

namespace Published2.Links.CloseAlong

variable (R : Type*) [CommRing R] {L : Type*} [Fintype L] [DecidableEq L] {m : Equiv.Perm L}

/-- Closing up all the legs along an involution without fixed points is the contraction along it,
every circle counting `1`; the set of the legs that remain is empty, and `e` says so. -/
theorem closeAlong_eq_contract (hm : ∀ l, m (m l) = l) (hne : ∀ l, m l ≠ l)
    (e : {l // m l = l} ≃ Empty) (x : Space R L) :
    Space.closeAlong R m x = Space.relabelLegs R e (Space.contract R 1 m hm x) := by
  have : IsEmpty {l // m l = l} := ⟨fun l => hne l.1 l.2⟩
  rw [Space.closeAlong, dif_pos ⟨hm, hne⟩]
  exact LinearMap.congr_fun (Space.relabelLegs_eq_of_isEmpty _ _) _

/-- The contraction along an involution without fixed points, every circle counting `1`, closes up
all the legs. -/
theorem contract_eq_closeAlong (hm : ∀ l, m (m l) = l) (hne : ∀ l, m l ≠ l)
    (e : Empty ≃ {l // m l = l}) (x : Space R L) :
    Space.contract R 1 m hm x = Space.relabelLegs R e (Space.closeAlong R m x) := by
  rw [closeAlong_eq_contract R hm hne e.symm, Space.relabelLegs_relabelLegs, Equiv.symm_trans_self,
    Space.relabelLegs_refl]

/-- Along any other permutation nothing is closed up. -/
theorem closeAlong_eq_zero (h : ¬((∀ l, m (m l) = l) ∧ ∀ l, m l ≠ l)) :
    Space.closeAlong R m = 0 := by
  rw [Space.closeAlong, dif_neg h]

/-- On the class of a graph the contraction for any `δ` is the closing up, multiplied by `δ` for
every circle without vertices that arises. -/
theorem contract_cls_eq_closeAlong (δ : R) (hm : ∀ l, m (m l) = l) (hne : ∀ l, m l ≠ l)
    (e : Empty ≃ {l // m l = l}) {V : Type*} [Fintype V] [DecidableEq V] (D : Diagram V L) :
    Space.contract R δ m hm (D.cls R) =
      δ ^ D.glueLoops m • Space.relabelLegs R e (Space.closeAlong R m (D.cls R)) := by
  rw [← contract_eq_closeAlong R hm hne, Space.contract_cls, Space.contract_cls, one_pow, one_smul]

end Published2.Links.CloseAlong
