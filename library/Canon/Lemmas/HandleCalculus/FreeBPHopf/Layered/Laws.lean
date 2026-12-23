/-
The identities of the chord operations of a BP Hopf algebra.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.DoublingLaws
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.JoinExchange
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.JoinLaws
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.JoinTurn
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.NeutralLaws
import Canon.Lemmas.HandleCalculus.FreeBPHopf.Layered.OfBP
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.PairLaws

/-!
# The chord operations of a BP Hopf algebra satisfy the identities of layered states

* `HandleCalculus.FreeBP.RibbonData.opsLaws`: the identities behind the laws of layered states.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.ActionAlgebra
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.FreeBP.RibbonData

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C} [HopfObj X]
  (K : RibbonData X)

/-- The chord operations of a BP Hopf algebra satisfy the identities behind the laws of layered
states. -/
theorem opsLaws : OpsLaws K.opsData where
  merge_flip_left := K.merge_flip_left
  merge_flip_right := K.merge_flip_right
  merge_assoc_right_left := K.merge_assoc_right_left
  merge_assoc_left_right := K.merge_assoc_left_right
  merge_assoc_left := K.merge_assoc_left
  merge_assoc_right := K.merge_assoc_right
  merge_close_same := K.merge_close_same
  merge_close_turn := K.merge_close_turn
  slide_right_over := K.slide_right_over
  slide_right_under := K.slide_right_under
  slide_left_over := K.slide_left_over
  slide_left_under := K.slide_left_under
  unit_merge := K.unit_merge
  merge_unit := K.merge_unit
  kink := K.kink
  integral_close := K.integral_close
  integral_absorb := K.integral_absorb
  integral_turn := K.integral_turn
  unit_comul := one_comul_braidingInv
  comul_assoc := comul_braidingInv_assoc
  comul_twist {p q} h := by
    show (Δ[X] ≫ (β_ X X).inv) ≫ K.exch (p, q + 2) (p + 1, q + 1) = Δ[X] ≫ (β_ X X).inv
    rw [K.exch_of_lt (by simp), prefixAct_both (by simp; omega) (by simp)]
    exact K.comul_braidingInv_twist
  comul_merge_left _ := K.comul_mergeMap_left _ _
  comul_merge_right := K.comul_mergeMap_right
  comul_close := comul_braidingInv_lam K.toIntegrals
  comul_counit_left := comul_braidingInv_counit_left
  comul_counit_right := comul_braidingInv_counit_right
  unit_counit := BimonObj.one_counit X
  merge_comul hab _ hb h := K.mergeMap_comul hab hb h
  merge_counit _ _ _ _ := K.mergeMap_counit _ _ _

end HandleCalculus.FreeBP.RibbonData
