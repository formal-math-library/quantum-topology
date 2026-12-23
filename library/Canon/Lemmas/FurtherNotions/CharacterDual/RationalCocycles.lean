import Canon.Lemmas.FurtherNotions.CharacterDual.CochainSpectrum
import Canon.Lemmas.StableMappingClass.RationalLoop.CocycleEval
import Canon.Lemmas.StableMappingClass.RationalLoop.LineBound
import Canon.Lemmas.StableMappingClass.RationalLoop.ModelLinearPart

/-!
# Stable rational cohomology operations

The rational cohomology of an Eilenberg–MacLane space of the rational numbers is zero outside the
multiples of its degree. So there are no stable rational operations of degree two or more.

## Main results

* `FurtherNotions.CharacterDual.exists_coboundary_eq_cocycleSpace`: the vanishing of the cohomology.
* `FurtherNotions.CharacterDual.eq_zero_of_rational`: maps between spectra of rational cocycles.
-/

noncomputable section

open CategoryTheory MonoidalCategory Simplicial Opposite
open CobordismProgram CobordismProgram.coherentMapsSpace SSet StableMappingClass.RationalLoop

namespace FurtherNotions.CharacterDual

/-- A rational cocycle is a coboundary when the homology in its degree vanishes. -/
theorem exists_coboundary_eq_of_homol {X : SSet.{0}} {n : ℕ}
    (h : ∀ x : homol (freeS.obj X) (n + 1), x = 0) (c : X _⦋n + 1⦌ → ℚ) (hc : coboundary c = 0) :
    ∃ a, coboundary a = c :=
  exists_coboundary_eq c fun z => by
    obtain ⟨w, hw⟩ := (classOf_eq_zero_iff z).1 (h _)
    rw [← hw, ← cochainEval_coboundary, hc]
    exact LinearMap.congr_fun (cochainEval_ext (g := 0) fun x => cochainEval_simplexElt 0 x) w

/-- The rational cocycles of an Eilenberg–MacLane space of the rational numbers are coboundaries in
the degrees that its own degree does not divide. -/
theorem exists_coboundary_eq_cocycleSpace {n d : ℕ} (h : ¬ n + 1 ∣ d + 1)
    (c : (cocycleSpace ℚ (n + 1)) _⦋d + 1⦌ → ℚ) (hc : coboundary c = 0) :
    ∃ a, coboundary a = c := by
  have hr := rank_homol_le_of_linearPart (V := cocycleMod (n + 1)) (Nat.succ_pos n)
    (isConnected_cocycleMod n) (fun i => rankLE_linearPart_cocycleMod n i) (d + 1)
  rw [if_neg h, Nat.cast_zero, nonpos_iff_eq_zero, rank_zero_iff] at hr
  let e := modelIso (n + 1)
  obtain ⟨a, ha⟩ := exists_coboundary_eq_of_homol (fun x => Subsingleton.elim x 0)
    (pullCochain e.inv c) (by rw [coboundary_pullCochain, hc, pullCochain_zero])
  exact ⟨pullCochain e.hom a, by
    rw [coboundary_pullCochain, ha, ← pullCochain_comp, e.hom_inv_id, pullCochain_id]⟩

/-- **There are no stable rational operations of degree `j ≥ 2`.** -/
theorem eq_zero_of_rational {m j : ℕ} (hj : 2 ≤ j) (hm : j < m + 2)
    (u : realisationHo.obj (cocyclesFrom ℚ m) ⟶ realisationHo.obj (cocyclesFrom ℚ (m + j))) :
    u = 0 := by
  have key : ∀ {a b : ℕ}, a < b → b < a * 2 → ¬ a ∣ b := fun h h' =>
    Nat.not_dvd_of_lt_of_lt_mul_succ (k := 1) (by omega) h'
  exact eq_zero_of_exists_coboundary
    (fun n => exists_coboundary_eq_cocycleSpace (n := m + n + 1) (d := m + j + n)
      (key (by omega) (by omega)))
    (fun n => exists_coboundary_eq_cocycleSpace (n := m + n + 1) (d := m + j + n + 1)
      (key (by omega) (by omega))) u

end FurtherNotions.CharacterDual
