import Canon.Lemmas.FurtherProofs.EmergentFermions.Bosonic.KillFermion

/-!
# The phases of a family without Majorana and fermion layers
-/

open StatementNotions StatementNotions.Supercocycle

namespace FurtherProofs.EmergentFermions.Family

variable {V : Type} (Φ : Family V)

/-- The Majorana and fermion layers of the family are trivial. -/
structure IsPhase : Prop extends IsNormal Φ where
  /-- The Majorana layer is trivial. -/
  majorana_zero (a : ZMod 2) (x y z : V) : Φ.majorana a x y z = 0
  /-- The fermion layer is trivial. -/
  fermion_zero (a b c : ZMod 2) (x y z u : V) : Φ.fermion a b c x y z u = 0

variable {Φ}

theorem IsStraight.isPhase_killFermion (h : Φ.IsStraight) : Φ.killFermion.IsPhase where
  toIsNormal := h.killFermion
  majorana_zero := h.majorana_zero
  fermion_zero := h.fermion_killFermion

namespace IsPhase

theorem isStraight (h : Φ.IsPhase) : Φ.IsStraight where
  toIsNormal := h.toIsNormal
  majorana_zero := h.majorana_zero
  fermion_zero a b c x y z u := by rw [h.fermion_zero, h.fermion_zero]

/-- The phases are a cocycle. -/
theorem deltaFour_phaseOver (h : Φ.IsPhase) {ι : Type} (γ : Pairing ι) (a b c d e g : ι × V) :
    deltaFour (Φ.phaseOver γ) a b c d e g = 0 := by
  rw [h.isStraight.deltaFour_phaseOver]
  simp only [h.fermion_zero, mul_zero, add_zero, map_zero]

theorem phase_const (h : Φ.IsPhase) (w : Fin 6 → ZMod 2) (x : V) : Φ.phase w x x x x x = 0 := by
  have h1 : ![x, x, x, x, x] = fun _ => x := by
    funext i
    fin_cases i <;> rfl
  rw [phase, h1, h.val_const]
  rfl

theorem slantThree_coboundary (h : Φ.IsPhase) (a b c d e f : ZMod 2) (x y : V) :
    Φ.slantThree (d + b + a) (e + c + a) (f + c + b) x y - Φ.slantThree d e f x y +
      Φ.slantThree b c f x y - Φ.slantThree a c e x y + Φ.slantThree a b d x y = 0 := by
  let γ := Pairing.pentachoron ![a, b, c, d, e, f]
  have h1 := shuffleFourOne_deltaFour (Φ.phaseOver γ) 0 1 2 3 4 x y
  have h2 (j k : Fin 5) : twist γ.val 0 j k = γ.val j k := by
    have h3 : ∀ i, γ.val 0 i = 0 := fun i => by fin_cases i <;> rfl
    rw [twist, h3, h3, add_zero, add_zero]
  simp only [h.deltaFour_phaseOver, shuffleThreeOne_over, phaseOver_eq, h.phase_const, h2, sub_self,
    add_zero] at h1
  exact h1.symm

/-- The slant products with tetrahedra are multiples of one of them. -/
theorem slantThree_eq (h : Φ.IsPhase) {χ : V → V → Additive ℂˣ}
    (hχ : ∀ x y, χ x y + χ x y = Φ.slantThree 0 1 0 x y) (a b c : ZMod 2) (x y : V) :
    Φ.slantThree a b c x y =
      (((a + b + c).val : ℤ) - c.val + b.val - a.val) • χ x y := by
  have h1 (a : ZMod 2) : Φ.slantThree 0 0 a x y = 0 ∧ Φ.slantThree 0 a a x y = 0 ∧
      Φ.slantThree a a 0 x y = 0 := by
    simp only [slantThree, shuffleThreeOne, phaseOver_eq, edges, Pairing.twist_self,
      Pairing.twist_tetrahedron, h.phase_self, sub_self, add_zero, and_self]
  let S (a b c : ZMod 2) := Φ.slantThree a b c x y
  have h2 : S 0 1 1 - S 1 1 0 + S 1 0 0 - S 0 0 1 + S 0 1 1 = 0 :=
    h.slantThree_coboundary 0 1 0 1 1 0 x y
  have h3 : S 1 1 1 - S 0 0 1 + S 0 0 1 - S 1 0 0 + S 1 0 0 = 0 :=
    h.slantThree_coboundary 1 0 0 0 0 1 x y
  have h4 : S 1 0 1 - S 1 1 0 + S 0 1 0 - S 0 1 1 + S 0 0 1 = 0 :=
    h.slantThree_coboundary 0 0 1 1 1 0 x y
  simp only [S, h1, sub_self, sub_zero, zero_add, add_zero, sub_add_cancel, ← hχ] at h2 h3 h4
  have h5 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h5 a with rfl | rfl <;> rcases h5 b with rfl | rfl <;> rcases h5 c with rfl | rfl
  · exact (h1 0).1.trans (zero_smul ℤ _).symm
  · exact (h1 1).1.trans (zero_smul ℤ _).symm
  · exact (hχ x y).symm.trans (two_zsmul _).symm
  · exact (h1 1).2.1.trans (zero_smul ℤ _).symm
  · exact h2.trans (zero_smul ℤ _).symm
  · refine (eq_neg_of_add_eq_zero_left h4).trans ?_
    exact (congrArg Neg.neg (two_zsmul _)).symm.trans (neg_zsmul _ 2).symm
  · exact (h1 1).2.2.trans (zero_smul ℤ _).symm
  · exact h3.trans (zero_smul ℤ _).symm

end IsPhase

end FurtherProofs.EmergentFermions.Family
