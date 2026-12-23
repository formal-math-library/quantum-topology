/-
The cones of opposite slopes when only the hook of zero is not a line.
-/
import Canon.Lemmas.KnotFloer.HatCone.ConeDegrees
import Canon.Lemmas.KnotFloer.HatCone.HatRank
import Canon.Lemmas.KnotFloer.HatCone.ZeroLabel
import Canon.Lemmas.KnotFloer.PlusCone.SurgeryEuler

/-!
# The graded argument for knots of genus one

For opposite slopes with corresponding classes the towers start as those of the unknot, so an
isomorphism of classes shifts degrees by one less than twice the label of its negative class.  The
killed degrees of a class are, apart from one, the degrees of the kernel of `v̂₀`, the same for
both signs when zero is a label.  A shift by minus one cannot keep such a finite non-empty set.
This is Wang's theorem with the surgery formula as the hypothesis.

## Main results

* `KnotFloer.HatCone.false_of_opposite_equiv`
-/

noncomputable section

open Finsupp HeegaardFloer Module

namespace KnotFloer.HatCone

open SurgeryFormula PlusCone

variable {G : Type*} {C : KnotComplex G}

/-- **The genus one comparison.**  Let the Euler characteristic have value one at one, first and
second moment zero, let every hook but that of zero have the homology of a point, and let that of
zero have more.  Then the classes of `P / q` and `-P / q` do not correspond. -/
theorem false_of_opposite_equiv (hcol : HasSphereColumn C) (hC : HasFlipEquivalence C)
    (h0e : eulerMoment C 0 = 1) (h1e : eulerMoment C 1 = 0) (h2e : eulerMoment C 2 = 0)
    (hline : ∀ t : ℤ, t ≠ 0 → finrank (ZMod 2) (hatSpace C t) = 1)
    (hbig : 1 < finrank (ZMod 2) (hatSpace C 0)) {P q : ℕ} (hP : 1 ≤ P) (hq : 1 ≤ q)
    (π : Fin P ≃ Fin P)
    (hequiv : ∀ i : Fin P, HasRelativelyGradedEquiv (R := ZMod 2)
      (coneHomologyDegree C hC (fun n => ((i : ℤ) + P * n) / q) 1)
      (coneHomologyDegree C hC (fun n => ((π i : ℤ) + -(P : ℤ) * n) / q) 1)) : False := by
  obtain ⟨hV, hbot⟩ :=
    vee_eq_zero_and_bottom_eq_of_equiv hC hcol h0e h1e h2e hP hq hq π hequiv
  have h0 := vHat_zero_eq_hHat_zero hcol hC (p := -(P : ℤ)) (by omega) (by omega) hbot.1
  have hv := vHat_eq_zero_iff hcol hC hV h0
  have hh := hHat_eq_zero_iff hcol hC hV h0
  have hbottom := isLeast_bottoms_of_equiv hC hcol h0e h1e h2e hP hq hq π hequiv
  -- the shift of each isomorphism
  have hshift : ∀ i, ∃ c, c = 2 * ((π i : ℤ) / q) - 1 ∧ ∀ x,
      x + c ∈ killedDegrees
          (coneHomologyDegree C hC (fun n => ((π i : ℤ) + -(P : ℤ) * n) / q) 1) ↔
        x ∈ killedDegrees (coneHomologyDegree C hC (fun n => ((i : ℤ) + P * n) / q) 1) := by
    intro i
    obtain ⟨φ, c, hφ⟩ := hequiv i
    refine ⟨c, ?_, mem_killedDegrees_of_equiv φ hφ⟩
    have h1 := (hbottom (π i)).2
    have h2 := (hbottom i).1
    have hle := h1.2 ((mem_towerDegrees_of_equiv φ hφ 0).1 h2.1)
    have hge := h2.2 ((mem_towerDegrees_of_equiv φ hφ (2 * ((π i : ℤ) / q) - 1 - c)).2
      (by rw [sub_add_cancel]; exact h1.1))
    omega
  -- the killed degrees of the two signs
  have hplus : ∀ (i : Fin P) x,
      x ∈ killedDegrees (coneHomologyDegree C hC (fun n => ((i : ℤ) + P * n) / q) 1) →
      x = 0 ∨ x ∈ zeroDegrees hcol := fun i x hx =>
    (killedDegrees_increasing hcol hv hh h0 hline (label_neg_iff hq i)
      (fun a b hab => Int.ediv_le_ediv (by omega)
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left hab (Int.natCast_nonneg _)))) hx).imp_right
      And.left
  have hminus : ∀ (j : Fin P) x,
      x ∈ killedDegrees (coneHomologyDegree C hC (fun n => ((j : ℤ) + -(P : ℤ) * n) / q) 1) →
      x = 2 * ((j : ℤ) / q) - 1 ∨ (x ∈ zeroDegrees hcol ∧ (j : ℤ) / q = 0) := fun j x hx => by
    have hneg : ∀ n, ((j : ℤ) + -(P : ℤ) * n) / q < 0 ↔ 1 ≤ n := fun n => by
      rw [neg_mul_comm, label_neg_iff hq j]
      omega
    have h := killedDegrees_decreasing hcol hv hh h0 hline hneg
      (fun a b hab => Int.ediv_le_ediv (by omega) (add_le_add le_rfl
        (mul_le_mul_of_nonpos_left hab (neg_nonpos.2 (Int.natCast_nonneg _))))) hx
    have hsucc := coneShift_succ (s := fun n => ((j : ℤ) + -(P : ℤ) * n) / q) (n := 0)
    simp only [mul_zero, add_zero, zero_add] at h hsucc
    rw [hsucc] at h
    simpa [coneShift] using h
  obtain ⟨m, hm⟩ : ∃ m, IsLeast (zeroDegrees hcol) m :=
    ⟨_, Int.csInf_mem (nonempty_zeroDegrees hcol hbig) (finite_zeroDegrees hcol).bddBelow,
      fun k hk => csInf_le (finite_zeroDegrees hcol).bddBelow hk⟩
  obtain ⟨M, hM⟩ : ∃ M, IsGreatest (zeroDegrees hcol) M :=
    ⟨_, Int.csSup_mem (nonempty_zeroDegrees hcol hbig) (finite_zeroDegrees hcol).bddAbove,
      fun k hk => le_csSup (finite_zeroDegrees hcol).bddAbove hk⟩
  -- the least such degree is zero
  let i₀ : Fin P := ⟨0, hP⟩
  have hm0 : m = 0 := by
    obtain ⟨c, hc, hS⟩ := hshift i₀
    have hmem : m ∈ killedDegrees
        (coneHomologyDegree C hC (fun n => ((i₀ : ℤ) + P * n) / q) 1) :=
      mem_killedDegrees_of_zeroDegrees hcol h0 (by simp [i₀]) hm.1
    rcases hminus _ _ ((hS m).2 hmem) with h | ⟨h, hj⟩
    · omega
    · have := hm.2 h
      omega
  -- the greatest is minus one
  obtain ⟨c, hc, hS⟩ := hshift (π.symm i₀)
  rw [π.apply_symm_apply] at hc hS
  have hmem : M ∈ killedDegrees
      (coneHomologyDegree C hC (fun n => ((i₀ : ℤ) + -(P : ℤ) * n) / q) 1) :=
    mem_killedDegrees_of_zeroDegrees hcol h0 (by simp [i₀]) hM.1
  have hc' : c = -1 := by simpa [i₀] using hc
  have hmM := hm.2 hM.1
  rcases hplus _ (M + 1) ((hS (M + 1)).1 (by rwa [hc', add_neg_cancel_right])) with h | h
  · omega
  · have := hM.2 h
    omega

end KnotFloer.HatCone

end
