/-
The potential polynomial of a closed braid with two or more components.
-/
import Canon.Lemmas.Lescop.ClosureSums
import Canon.Lemmas.Lescop.PotentialTransport
import Canon.Lemmas.Lescop.SignSubstitution

/-!
# The potential polynomial of a closed braid

The sums at the arcs of a closed braid are proportional to `x - x⁻¹` for the variable `x` of the
arc, and with two components or more the common factor is a Laurent polynomial.

* `Lescop.exists_closurePotential`: the potential polynomial of a closed braid.
-/

namespace Lescop

open Braid Diagram LinkPoly

variable {n : ℕ}

/-- **The potential polynomial of a closed braid with two components or more.** -/
theorem exists_closurePotential (w : List (Fin (n + 1 - 1) × Bool))
    (h2 : 2 ≤ Fintype.card (closureDiagram w).Component) :
    ∃ (P : AddMonoidAlgebra ℤ ((closureDiagram w).Component → ℤ))
      (lab : Fin (n + 1) → (closureDiagram w).Component),
      IsPotentialPolynomial (closureDiagram w) (closureOrientation w) P ∧
        Function.Surjective lab ∧
        (∀ p q, lab p = lab q ↔ (strandPerm w).SameCycle p q) ∧
        P * ((componentVariable (closureDiagram w) (lab (Fin.last n)) :
              AddMonoidAlgebra ℤ ((closureDiagram w).Component → ℤ)) -
            ((componentVariable (closureDiagram w) (lab (Fin.last n)))⁻¹ :
              (AddMonoidAlgebra ℤ ((closureDiagram w).Component → ℤ))ˣ)) =
          topSum w (fun q => componentVariable (closureDiagram w) (lab q)) (Fin.last n) := by
  classical
  obtain ⟨lab, hsurj, hiff, hlab⟩ :=
    exists_componentLabel (R := AddMonoidAlgebra ℤ ((closureDiagram w).Component → ℤ)) w
  obtain ⟨hT, hx⟩ := hlab (componentVariable (closureDiagram w))
  set T : Fin (n + 1) → (AddMonoidAlgebra ℤ ((closureDiagram w).Component → ℤ))ˣ :=
    componentVariable (closureDiagram w) ∘ lab
  set Q := topSum w T (Fin.last n) with hQ
  change ∃ P lab', _ ∧ _
  have hn : 0 < n := by
    have := Fintype.card_le_of_surjective lab hsurj
    rw [Fintype.card_fin] at this
    omega
  by_cases hloops : (closureDiagram w).loops = 0
  swap
  · -- a position without crossings: everything vanishes
    refine ⟨0, lab, fun b => ?_, hsurj, hiff, ?_⟩
    · rw [zero_mul]
      exact potentialSum_eq_zero_of_loops h2 hloops _ b
    · rw [zero_mul]
      exact (topSum_eq_zero_of_loops hn hloops _ _).symm
  -- the sums at all arcs are proportional
  set a := lab (Fin.last n) with ha
  let D := closureDiagram w
  let d : D.Component → AddMonoidAlgebra ℤ (D.Component → ℤ) := fun c =>
    (componentVariable D c : AddMonoidAlgebra ℤ (D.Component → ℤ)) -
      ((componentVariable D c)⁻¹ : (AddMonoidAlgebra ℤ (D.Component → ℤ))ˣ)
  have key : ∀ b : Fin w.length × ZMod 4,
      potentialSum D (closureOrientation w)
          (fun e => componentVariable D (D.componentOf e)) (Sum.inl b) * d a =
        Q * d (D.componentOf b) :=
    potentialSum_mul_eq hT hx
  -- the common factor
  have hQdvd : d a ∣ Q := by
    refine sub_inv_dvd_of_signSubstitution (a := a) rfl fun c => ?_
    have : Nontrivial D.Component := Fintype.one_lt_card_iff_nontrivial.1 h2
    obtain ⟨a', ha'⟩ := exists_ne a
    obtain ⟨b, rfl⟩ | ⟨k, -⟩ := D.exists_eq_componentOf_or_loopComponent a'
    swap
    · exact (Fin.cast hloops k).elim0
    have h := congrArg (signSubstitution a c) (key b)
    rw [map_mul, map_mul, signSubstitution_sub_inv rfl, mul_zero] at h
    refine (mul_eq_zero.1 h.symm).resolve_right ?_
    have hfix : signSubstitution a c (d (D.componentOf b)) = d (D.componentOf b) := by
      change signSubstitution a c (AddMonoidAlgebra.single _ 1 - AddMonoidAlgebra.single _ 1) = _
      rw [map_sub, signSubstitution_single_of_eq_zero a c (by simp [ha'.symm]),
        signSubstitution_single_of_eq_zero a c (by simp [ha'.symm])]
      rfl
    rw [hfix]
    exact componentVariable_sub_inv_ne_zero D _
  obtain ⟨P, hP⟩ := hQdvd
  refine ⟨P, lab, fun b => ?_, hsurj, hiff, ?_⟩
  · rcases b with b | k
    · refine mul_right_cancel₀ (componentVariable_sub_inv_ne_zero D a) ?_
      refine (key b).trans ?_
      rw [hP]
      change d a * P * _ = P * d (D.componentOf b) * d a
      ring
    · exact (Fin.cast hloops k).elim0
  · exact (mul_comm _ _).trans hP.symm

end Lescop
