import Canon.Lemmas.Jacobi.Cabling.Relations
import Canon.Lemmas.Jacobi.Cabling.STU
import Canon.Lemmas.Jacobi.Cabling.LapCount
import Canon.Lemmas.Jacobi.Wheeling.LegGrading
import Canon.Jacobi.SymmetrizationAt
import Canon.Jacobi.TangleLift

/-!
# The cabling operation on the space of diagrams on the circle

The operation `ψ^(n)` of Bar-Natan, Le and Thurston on the space of Jacobi diagrams on the circle:
the pull-back along the connected `n`-fold cover of the circle. It sends a diagram to the sum of
its cables over all lifts of its legs to the `n` sheets. On the image of the symmetrization map
it multiplies a diagram with `m` legs by `n ^ m` (their Lemma 3.7).
-/

noncomputable section

namespace Jacobi

open TangleSpace TangleDiagram

/-- The cabling operation `ψ^(n)` on the space of Jacobi diagrams on the circle: the linear map
that sends the class of a diagram to the sum, over all lifts of its legs to the `n` sheets of the
connected `n`-fold cover of the circle, of the classes of its cables. -/
def cabling (k : Type*) [CommRing k] (n : ℕ) : ClosedSpace k →ₗ[k] ClosedSpace k :=
  TangleSpace.lift
    (fun D => ∑ f : D.L → Fin n, of k (fun _ : Unit => SiteKind.circle) (D.cable f))
    (cableSum_iso k n) (cableSum_swapSlots k n) (cableSum_ihx k n)
    (fun D _ l₁ l₂ p q hpq _ hl => cableSum_stu k n D l₁ l₂ p q hpq hl)
    (fun _ _ _ hs _ => nomatch hs)

/-- The cabling operation on the class of a diagram: the sum of the classes of its cables. -/
theorem cabling_of (k : Type*) [CommRing k] (n : ℕ) (D : TangleDiagram Unit) :
    cabling k n (of k _ D) =
      ∑ f : D.L → Fin n, of k (fun _ : Unit => SiteKind.circle) (D.cable f) :=
  lift_of _ _ _ _ _ _ D

/-- Lemma 3.7 of Bar-Natan, Le and Thurston on a diagram: the cabling operation multiplies the
symmetrization of an open diagram with `m` legs by `n ^ m`. -/
theorem cabling_symmetrizationAt_of (k : Type*) [Field k] [CharZero k] (n : ℕ)
    (D : TangleDiagram Unit) :
    cabling k n
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (of k _ D)) =
      (n : k) ^ D.numLegs () •
        symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
          (of k _ D) := by
  have hχ : symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
      (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) (of k _ D) =
      ((D.numLegs ()).factorial : k)⁻¹ • ((D.legs ()).permutations.map fun l =>
        of k (fun _ : Unit => SiteKind.circle) (D.setLegs () l)).sum :=
    lift_of _ _ _ _ _ _ D
  rw [hχ, map_smul, map_list_sum, List.map_map, smul_comm]
  congr 1
  rw [← sum_permutations_cableSum k n D]
  refine congrArg List.sum (List.map_congr_left fun l _ => ?_)
  exact cabling_of k n (D.setLegs () l)

/-- Lemma 3.7 of Bar-Natan, Le and Thurston: the cabling operation after the symmetrization map
is the symmetrization map after the operator that multiplies a diagram with `m` legs by
`n ^ m`. -/
theorem cabling_symmetrizationAt (k : Type*) [Field k] [CharZero k] (n : ℕ) (b : OpenSpace k) :
    cabling k n
        (symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
          (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht) b) =
      symmetrizationAt k () (fun _ => SiteKind.asterisk) (fun _ => SiteKind.circle)
        (Or.inr ⟨Or.inl rfl, rfl⟩) (fun t ht => absurd (Subsingleton.elim t ()) ht)
        (legScale k (fun _ : Unit => SiteKind.asterisk) () rfl (n : k) b) := by
  induction b using TangleSpace.induction_on with
  | h0 => rw [map_zero, map_zero, map_zero, map_zero]
  | hof D => rw [legScale_of, map_smul, cabling_symmetrizationAt_of]
  | hadd x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | hsmul r x hx => rw [map_smul, map_smul, map_smul, map_smul, hx]

end Jacobi
