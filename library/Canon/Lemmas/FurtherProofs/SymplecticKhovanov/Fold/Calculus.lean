import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.SignedFloer
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Linked
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.Spheres

/-!
# Braids and small arcs

Graded exact Lagrangian submanifolds of the fibres over the symmetric points are moved by braids,
and a small arc between two neighbouring points gives one over two more points.

## Main definitions

* `SeidelSmith.GradedSubmanifold n`: the submanifolds.
* `SeidelSmith.Carries β A B`: the braid `β` carries `A` to `B`.
* `SeidelSmith.IsArc i A L`: `L` is `A` with a small arc after the first `i` points.
* `SeidelSmith.SameFloer R A B A' B' s`: two pairs have the same cohomology.
-/

open Set Function EmbeddedKahler SymplecticKhovanov Braid Filter Topology
open FurtherTheory.SymplecticKhovanov FurtherProofs.SeidelSmith
open scoped ContDiff
open HeegaardFloer (CoherentOrientation)

noncomputable section

namespace SeidelSmith

/-- A graded exact Lagrangian submanifold of the fibre over the symmetric points that is a product
of spheres. -/
structure GradedSubmanifold (n : ℕ) where
  carrier : Set (Slice n)
  grading : Slice n → ℝ
  isExactPath : IsExactPath (2 * n) (fun _ => fibre n fun k => (symmetricPoints n k : ℂ)) carrier
    fun _ => id
  isGrading : IsGrading (fibreVolume n) carrier grading
  isSpherePower : SymplecticKhovanov.IsSpherePower n carrier

variable {n : ℕ}

/-- The braid `β` carries `A` to `B`. -/
def Carries (β : BraidGroup (2 * n)) (A B : GradedSubmanifold n) : Prop :=
  ∃ (γ : ℝ → Fin (2 * n) → ℂ) (x : UnorderedConfigurationSpace (Fin (2 * n)) ℂ) (p : Path x x),
    IsBraidLoop (symmetricPoints n) β γ ∧ HasTrace γ p ∧
      JoinedAlong p A.carrier A.grading B.carrier B.grading

/-- A point of the line after the first `i` symmetric points. -/
def gap (n i : ℕ) : ℝ :=
  if i < n then i - n - 1 / 2 else if i = n then 0 else i - n + 1 / 2

/-- The symmetric points and two more points, at distance `η` from the gap after the first `i`, as
seen from this gap. -/
def arcPoints (n i : ℕ) (η : ℝ) (k : Fin (2 * (n + 1))) : ℝ :=
  let p : ℕ → ℝ := fun j => if j < n then j - n - gap n i else j - n + 1 - gap n i
  if k.val < i then p k else if k.val = i then -η else if k.val = i + 1 then η else p (k.val - 2)

/-- `L` is `A` with a small arc in the gap after the first `i` points: a bundle of small spheres
over `A`, linked to `L` along increasing points.  The constant `α` between the gradings is the one
in the unit interval. -/
def IsArc (i : ℕ) (A : GradedSubmanifold n) (L : GradedSubmanifold (n + 1)) : Prop :=
  ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {x y : UnorderedConfigurationSpace (Fin (2 * (n + 1))) ℂ} {p : Path x y},
    HasTrace (fun s k => ((1 - s) * arcPoints n i η k + s * symmetricPoints (n + 1) k : ℝ)) p →
      ∃ α ∈ Ico (0 : ℝ) 1, ∃ b,
        IsSumGrading (fun k => (symmetricPoints n k - gap n i : ℝ)) η A.carrier A.grading α b ∧
        LinkedAlong p (productSphere (fun k => (symmetricPoints n k - gap n i : ℝ)) η A.carrier) b
          L.carrier L.grading

/-- The grading moved by an integer. -/
def GradedSubmanifold.shift (A : GradedSubmanifold n) (m : ℤ) : GradedSubmanifold n where
  carrier := A.carrier
  grading y := A.grading y + m
  isExactPath := A.isExactPath
  isGrading := ⟨A.isGrading.1.add continuousOn_const, fun y hy => by
    have h : Circle.exp (2 * Real.pi * (A.grading y + m)) =
        Circle.exp (2 * Real.pi * A.grading y) := Circle.exp_eq_exp.2 ⟨m, by ring⟩
    rw [h]
    exact A.isGrading.2 y hy⟩
  isSpherePower := A.isSpherePower

/-- All data for the pair `A`, `B` and all data for the pair `A'`, `B'` have the same cohomology
over `R`, the degrees moved by `s`. -/
def SameFloer (R : Type) [CommRing R] {n n' : ℕ} (A B : GradedSubmanifold n)
    (A' B' : GradedSubmanifold n') (s : ℤ) : Prop :=
  ∀ (D : FloerData (fibre n fun k => (symmetricPoints n k : ℂ)) (fibreVolume n) A.carrier A.grading
      B.carrier B.grading)
    (D' : FloerData (fibre n' fun k => (symmetricPoints n' k : ℂ)) (fibreVolume n') A'.carrier
      A'.grading B'.carrier B'.grading) (o : CoherentOrientation {D.J} D.firstSet D.secondSet) (o' :
        CoherentOrientation {D'.J} D'.firstSet D'.secondSet) (k : ℤ),
    Nonempty (D.cohomologyOver R o k ≃ₗ[R] D'.cohomologyOver R o' (k + s))

end SeidelSmith
