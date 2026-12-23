/-
The second Steenrod square in the proofs on the Khovanov spectrum.
-/
import Canon.Lemmas.AlgebraicTopology.CupI.Values
import Canon.Lemmas.SharedLemmasB.RelativeSingularCohomology
import Canon.Lemmas.Links2.Proofs.SingularCohomology.CupI
import Canon.Other.Proofs.LinkHomology.Spectrum.SteenrodSquare
import Canon.Topology.StableSteenrod

/-!
# The second Steenrod square

The proofs on the Khovanov spectrum have their own second Steenrod square, on the reduced cohomology
modulo two of a based space and of a formal desuspension.  It is the official Steenrod square of
degree two, relative to the base point, and that of the formal suspension.

## Main statements

* `Published2.Links.SteenrodSquare.cohomologyEquiv_steenrodSqTwoNat`: based spaces.
* `Published2.Links.SteenrodSquare.stableEquiv_steenrodSqTwo`: formal desuspensions.
-/

open AlgebraicTopology Canon.LinkHomology

noncomputable section

namespace Published2.Links.SteenrodSquare

section Space

variable (X : Type) [TopologicalSpace X] (x₀ : X)

/-- The reduced cohomology modulo two in the proofs is the official cohomology relative to the base
point. -/
def cohomologyEquiv (m : ℕ) :
    (modTwoCocycles X x₀ m ⧸ (modTwoCoboundaries X x₀ m).comap (modTwoCocycles X x₀ m).subtype)
      ≃ₗ[ZMod 2] relativeCohomology (ZMod 2) X (ZMod 2) {x₀} m :=
  SingularCohomology.reducedCohomologyEquiv X x₀ m ≪≫ₗ
    (SharedLemmasB.relativeCohomologyEquiv (ZMod 2) (ZMod 2) X {x₀} m).symm

/-- **The second squares agree**: the second Steenrod square of the proofs is the official one, for
every based space and every degree. -/
theorem cohomologyEquiv_steenrodSqTwoNat (m : ℕ) (c) :
    cohomologyEquiv X x₀ (m + 2) (steenrodSqTwoNat X x₀ m c) =
      steenrodSq 2 {x₀} rfl (cohomologyEquiv X x₀ m c) := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
  change SingularCohomology.cochainEquiv X (m + 2)
      (cupProductModTwo ((m : ℤ) - 2) u.1 u.1 (m + 2)) =
    cochainCupI (m - 2) m m (m + 2) (SingularCohomology.cochainEquiv X m u.1)
      (SingularCohomology.cochainEquiv X m u.1)
  obtain hm | hm := lt_or_ge m 2
  · rw [SingularCohomology.cupProductModTwo_of_neg (by omega), cochainCupI_eq_zero_of_ne (by omega),
      map_zero]
  · rw [← SingularCohomology.cochainEquiv_cupProductModTwo, Nat.cast_sub hm]
    rfl

end Space

/-- The official formal suspension of a formal desuspension of the proofs: the same based space, and
the number of suspensions is that of desuspensions with the opposite sign. -/
def toFormalSuspension (P : DesuspendedSpace) : Topology.FormalSuspension.{0} :=
  ⟨PointedTopCat.of P.space P.base, -P.shift⟩

variable (P : DesuspendedSpace)

/-- The reduced cohomology of a formal desuspension in degree `i` is that of the space in the degree
`a = i + d`. -/
def degreeEquiv (i : ℤ) : (a : ℤ) → a = i + P.shift → reducedCohomologyModTwo P.space P.base a
    ≃ₗ[ZMod 2] (toFormalSuspension P).reducedCohomology (ZMod 2) (ZMod 2) i
  | .ofNat m, h => cohomologyEquiv P.space P.base m ≪≫ₗ
      (Topology.FormalSuspension.reducedCohomologyEquiv (ZMod 2) (ZMod 2) (toFormalSuspension P)
        (k := m) (by
          change (m : ℤ) = _ at h
          change (m : ℤ) + -P.shift = i
          omega)).symm
  | .negSucc m, h =>
    have : Subsingleton (reducedCohomologyModTwo P.space P.base (.negSucc m)) :=
      inferInstanceAs (Subsingleton PUnit)
    have := Topology.FormalSuspension.subsingleton_reducedCohomology (ZMod 2) (ZMod 2)
      (toFormalSuspension P) (i := i) (by change i < -P.shift; omega)
    0

/-- The reduced cohomology modulo two of a formal desuspension in the proofs is the official one. -/
def stableEquiv (i : ℤ) : P.cohomologyModTwo i ≃ₗ[ZMod 2]
    (toFormalSuspension P).reducedCohomology (ZMod 2) (ZMod 2) i :=
  degreeEquiv P i _ rfl

/-- The squares in the degrees of the space. -/
theorem degreeEquiv_steenrodSqTwo {i a b : ℤ} (h : b = a + 2) (ha : a = i + P.shift)
    (hb : b = i + 2 + P.shift) (c : reducedCohomologyModTwo P.space P.base a) :
    degreeEquiv P (i + 2) b hb (steenrodSqTwo P.space P.base h c) =
      (toFormalSuspension P).sq 2 i (degreeEquiv P i a ha c) := by
  subst h
  cases a with
  | ofNat m =>
    funext ⟨k, hk⟩
    obtain rfl : k = m + 2 := by
      change (k : ℤ) + -P.shift = i + 2 at hk
      change (m : ℤ) = _ at ha
      omega
    exact cohomologyEquiv_steenrodSqTwoNat P.space P.base m c
  | negSucc m =>
    obtain rfl : c = 0 := Subsingleton.elim (α := PUnit) _ _
    simp only [map_zero]

/-- **The second squares agree** for every formal desuspension and every degree. -/
theorem stableEquiv_steenrodSqTwo (i : ℤ) (c : P.cohomologyModTwo i) :
    stableEquiv P (i + 2) (P.steenrodSqTwo i c) =
      (toFormalSuspension P).sq 2 i (stableEquiv P i c) :=
  degreeEquiv_steenrodSqTwo P _ rfl rfl c

end Published2.Links.SteenrodSquare
