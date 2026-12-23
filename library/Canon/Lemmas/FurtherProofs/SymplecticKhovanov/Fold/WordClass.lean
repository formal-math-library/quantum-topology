/-
The classes of graded submanifolds that words make.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.JoinedImage
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Plaits

/-!
# Braid words and classes of graded submanifolds

The class of a submanifold that a word of small arcs and half twists makes is that of the calculus
of plaits.  Data of symplectic Khovanov cohomology of a braid word are data of the nested matching
and of the submanifold that the half twists of the word make from it.

## Main results

* `SeidelSmith.IsMade.steps_eq`, `SeidelSmith.Carries.twists_eq`: the classes.
* `SeidelSmith.exists_carries_of_data`: the submanifolds of data.
-/

open Braid EmbeddedKahler FurtherTheory.SymplecticKhovanov SymplecticKhovanov Set
open HeegaardFloer (CoherentOrientation)

noncomputable section

namespace SeidelSmith

variable {n m : ℕ} {A B : GradedSubmanifold n} {L : GradedSubmanifold m}

/-- The class of a submanifold made by a word. -/
theorem IsMade.steps_eq (F : Type) [Field F] {u : List (ℕ ⊕ ℕ × Bool)} (hn : 1 ≤ n)
    (hA : IsPlait (A.toClass hn)) (h : IsMade A u L) :
    (plaitCalculus F).steps u ⟨A.toClass hn, hA⟩ =
      ⟨L.toClass (hn.trans h.le), h.isPlait hn hA⟩ := by
  induction h with
  | nil => rfl
  | arc hi h h' ih =>
    refine (congrArg ((plaitCalculus F).step (.inl _)) ih).trans (Subtype.ext ?_)
    exact cupClass_toClass (hn.trans h.le) hi h'
  | twist h h' ih =>
    refine (congrArg ((plaitCalculus F).step (.inr _)) ih).trans (Subtype.ext ?_)
    exact twistClass_toClass (hn.trans h.le) h'

/-- The half twists of the first points. -/
theorem addTrivialStrands_mk_singleton (i : Fin (n - 1)) (b : Bool) :
    addTrivialStrands n (BraidGroup.mk n (FreeGroup.mk [(i, b)])) = halfTwist n i b := by
  have h : addTrivialStrands n (BraidGroup.mk n (FreeGroup.mk [(i, true)])) = halfTwist n i true :=
    (BraidGroup.lift_σ _ _ _ i).trans (halfTwist_of_lt (by omega)).symm
  cases b
  · have h2 : FreeGroup.mk [(i, false)] = (FreeGroup.mk [(i, true)])⁻¹ := rfl
    rw [h2, map_inv, map_inv, h, ← halfTwist_not, Bool.not_true]
  · exact h

/-- A braid word carries a class to the one that its half twists make. -/
theorem Carries.twists_eq (F : Type) [Field F] (hn : 1 ≤ n) (hA : IsPlait (A.toClass hn))
    {w : List (Fin (n - 1) × Bool)}
    (h : Carries (addTrivialStrands n (BraidGroup.mk n (FreeGroup.mk w))) A B) :
    ((plaitCalculus F).twists w ⟨A.toClass hn, hA⟩).1 = B.toClass hn := by
  induction w generalizing B with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (n - 1) × Bool)) = 1 := rfl
    rw [h1, map_one, map_one] at h
    exact (toClass_eq_iff hn).2 h
  | cons x w ih =>
    obtain ⟨i, b⟩ := x
    have h1 : FreeGroup.mk ((i, b) :: w) = FreeGroup.mk [(i, b)] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    obtain ⟨C, hC⟩ := exists_carries hn (addTrivialStrands n (BraidGroup.mk n (FreeGroup.mk w))) A
    rw [h1, map_mul, map_mul, addTrivialStrands_mk_singleton] at h
    have h3 := hC.inv.mul h
    rw [mul_inv_cancel_right] at h3
    exact (congrArg (twistClass i b) (ih hC)).trans (twistClass_toClass hn h3)

/-- **Data of symplectic Khovanov cohomology** over the symmetric points are data of the nested
matching and the submanifold to which the braid carries it. -/
theorem exists_carries_of_data (hn : 1 ≤ n) {β : BraidGroup n} (D : InvariantData n β)
    (hD : D.points = symmetricPoints n) : ∃ A B : GradedSubmanifold n,
      IsNestedMatchingLagrangian n (symmetricPoints n) A.carrier ∧
      Carries (addTrivialStrands n β) A B ∧
      ∀ (F : Type) [Field F]
        (o : CoherentOrientation {D.floer.J} D.floer.firstSet D.floer.secondSet) (k : ℤ),
        Module.Finite F (D.floer.cohomologyOver F o (k + n)) ∧
        rankClass F (A.toClass hn) (B.toClass hn) k =
          Module.finrank F (D.floer.cohomologyOver F o (k + n)) := by
  have hγ := D.isBraidLoop
  obtain ⟨p, hp⟩ := exists_hasTrace_loop hγ.1 (isConfigurationOf_real D.strictMono)
  have h := joinedAlong_image hn D hp
  have hs := isSpherePower_of_isNested D.isNestedMatchingLagrangian
  have h1 := h.areJoined hn hγ.1.1 hp (.refl p)
  have hL' : IsExactPath (2 * n) (fun _ => fibre n fun k => (D.points k : ℂ))
      ((fun x => D.transport x (1 + D.rescaling)) '' D.lagrangian) fun _ => id := by
    obtain ⟨f, θ, hf, -, h1, -⟩ := h1
    have h2 := hf.toIsExactPath.member (right_mem_Icc.2 zero_le_one)
    have h3 : (fibre n fun k => (D.points k : ℂ)) = fibre n (D.loop 1) :=
      fibre_eq_of_range_eq (hγ.1.2.2.2 1 (right_mem_Icc.2 zero_le_one)).1
        (Complex.ofReal_injective.comp D.strictMono.injective) hγ.1.2.2.1.symm
    rwa [← h1, h3]
  let A : GradedSubmanifold n := ⟨D.lagrangian, D.grading,
    hD ▸ isExactPath_of_isNested D.isNestedMatchingLagrangian, D.isGrading, hs⟩
  let B : GradedSubmanifold n := ⟨_, D.imageGrading, hD ▸ hL', h1.isGrading_right,
    isSpherePower_of_areJoined h1 hs⟩
  have key : ∀ (t : Fin (2 * n) → ℝ), t = symmetricPoints n → ∀ (F : Type) [Field F]
      (D : FloerData (fibre n fun k => (t k : ℂ)) (fibreVolume n) A.carrier A.grading B.carrier
        B.grading) (o : CoherentOrientation {D.J} D.firstSet D.secondSet) (k : ℤ),
          Module.Finite F (D.cohomologyOver F o (k + n)) ∧
        rankClass F (A.toClass hn) (B.toClass hn) k =
          Module.finrank F (D.cohomologyOver F o (k + n)) := by
    rintro _ rfl F _ D o k
    exact ⟨finite_cohomologyOver F D o _, rankClass_toClass F hn D o k⟩
  exact ⟨A, B, hD ▸ D.isNestedMatchingLagrangian, ⟨D.loop, _, p, hD ▸ hγ, hp, h⟩,
    fun F _ => key _ hD F D.floer⟩

end SeidelSmith
