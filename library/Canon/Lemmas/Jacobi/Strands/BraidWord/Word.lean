/-
The half turns of neighbouring lines as conjugated generators of a braiding pair.
-/
import Canon.Lemmas.Jacobi.Strands.BraidWord.Conjugate
import Canon.Lemmas.Jacobi.Strands.Collision.Associator
import Canon.Lemmas.Jacobi.Strands.Symmetry.HalfTurn

/-!
# Half turns as conjugated generators

Over the complex numbers the segments of feet are invertible series of chord diagrams and the half
turns, with their transpositions, are letters in the semidirect product with the permutations.
The identities between the holonomies at feet at rest and gathered feet say that these letters are
the generators of the pair of the associator and the half turn of two lines, conjugated along the
chain of the gathering segments.

## Main definitions

* `Jacobi.Strands.segmentUnit`, `Jacobi.Strands.gatherUnit`, `Jacobi.Strands.associatorUnit`
* `Jacobi.Strands.turnLetter`: the letters.

## Main results

* `Jacobi.Strands.left_turnLetter`
* `Jacobi.Strands.turnLetter_conj`: the letters are conjugated generators.

This file contains lemmas and auxiliary definitions only.
-/

open StrandChord StrandChord.CompletedChordAlgebra Braid BraidGroup SemidirectProduct

noncomputable section

namespace StrandChord.BraidRep

variable {R : Type*} [CommRing R] {Φ : (CompletedChordAlgebra R (Fin 3))ˣ}
  {r : (CompletedChordAlgebra R (Fin 2))ˣ}

/-- The exchange of two strands fixes a symmetric element placed on them. -/
theorem permAut_pair (hr : pullU R ![some 1, some 0] r = r) {n : ℕ} (i : Fin (n - 1)) :
    permAut R (Fin n) (adjSwap n i) (pullU R (pair n i.val) r) = pullU R (pair n i.val) r := by
  conv_lhs => rw [← hr, pullU_pullU, permAut_pullU]
  refine congrArg (fun g => pullU R g r) (funext fun c => ?_)
  simp only [pair, adjSwap_symm_apply]
  split_ifs <;> first | omega | rfl

/-- The series of a signed generator. -/
theorem left_signedGen (h : IsBraidingPair R Φ r) {n : ℕ} (i : Fin (n - 1)) (b : Bool) :
    (signedGen h (i, b)).left = (pullU R (cab n i.val) Φ)⁻¹ *
      pullU R (pair n i.val) (cond b r r⁻¹) *
      permAut R (Fin n) (adjSwap n i) (pullU R (cab n i.val) Φ) := by
  have hinv : (adjSwap n i)⁻¹ = adjSwap n i := Equiv.swap_inv _ _
  cases b
  · simp [signedGen, gen, hinv, permAut_pair h.symm, mul_assoc]
  · simp [signedGen, gen, mul_assoc]

end StrandChord.BraidRep

namespace Jacobi.Strands

open StrandChord.BraidRep

/-- The series of a segment of feet, invertible as the segment back gives the inverse. -/
def segmentUnit {n : ℕ} (P Q : Feet n) : (CompletedChordAlgebra ℂ (Fin n))ˣ where
  val := chordImage ℂ (Fin n) (segment P Q)
  inv := chordImage ℂ (Fin n) (segment Q P)
  val_inv := by rw [← map_mul, segment_mul_symm, map_one]
  inv_val := by rw [← map_mul, segment_mul_symm, map_one]

/-- The series of the segment from the gathered feet to the feet at rest. -/
def gatherUnit (n : ℕ) : (CompletedChordAlgebra ℂ (Fin n))ˣ :=
  segmentUnit (gatheredFeet n) (lineFeet n)

/-- The associator as an invertible series of chord diagrams. -/
def associatorUnit : (CompletedChordAlgebra ℂ (Fin 3))ˣ :=
  segmentUnit (axisFeet ![0, 1, 1]) (axisFeet ![0, 0, 1])

/-- The associator is the image of that of Jacobi diagrams. -/
theorem val_associatorUnit : associatorUnit.val = chordImage ℂ (Fin 3) associatorSeries :=
  rfl

/-- The half turn of a letter with its transposition. -/
def turnLetter (n : ℕ) (a : Fin (n - 1) × Bool) : BraidRep.Semi ℂ n :=
  ⟨segmentUnit (lineFeet n) (turnFeet n a) *
    segmentUnit (turnFeet n a) (lineFeet n ∘ adjSwap n a.1), adjSwap n a.1⟩

/-- The transposition of a letter. -/
theorem right_turnLetter (n : ℕ) (a : Fin (n - 1) × Bool) :
    (turnLetter n a).right = adjSwap n a.1 :=
  rfl

/-- The series of a letter is the image of its half turn. -/
theorem left_turnLetter (n : ℕ) (a : Fin (n - 1) × Bool) :
    (turnLetter n a).left.val = chordImage ℂ (Fin n) (halfTurn n a) :=
  (map_mul (chordImage ℂ (Fin n)) _ _).symm

/-- Cabling commutes with the passage to chord diagrams. -/
theorem pull_chordImage_cable {n n' : ℕ} (f : Fin n' → Option (Fin n)) (x : StrandSeries n) :
    pull ℂ f (chordImage ℂ (Fin n) x) = chordImage ℂ (Fin n') (cable f x) :=
  pull_chordImage f x

/-- A transposition acts on images by cabling along itself. -/
theorem val_permAut_adjSwap {n : ℕ} (i : Fin (n - 1)) {u : (CompletedChordAlgebra ℂ (Fin n))ˣ}
    {x : StrandSeries n} (hu : u.val = chordImage ℂ (Fin n) x) :
    (permAut ℂ (Fin n) (adjSwap n i) u).val =
      chordImage ℂ (Fin n) (cable (fun c => some (adjSwap n i c)) x) := by
  rw [permAut_apply, val_pullU, hu, pull_chordImage_cable,
    show (fun c => some ((adjSwap n i).symm c)) = fun c => some (adjSwap n i c) by
      funext c; rw [show (adjSwap n i).symm = adjSwap n i from Equiv.swap_inv _ _]]

variable
  (hA : ∀ n (a : Fin (n - 1) × Bool) (i : Fin (n + 1 - 1)), i.val = a.1.val →
    segment (gatheredFeet (n + 1)) (lineFeet (n + 1)) * halfTurn (n + 1) (i, a.2) =
      cable (addLast n) (halfTurn n a) *
        cable (fun c => some (adjSwap (n + 1) i c))
          (segment (gatheredFeet (n + 1)) (lineFeet (n + 1))))
  (hB : ∀ m b,
    cable (addLast (m + 1)) (segment (gatheredFeet (m + 1)) (lineFeet (m + 1))) *
        segment (gatheredFeet (m + 2)) (lineFeet (m + 2)) *
        halfTurn (m + 2) (⟨m, by omega⟩, b) =
      cable (cab (m + 2) m) (segment (axisFeet ![0, 0, 1]) (axisFeet ![0, 1, 1])) *
        cable (pair (m + 2) m) (halfTurn 2 ((0 : Fin 1), b)) *
        cable (fun c => some (adjSwap (m + 2) ⟨m, by omega⟩ c))
          (cable (cab (m + 2) m) associatorSeries *
            (cable (addLast (m + 1)) (segment (gatheredFeet (m + 1)) (lineFeet (m + 1))) *
              segment (gatheredFeet (m + 2)) (lineFeet (m + 2)))))

include hA hB in
/-- **The half turns are generators conjugated along the gathering chain.** -/
theorem turnLetter_conj (r : (CompletedChordAlgebra ℂ (Fin 2))ˣ)
    (hP : IsBraidingPair ℂ associatorUnit r)
    (hr : r.val = GradedCompletion.exp (algebraMap ℚ ℂ 2⁻¹ • halfTurnLog)) :
    (∀ n (x : Fin (n - 1) × Bool) (i : Fin (n + 1 - 1)), i.val = x.1.val →
      turnLetter (n + 1) (i, x.2) = conjBy (gatherUnit (n + 1))
        (inl (pullU ℂ (addLast n) (turnLetter n x).left) * inr (adjSwap (n + 1) i))) ∧
    ∀ m b, turnLetter (m + 2) (⟨m, by omega⟩, b) =
      conjBy (pullU ℂ (addLast (m + 1)) (gatherUnit (m + 1)) * gatherUnit (m + 2))
        (signedGen hP (n := m + 2) (⟨m, by omega⟩, b)) := by
  rw [exp_half_halfTurnLog] at hr
  refine ⟨fun n x i hi => SemidirectProduct.ext ?_ ?_, fun m b => SemidirectProduct.ext ?_ ?_⟩
  · apply Units.ext
    rw [left_turnLetter, left_conjBy]
    simp only [mul_left, left_inl, right_inl, left_inr, right_inr, mul_right, one_mul, map_one,
      mul_one, Units.val_mul, val_pullU, left_turnLetter, pull_chordImage_cable]
    rw [val_permAut_adjSwap i (x := segment (gatheredFeet (n + 1)) (lineFeet (n + 1))) rfl]
    change _ = chordImage ℂ _ (segment (lineFeet (n + 1)) (gatheredFeet (n + 1))) * _ * _
    rw [mul_assoc, ← map_mul, ← hA n x i hi, ← map_mul, ← mul_assoc, segment_mul_symm, one_mul]
  · simp [right_turnLetter, right_conjBy]
  · have hr' : ∀ b, (cond b r r⁻¹).val = chordImage ℂ (Fin 2) (halfTurn 2 ((0 : Fin 1), b)) := by
      intro b
      cases b
      · exact Units.inv_eq_of_mul_eq_one_right
          (by rw [hr, ← map_mul, halfTurn_two_mul_clockwise, map_one])
      · exact hr
    apply Units.ext
    rw [left_turnLetter, left_conjBy, right_signedGen, left_signedGen]
    simp only [Units.val_mul, mul_inv_rev, map_mul, ← map_inv (pullU ℂ _), val_pullU, hr']
    rw [val_permAut_adjSwap (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 2 - 1))
        (x := cable (cab (m + 2) m) associatorSeries) (by
          rw [val_pullU, val_associatorUnit, pull_chordImage_cable]),
      val_permAut_adjSwap (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 2 - 1))
        (x := cable (addLast (m + 1)) (segment (gatheredFeet (m + 1)) (lineFeet (m + 1))))
        (pull_chordImage_cable _ _),
      val_permAut_adjSwap (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 2 - 1))
        (x := segment (gatheredFeet (m + 2)) (lineFeet (m + 2))) rfl]
    change _ = chordImage ℂ _ (segment (lineFeet (m + 2)) (gatheredFeet (m + 2))) *
      pull ℂ _ (chordImage ℂ _ (segment (lineFeet (m + 1)) (gatheredFeet (m + 1)))) *
      (pull ℂ _ (chordImage ℂ _ (segment (axisFeet ![0, 0, 1]) (axisFeet ![0, 1, 1]))) * _ * _) * _
    simp only [pull_chordImage_cable, ← map_mul]
    refine congrArg _ ?_
    have e := hB m b
    have hu : cable (addLast (m + 1)) (segment (lineFeet (m + 1)) (gatheredFeet (m + 1))) *
        cable (addLast (m + 1)) (segment (gatheredFeet (m + 1)) (lineFeet (m + 1))) = 1 := by
      rw [← map_mul, segment_mul_symm, map_one]
    simp only [map_mul, mul_assoc] at e ⊢
    rw [← e, ← mul_assoc (cable (addLast (m + 1)) _), hu, one_mul, ← mul_assoc, segment_mul_symm,
      one_mul]
  · simp [right_turnLetter, right_conjBy, right_signedGen]

end Jacobi.Strands

end
