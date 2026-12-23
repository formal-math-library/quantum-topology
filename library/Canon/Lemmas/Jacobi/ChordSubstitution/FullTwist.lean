/-
Full twists in the closures of substituted braids.
-/
import Canon.Lemmas.Braid.ConfLoop.Turns
import Canon.Lemmas.Braid.Garside
import Canon.Lemmas.Braid.GarsideValues
import Canon.Lemmas.Jacobi.ChordSubstitution.BraidClosure
import Canon.Lemmas.Kontsevich.Nu
import Canon.Lemmas.StrandChord.AllChords
import Canon.Lemmas.StrandChord.ClosureExpChord

/-!
# Full twists in the closures of substituted braids

A knot in a thin tube around an unknot is the closure of a braid times a power of the full twist of
the frame.  In the braid representation of an associator the full twist is the exponential of all
chords between distinct strands, and the cable of the isolated chord is twice these plus the
isolated chords, each of which closes to the circle with one chord.  So a power of the full twist
moves into the series on all strands and leaves a power of `exp (θ)`.

## Main results

* `StrandChord.BraidRep.val_left_braidRep_mul_dualGarside_zpow`
* `StrandChord.BraidRep.toPerm_mul_dualGarside_zpow`
* `Jacobi.map_braidClosure_mul_exp_allChords`
-/

noncomputable section

namespace StrandChord

open CompletedChordAlgebra GradedCompletion Braid BraidGroup SemidirectProduct

variable {R : Type*} [Field R] [CharZero R] {Φ : CompletedChordAlgebra R (Fin 3)}

/-- **Powers of the full twist.**  In the braid representation a braid times the `p`-th power of
the full twist is the image of the braid times `exp` of `p` times all chords between distinct
strands. -/
theorem BraidRep.val_left_braidRep_mul_dualGarside_zpow (h : IsAssociator R Φ) {N : ℕ}
    (β : BraidGroup (N + 1)) (p : ℤ) :
    ((braidRep h (N + 1) (β * dualGarside (N + 1) ^ ((N + 1 : ℤ) * p))).left).val =
      ((braidRep h (N + 1) β).left).val * exp ((p : R) • allChords R (N + 1)) := by
  obtain ⟨u, hu, huv⟩ := exists_braidRep_fullTwist_eq_inl h (Nat.lt_succ_self N)
  have hft : dualGarside (N + 1) ^ ((N + 1 : ℤ) * p) =
      Garside.fullTwist (σNat (N + 1)) 0 N ^ p := by
    rw [show (N + 1 : ℤ) = ((N + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_mul, zpow_natCast,
      dualGarside_pow_card, garside_eq_halfTwist, Garside.fullTwist_zero_left]
    rfl
  have huA : u.val = exp (allChords R (N + 1)) := by
    rw [← left_inl (φ := permAut R (Fin (N + 1))) u, ← hu]
    exact val_left_braidRep_fullTwist_top h N
  have hA : component (ChordAlgebra.degreePart R (Fin (N + 1))) 0 (allChords R (N + 1)) = 0 :=
    component_zero_allChords R (N + 1)
  have hstep : ∀ r : R, exp (r • allChords R (N + 1)) * u.val =
      exp ((r + 1) • allChords R (N + 1)) := fun r => by
    rw [huA, add_smul, one_smul,
      exp_add (by rw [map_smul, hA, smul_zero]) hA ((commute_allChords R _).smul_left _)]
  have hpow : ∀ q : ℤ, (u ^ q).val = exp ((q : R) • allChords R (N + 1)) := by
    intro q
    induction q using Int.induction_on with
    | zero => rw [zpow_zero, Units.val_one, Int.cast_zero, zero_smul, exp_zero]
    | succ i ih => rw [zpow_add_one, Units.val_mul, ih, hstep, Int.cast_add, Int.cast_one]
    | pred i ih =>
      refine u.isUnit.mul_right_cancel ?_
      rw [hstep, ← Units.val_mul, ← zpow_add_one, sub_add_cancel, ih, Int.cast_sub, Int.cast_one,
        sub_add_cancel]
  rw [map_mul, hft, map_zpow, hu, ← map_zpow, mul_left, left_inl, Units.val_mul]
  congr 1
  show permute R _ (u ^ p).val = _
  rw [hpow]
  show pull R _ (exp _) = _
  rw [pull_exp, map_smul]
  congr 2
  exact permute_allChords R _

/-- A power of the full twist does not change the permutation. -/
theorem BraidRep.toPerm_mul_dualGarside_zpow {N : ℕ} (β : BraidGroup (N + 1)) (p : ℤ) :
    toPerm (N + 1) (β * dualGarside (N + 1) ^ ((N + 1 : ℤ) * p)) = toPerm (N + 1) β := by
  have h : toPerm (N + 1) (dualGarside (N + 1) ^ (N + 1)) = 1 := by
    rw [dualGarside_pow_card, map_pow, toPerm_garside, sq]
    exact Equiv.ext fun x => Fin.rev_rev x
  rw [show (N + 1 : ℤ) = ((N + 1 : ℕ) : ℤ) by push_cast; rfl, zpow_mul, zpow_natCast, map_mul,
    map_zpow, h, one_zpow, mul_one]

end StrandChord

namespace Jacobi

open StrandChord CompletedChordAlgebra TangleSpace GradedCompletion BraidRep

variable {k : Type*} [Field k] [CharZero k] {n : ℕ}

/-- The isolated chords close to powers of the circle with one chord. -/
theorem braidClosure_mul_exp_sum_chord_self (s : Equiv.Perm (Fin n)) (x₀ : Fin n)
    (Y : CompletedChordAlgebra k (Fin n)) (c : k) :
    braidClosure k s x₀ (Y * exp (c • ∑ a : Fin n, ofDiagram k (StrandChord.Diagram.chord a a))) =
      braidClosure k s x₀ Y *
        exp ((c * n) •
          closedOfStrand k (ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0))) := by
  obtain ⟨θ₁, hθ₁, hθ⟩ : ∃ θ₁ : degreePart k (fun _ : Unit => SiteKind.circle) 1,
      (θ₁ : ClosedSpace k) = ofChordSpace k (ChordDiagram.Space.of k ChordDiagram.theta) ∧
        closedOfStrand k (ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0)) =
          ofHomogeneous _ 1 θ₁ := by
    refine ⟨⟨_, ofChordSpace_mem_degreePart k 1 _ ?_⟩, rfl, GradedCompletion.ext fun d => ?_⟩
    · have := ChordDiagram.Space.theta_pow_mem_degree k 1
      rw [pow_one] at this
      exact this
    rw [component_closedOfStrand]
    unfold ofDiagram
    rw [component_ofHomogeneous, component_ofHomogeneous]
    simp only [StrandChord.Diagram.degree_chord]
    split_ifs
    · rw [ChordAlgebra.closure_of k (fun t => by simp [Fin.fin_one_eq_zero t])]
      refine congrArg (fun D => ofChordSpace k (ChordDiagram.Space.of k D)) ?_
      unfold ChordDiagram.theta
      congr 1
      funext i
      rw [StrandChord.Diagram.closureWord_chord_diag, Fin.fin_one_eq_zero i]
      rfl
    · rw [map_zero, map_zero]
  refine GradedCompletion.ext fun d => ?_
  rw [component_braidClosure, closurePerm_component_mul_exp_smul_sum_chord, map_sum, component_mul,
    hθ, ← map_smul (ofHomogeneous _ 1)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [component_exp_ofHomogeneous_one, component_braidClosure, Submodule.coe_smul, hθ₁,
    map_smul, ofChordSpace_mul, mul_comm, ← smul_mul_assoc, mul_smul_comm, ← smul_mul_assoc]
  congr 1
  rw [Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul k, smul_smul]
  have hpow : ∀ (x : ChordDiagram.Space k 1) (e : ℕ),
      ofChordSpace k (x ^ e) = ofChordSpace k x ^ e := fun x e => by
    induction e with
    | zero => rw [pow_zero, pow_zero, ofChordSpace_one]
    | succ e ih => rw [pow_succ, pow_succ, ofChordSpace_mul, ih]
  rw [hpow, map_smul]

/-- **All chords between distinct strands in a closure.**  A multiple of all chords between
distinct strands moves into the series on all strands and leaves a multiple of the image of one
chord. -/
theorem map_braidClosure_mul_exp_allChords {a : CompletedChordAlgebra k (Fin 2)}
    (h : IsChordValue a)
    {Φ : GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle)) →ₗ[k]
      GradedCompletion (degreePart k (fun _ : Unit => SiteKind.circle))}
    (hlink : ∀ y, Φ (closedOfStrand k y) = closedOfStrand k (subst h y))
    {s : Equiv.Perm (Fin n)} {x₀ : Fin n}
    (hs : ∀ a, a ∈ List.iterate (⇑s⁻¹) x₀ (Fintype.card (Fin n)))
    (X : CompletedChordAlgebra k (Fin n)) (y : CompletedChordAlgebra k (Fin 1)) (q : ℚ) :
    Φ (braidClosure k s x₀ (X * exp (algebraMap ℚ k q • allChords k n) *
        pull k (fun _ => some 0) y)) =
      Φ (braidClosure k s x₀ (X * pull k (fun _ => some 0)
          (y * exp (algebraMap ℚ k (q / 2) •
            ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0))))) *
        exp ((-(algebraMap ℚ k (q / 2)) * n) •
          Φ (closedOfStrand k (ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0)))) := by
  set θ := ofDiagram k (StrandChord.Diagram.chord (0 : Fin 1) 0) with hθ
  set S : CompletedChordAlgebra k (Fin n) :=
    ∑ a : Fin n, ofDiagram k (StrandChord.Diagram.chord a a)
  set c := algebraMap ℚ k (q / 2)
  have hS : component (ChordAlgebra.degreePart k (Fin n)) 0 S = 0 := component_zero_sum_chord_self k
  have e : X * exp (algebraMap ℚ k q • allChords k n) * pull k (fun _ => some 0) y =
      X * pull k (fun _ => some 0) (y * exp (c • θ)) * exp ((-c) • S) := by
    rw [map_mul (pull k _), pull_const_exp_smul_chord_self, mul_div_cancel₀ q two_ne_zero]
    have hinv : exp (c • S) * exp ((-c) • S) = 1 := by
      rw [← exp_add (by rw [map_smul, hS, smul_zero]) (by rw [map_smul, hS, smul_zero])
        (((Commute.refl S).smul_left _).smul_right _), ← add_smul, add_neg_cancel, zero_smul,
        exp_zero]
    have hA : ∀ x, Commute (exp (algebraMap ℚ k q • allChords k n)) x := fun x =>
      commute_exp_left (by rw [map_smul, component_zero_allChords, smul_zero])
        ((commute_allChords k x).smul_left _)
    rw [mul_assoc X, mul_assoc X, mul_assoc _ (exp (c • S) * _), mul_assoc (exp (c • S)),
      (hA (exp ((-c) • S))).eq, ← mul_assoc (exp (c • S)), hinv, one_mul, (hA _).eq]
  rw [e, braidClosure_mul_exp_sum_chord_self]
  obtain ⟨p, -, hg⟩ := exists_braidClosure_eq_closedOfStrand_glue (k := k) hs
  rw [hg, map_closedOfStrand_mul_exp_chord h hlink]

end Jacobi

end
