/-
The bracket of a closed braid with Chebyshev polynomials is a quantum trace.
-/
import Canon.Lemmas.ColoredJones.ClosureParity
import Canon.Lemmas.ColoredJones.Tail.BracketVertexSum
import Canon.Lemmas.ColoredJones.Tail.TailBracket
import Canon.Lemmas.LinkPoly.MultiBracket
import Canon.Lemmas.FurtherNotions.ColouredJones.ClosureSum

/-!
# The coloured bracket of a closed braid

The Kauffman bracket of the closure of a braid word, with the Chebyshev polynomial `S_N` on every
circle, is up to sign the quantum trace of the braid on the irreducible module of dimension `N + 1`
of quantum `sl₂`.  This holds when every gap between two strands has a letter, as it does when the
closure is a knot.

## Main results

* `FurtherNotions.ColouredJones.multiBracketAt_closure`: the coloured bracket as a quantum trace.
* `FurtherNotions.ColouredJones.midCount_ne_zero`: in a braid word whose closure is a knot every gap has
  a letter.
-/

open Equiv Finset Braid Diagram.PD ColoredJones Lescop
open scoped LaurentPolynomial

noncomputable section

namespace FurtherNotions.ColouredJones

variable {n : ℕ} {w : List (Fin (n + 1 - 1) × Bool)} {R : Type*} [CommRing R] {η A : Rˣ}
  {φ : PowerSeries ℤ →+* R}

/-- The coloured vertex sum of the closure of the braid on one strand. -/
theorem vertexSum_closure_one (hη : η ^ 4 = -A ^ 2) (w : List (Fin (0 + 1 - 1) × Bool))
    (τ : (closureDiagram w).Dart → ℤ) (N : ℕ) :
    (closureDiagram w).vertexSum η A φ τ N =
      (-1) ^ (N * (0 + 1)) * LaurentPolynomial.eval₂ (Int.castRingHom R) A
        (framed (N + 1) (0 + 1) (w.map fun x => (x.1, !x.2))) := by
  cases w with
  | cons a w => exact a.1.elim0
  | nil =>
    have : IsEmpty (closureDiagram ([] : List (Fin (0 + 1 - 1) × Bool))).Dart :=
      inferInstanceAs (IsEmpty (Fin 0 × ZMod 4))
    have : IsEmpty (closureDiagram ([] : List (Fin (0 + 1 - 1) × Bool))).Crossing :=
      inferInstanceAs (IsEmpty (Fin 0))
    have hloops : (closureDiagram ([] : List (Fin (0 + 1 - 1) × Bool))).loops = 1 := by
      simp [closureDiagram]
    have hsum : ∀ F : ((closureDiagram ([] : List (Fin (0 + 1 - 1) × Bool))).Dart → ℕ) → R,
        F isEmptyElim = 1 → ∑ m ∈ (Fintype.piFinset fun _ => range (N + 1)).filter
          (fun m => ∀ d, m d + m ((closureDiagram _).edge d) = N), F m = 1 := fun F hF => by
      rw [sum_eq_single_of_mem isEmptyElim (mem_filter.2 ⟨Fintype.mem_piFinset.2 isEmptyElim,
        isEmptyElim⟩) fun m _ hm => absurd (Subsingleton.elim m _) hm, hF]
    rw [vertexSum_eq_sum_crossingKernel _ (closureOrientation _), hloops, pow_one, hsum _ (by simp),
      one_mul, loopWeight, sum_range, framed, map_sum, mul_sum]
    refine (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin (N + 1))) _ _ fun b => ?_).symm
    have h := congrArg Units.val (zpow_four_mul_sum hη b)
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at h
    have hone : braidMatrix (N + 1) (0 + 1)
        (List.map (fun x : Fin (0 + 1 - 1) × Bool => (x.1, !x.2)) []) b b = 1 :=
      Matrix.one_apply_eq b
    rw [hone, one_mul, LaurentPolynomial.eval₂_T]
    refine Eq.trans ?_ h.symm
    rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- **The bracket of a closed braid with Chebyshev polynomials** is the quantum trace of the word in
which the generators and their inverses are exchanged, up to sign, when every gap between two
strands has a letter. -/
theorem multiBracketAt_closure_eq_eval₂ (hη : η ^ 4 = -A ^ 2)
    (hφ : φ PowerSeries.X = ((A ^ (-4 : ℤ) : Rˣ) : R))
    (hK : ∀ g : Fin (n + 2), g ≠ 0 → g ≠ Fin.last (n + 1) → midCount w g ≠ 0) (N : ℕ) :
    LinkPoly.multiBracketAt A (closureDiagram w) (fun _ => Polynomial.Chebyshev.S R (N : ℤ)) =
      (-1) ^ (N * (n + 1)) * LaurentPolynomial.eval₂ (Int.castRingHom R) A
        (framed (N + 1) (n + 1) (w.map fun x => (x.1, !x.2))) := by
  rw [multiBracketAt_chebyshevS_eq_vertexSum (closureDiagram w) hη hφ (isTurning_closureTurn hK) N]
  cases n with
  | zero => exact vertexSum_closure_one hη w _ N
  | succ n =>
    refine vertexSum_closure_eq_framed hη hφ (fun p => ?_) N
    by_contra hp
    rcases Nat.eq_zero_or_pos w.length with h0 | hpos
    · obtain rfl := List.eq_nil_of_length_eq_zero h0
      exact hK 1 (by simp) (by simp [Fin.ext_iff]) rfl
    · obtain ⟨g, h1, h2, h3⟩ := exists_midCount_eq_zero_of_not_touches hpos (not_exists.1 hp)
      exact hK g h1 h2 h3

/-- **The coloured bracket of a closed braid**, as a Laurent polynomial in `A`. -/
theorem multiBracketAt_closure {t : ℤ[T;T⁻¹]ˣ} (ht : (t : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hK : ∀ g : Fin (n + 2), g ≠ 0 → g ≠ Fin.last (n + 1) → midCount w g ≠ 0) (N : ℕ) :
    LinkPoly.multiBracketAt t (closureDiagram w)
        (fun _ => Polynomial.Chebyshev.S ℤ[T;T⁻¹] (N : ℤ)) =
      (-1) ^ (N * (n + 1)) * LaurentPolynomial.invert (framed (N + 1) (n + 1) w) := by
  obtain ⟨η, A, φ, hη, hφ, hA, -⟩ := LinkPoly.exists_turn_data
  have hinj : Function.Injective (LaurentPolynomial.eval₂ (Int.castRingHom (LaurentSeries ℂ)) A) :=
    fun p q h => by
      ext k
      have h1 := LinkPoly.coeff_eval₂_single_neg_two A hA p k
      rw [h, LinkPoly.coeff_eval₂_single_neg_two A hA q k] at h1
      exact_mod_cast h1.symm
  refine hinj ?_
  have hAt : Units.map (LaurentPolynomial.eval₂ (Int.castRingHom (LaurentSeries ℂ)) A :
      ℤ[T;T⁻¹] →* LaurentSeries ℂ) t = A := Units.ext (by
        change LaurentPolynomial.eval₂ (Int.castRingHom (LaurentSeries ℂ)) A (t : ℤ[T;T⁻¹]) = _
        rw [ht, LaurentPolynomial.eval₂_T, zpow_one])
  rw [LinkPoly.map_multiBracketAt, hAt]
  simp only [Polynomial.Chebyshev.map_S]
  rw [multiBracketAt_closure_eq_eval₂ hη hφ hK, map_mul, map_pow, map_neg, map_one, framed_mirror]

/-- Without a letter in a gap, the strands stay on their side of it. -/
theorem strandPerm_lt_iff (g : Fin (n + 2)) : ∀ (w : List (Fin (n + 1 - 1) × Bool)),
    (∀ a ∈ w, midGap a.1 ≠ g) → ∀ p, (strandPerm w p).val < g.val ↔ p.val < g.val
  | [], _, p => by rw [strandPerm_nil, Equiv.Perm.one_apply]
  | a :: w, h, p => by
    have ha := h a List.mem_cons_self
    have ih := strandPerm_lt_iff g w fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [strandPerm_cons, Equiv.Perm.mul_apply, ih, BraidGroup.adjSwap]
    have hne : a.1.val + 1 ≠ g.val := fun e => ha (Fin.ext e)
    rw [Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1]
      dsimp only
      omega
    · rw [h2]
      dsimp only
      omega
    · rfl

/-- For a braid word whose closure is a knot every gap between two strands has a letter. -/
theorem midCount_ne_zero {w : List (Fin (n + 1 - 1) × Bool)}
    (hw : (strandPerm w).IsCycleOn Set.univ) {g : Fin (n + 2)} (h0 : g ≠ 0)
    (hl : g ≠ Fin.last (n + 1)) : midCount w g ≠ 0 := by
  intro h
  have hg : ∀ a ∈ w, midGap a.1 ≠ g := by
    simpa [midCount, midsBefore, List.countP_eq_zero] using h
  obtain ⟨i, hi⟩ := (hw.2 (Set.mem_univ 0) (Set.mem_univ (Fin.last n))).exists_nat_pow_eq
  have key : ∀ i : ℕ, ((strandPerm w ^ i) 0).val < g.val := fun i => by
    induction i with
    | zero => exact Fin.pos_iff_ne_zero.2 h0
    | succ i ih => rw [pow_succ', Equiv.Perm.mul_apply, strandPerm_lt_iff g w hg]; exact ih
  have h1 := key i
  rw [hi, Fin.val_last] at h1
  exact hl (Fin.ext (by rw [Fin.val_last]; omega))

end FurtherNotions.ColouredJones
