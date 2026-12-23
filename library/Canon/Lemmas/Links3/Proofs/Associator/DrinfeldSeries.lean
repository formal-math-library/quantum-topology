import Canon.Associator.DrinfeldSeries
import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.Links3.Proofs.Braid.HorizontalChords
import Canon.Other.Proofs.Lemmas.FiniteType.Chord.Horizontal

/-!
# Two forms of the axioms of a Drinfeld associator

A Drinfeld associator is a group-like series `Φ(A, B)` in two variables. The official notion
`Associator.IsDrinfeldAssociator` states its hexagon relation in the free algebra, for `A`, `B` and
`C = -A - B`, and `Canon.FiniteType.IsDrinfeldSeries` states it for the three chords on three
strands, whose sum is central. The two notions agree, with parameter `1`.

## Main results

* `Published3.Links.freeSeriesEquiv`: the two algebras of series in noncommuting variables.
* `Published3.Links.isDrinfeldSeries_iff_isDrinfeldAssociator`: the two notions of an associator
  agree, over every commutative `ℚ`-algebra.
* `Published3.Links.isDrinfeldSeries_iff`: over a field of characteristic zero, both are Drinfel'd
  series in the sense of `Associator.IsDrinfeldSeries`.
-/

noncomputable section

namespace Published3.Links

open Canon.FiniteType Canon.HorizontalChordAlgebra
open Canon (chord)

variable (R : Type*) [CommRing R] (X : Type*)

/-- The two algebras of series in noncommuting variables are the same. -/
def freeSeriesEquiv :
    Canon.FreeSeries R X ≃ₐ[R] GradedCompletion (FreeAlgebra.gradedPart R X) :=
  Subalgebra.equivOfEq _ _ rfl

variable {R X}

/-- The two notions of a group-like series agree. -/
theorem isGroupLike_freeSeriesEquiv_iff (Φ : Canon.FreeSeries R X) :
    Associator.IsGroupLike (freeSeriesEquiv R X Φ) ↔ Canon.FreeSeries.IsGroupLike Φ :=
  ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- The series on three strands is the value at the two chords of neighbouring strands. -/
theorem coe_onThreeStrands (Φ : Canon.FreeSeries R (Fin 2)) :
    (onThreeStrands Φ : PowerSeries (Canon.HorizontalChordAlgebra R 3)) =
      Associator.eval (freeSeriesEquiv R _ Φ) (chord 0 1) (chord 1 2) := by
  ext d
  rw [Associator.coeff_eval]
  exact component_onThreeStrands Φ d

/-- The series after a map of strands is the value at the images of the two chords. -/
theorem coe_strandMapSeries_onThreeStrands {n : ℕ} (f : Fin n → Option (Fin 3))
    (Φ : Canon.FreeSeries R (Fin 2)) :
    (strandMapSeries f (onThreeStrands Φ) : PowerSeries (Canon.HorizontalChordAlgebra R n)) =
      Associator.eval (freeSeriesEquiv R _ Φ) (blockChord f 0 1) (blockChord f 1 2) := by
  have h : (strandMapSeries f (onThreeStrands Φ) :
      PowerSeries (Canon.HorizontalChordAlgebra R n)) = PowerSeries.map (strandMap f).toRingHom
        (onThreeStrands Φ : PowerSeries (Canon.HorizontalChordAlgebra R 3)) := by
    ext d
    rw [PowerSeries.coeff_map]
    exact Canon.GradedCompletion.component_map (strandMap f)
      (fun k _ => strandMap_mem_degree f k) (onThreeStrands Φ) d
  rw [h, coe_onThreeStrands, Associator.map_eval, strandMap_chord, strandMap_chord]

variable [Algebra ℚ R]

/-- The exponential of half a series with one term, in degree one. -/
theorem coe_expHalf {n : ℕ} {t : Canon.gradedCompletion (degree R n)}
    {c : Canon.HorizontalChordAlgebra R n}
    (hc : ∀ k, Canon.GradedCompletion.component k t = if k = 1 then c else 0) :
    (expHalf t (hc 0) : PowerSeries (Canon.HorizontalChordAlgebra R n)) =
      PowerSeries.halfExp R c := by
  have hpow : ∀ k d, Canon.GradedCompletion.component d (t ^ k) = if d = k then c ^ k else 0 := by
    intro k
    induction k with
    | zero => intro d; rw [pow_zero, pow_zero, Canon.GradedCompletion.component_one]
    | succ k ih =>
      intro d
      rw [pow_succ, pow_succ, Canon.GradedCompletion.component_mul]
      simp only [ih, hc]
      split_ifs with h
      · subst h
        rw [Finset.sum_eq_single (k, 1)]
        · simp
        · intro p _ hp
          split_ifs with h1 h2
          · exact absurd (Prod.ext h1 h2) hp
          all_goals simp
        · simp
      · refine Finset.sum_eq_zero fun p hp => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        split_ifs with h1 h2
        · omega
        all_goals simp
  have h0 : Canon.GradedCompletion.component 0 (algebraMap ℚ R (1 / 2) • t) = 0 := by
    rw [map_smul, hc, if_neg zero_ne_one, smul_zero]
  ext d
  rw [PowerSeries.coeff_halfExp]
  refine (Canon.GradedCompletion.component_evalSeries _ h0 _ d).trans ?_
  rw [Finset.sum_eq_single d]
  · rw [smul_pow, map_smul, hpow, if_pos rfl, PowerSeries.coeff_exp, smul_smul, ← map_pow,
      ← map_mul]
    congr 2
    rw [mul_inv, one_div, one_div, inv_pow, mul_comm]
  · intro k _ hk
    rw [smul_pow, map_smul, hpow, if_neg hk.symm, smul_zero, smul_zero]
  · simp

/-- The hexagon relation of the proofs in terms of values. -/
theorem hexagon_iff (Φ : Canon.FreeSeries R (Fin 2)) {a b c : Canon.HorizontalChordAlgebra R 3}
    (ha : chord 0 1 = a) (hb : chord 1 2 = b) (hc : chord 0 2 = c) :
    hexagonLeft (onThreeStrands Φ) = hexagonRight (onThreeStrands Φ) ↔
      Associator.eval (freeSeriesEquiv R _ Φ) b c * PowerSeries.halfExp R (a + c) *
        Associator.eval (freeSeriesEquiv R _ Φ) a b =
      PowerSeries.halfExp R c * Associator.eval (freeSeriesEquiv R _ Φ) a c *
        PowerSeries.halfExp R a := by
  have hs : ∀ (i j : Fin 3) (k : ℕ), Canon.GradedCompletion.component k (chordSeries (R := R) i j) =
      if k = 1 then chord i j else 0 := fun i j k => by
    rw [chordSeries, Canon.GradedCompletion.component_of]
  rw [Subtype.ext_iff, hexagonLeft, hexagonRight]
  simp only [Subalgebra.coe_mul, coe_strandMapSeries_onThreeStrands, coe_onThreeStrands]
  rw [coe_expHalf (hs 0 2), coe_expHalf (hs 0 1),
    coe_expHalf (c := chord 0 1 + chord 0 2) fun k => by
      rw [map_add, hs, hs]; split_ifs <;> simp]
  simp [blockChord, Finset.sum_filter, Fin.sum_univ_three, Canon.chord_comm (2 : Fin 3) 0,
    Canon.chord_comm (1 : Fin 3) 0, ha, hb, hc]

/-- An official associator with parameter `1` satisfies the axioms of the proofs. -/
theorem isDrinfeldSeries_of_isDrinfeldAssociator {Φ : Canon.FreeSeries R (Fin 2)}
    (h : Associator.IsDrinfeldAssociator (1 : R) (freeSeriesEquiv R _ Φ)) :
    IsDrinfeldSeries Φ := by
  have hsum : ∀ i j k : Fin 3, i ≠ k → j ≠ k →
      Commute (chord i j + chord i k + chord j k : Canon.HorizontalChordAlgebra R 3) (chord i j) :=
    fun i j k hik hjk => by
      rw [add_assoc]
      exact (Commute.refl _).add_left (Canon.commute_chord_add hik hjk).symm
  refine ⟨(isGroupLike_freeSeriesEquiv_iff Φ).1 h.groupLike, ?_, ?_, ?_, ?_⟩
  · rw [Subtype.ext_iff, Subalgebra.coe_mul, coe_strandMapSeries_onThreeStrands,
      coe_onThreeStrands]
    simpa [blockChord, Finset.sum_filter, Fin.sum_univ_three, Canon.chord_comm (2 : Fin 3) 1,
      Canon.chord_comm (1 : Fin 3) 0] using h.eval_swap_mul (chord 1 2) (chord (0 : Fin 3) 1)
  · rw [Subtype.ext_iff, Subalgebra.coe_mul, coe_strandMapSeries_onThreeStrands,
      coe_onThreeStrands]
    simpa [blockChord, Finset.sum_filter, Fin.sum_univ_three, Canon.chord_comm (2 : Fin 3) 1,
      Canon.chord_comm (1 : Fin 3) 0] using h.eval_swap_mul (chord (0 : Fin 3) 1) (chord 1 2)
  · rw [Subtype.ext_iff, pentagonLeft, pentagonRight]
    simp only [Subalgebra.coe_mul, coe_strandMapSeries_onThreeStrands]
    simpa [blockChord, Finset.sum_filter, Fin.sum_univ_four] using
      h.eval_pentagon (fun i j => (chord i j : Canon.HorizontalChordAlgebra R 4)) Canon.chord_comm
        (fun i j l _ hil hjl => (Canon.commute_chord_add hil hjl).eq)
        fun i j l m _ _ hil him hjl hjm => (Canon.commute_chord hil him hjl hjm).eq
  · refine (hexagon_iff Φ rfl rfl rfl).2 (h.eval_hexagon _ _ _ ?_ ?_ ?_)
    · simpa only [add_right_comm] using hsum 0 1 2 (by decide) (by decide)
    · have := hsum 1 2 0 (by decide) (by decide)
      rwa [Canon.chord_comm 1 0, Canon.chord_comm 2 0, add_comm (chord 1 2) (chord 0 1)] at this
    · have := hsum 0 2 1 (by decide) (by decide)
      rwa [Canon.chord_comm 2 1, add_assoc, add_comm] at this

/-- A series with the axioms of the proofs is inverted by exchanging the two elements at which it
is taken. -/
theorem eval_swap_mul_of_isDrinfeldSeries {Φ : Canon.FreeSeries R (Fin 2)}
    (h : IsDrinfeldSeries Φ) {S : Type*} [Ring S] [Algebra R S] (a b : S) :
    Associator.eval (freeSeriesEquiv R _ Φ) b a * Associator.eval (freeSeriesEquiv R _ Φ) a b =
      1 := by
  have h1 := Subtype.ext_iff.1 h.2.2.1
  rw [Subalgebra.coe_mul, coe_strandMapSeries_onThreeStrands, coe_onThreeStrands] at h1
  have h2 := congrArg (PowerSeries.map ((FreeAlgebra.lift R ![a, b]).comp toFree).toRingHom) h1
  simp only [map_mul, Associator.map_eval] at h2
  simpa [blockChord, Finset.sum_filter, Fin.sum_univ_three, freeFamily] using h2

/-- In a monoid, from `p q s = u v w` follows `e k u v w l = 1` if `e`, `k`, `l` are inverse to
`q`, `p`, `s`. -/
private theorem mul_eq_one_of_mul_eq {M : Type*} [Monoid M] {e k l p q s u v w : M}
    (h : p * q * s = u * v * w) (hp : k * p = 1) (hs : s * l = 1) (hq : e * q = 1) :
    e * k * u * v * w * l = 1 :=
  calc e * k * u * v * w * l = e * (k * (u * v * w) * l) := by simp only [mul_assoc]
    _ = e * (k * p * q * (s * l)) := by rw [← h]; simp only [mul_assoc]
    _ = 1 := by rw [hp, hs, one_mul, mul_one, hq]

/-- The two notions of a Drinfeld associator agree, with parameter `1`. -/
theorem isDrinfeldSeries_iff_isDrinfeldAssociator (Φ : Canon.FreeSeries R (Fin 2)) :
    IsDrinfeldSeries Φ ↔ Associator.IsDrinfeldAssociator (1 : R) (freeSeriesEquiv R _ Φ) := by
  refine ⟨fun h => ⟨?_, ?_, (isGroupLike_freeSeriesEquiv_iff Φ).2 h.1,
    eval_swap_mul_of_isDrinfeldSeries h _ _⟩, isDrinfeldSeries_of_isDrinfeldAssociator⟩
  · have h1 := congrArg (PowerSeries.map ((FreeAlgebra.lift R
      ![FreeAlgebra.ι R (1 : Fin 2), FreeAlgebra.ι R 0]).comp toFree).toRingHom)
      ((hexagon_iff Φ rfl rfl rfl).1 h.hexagon)
    simp only [map_mul, Associator.map_eval, PowerSeries.map_halfExp] at h1
    simp only [AlgHom.comp_apply, map_add, toFree_chord, freeFamily, Matrix.cons_val, map_sub,
      map_neg, FreeAlgebra.lift_ι_apply] at h1
    rw [show -FreeAlgebra.ι R (1 : Fin 2) - FreeAlgebra.ι R 0 =
        -FreeAlgebra.ι R 0 - FreeAlgebra.ι R 1 by abel,
      show FreeAlgebra.ι R (1 : Fin 2) + (-FreeAlgebra.ι R 0 - FreeAlgebra.ι R 1) =
        -FreeAlgebra.ι R 0 by abel] at h1
    simp only [Associator.expSeries_half]
    exact mul_eq_one_of_mul_eq h1 (eval_swap_mul_of_isDrinfeldSeries h _ _)
      (eval_swap_mul_of_isDrinfeldSeries h _ _) (PowerSeries.halfExp_mul_neg R _)
  · have h1 := Subtype.ext_iff.1 h.pentagon
    simp only [pentagonLeft, pentagonRight, Subalgebra.coe_mul,
      coe_strandMapSeries_onThreeStrands] at h1
    have h2 := congrArg (PowerSeries.map (horizontalEquiv R 4).symm.toAlgHom.toRingHom) h1
    simp only [map_mul, Associator.map_eval] at h2
    have e : ∀ (i j : Fin 4) (hij : i ≠ j), (horizontalEquiv R 4).symm (chord i j) =
        ChordDiagram.HorizontalAlgebra.chord R i j hij := fun i j hij =>
      (AlgEquiv.symm_apply_eq _).2 (horizontalEquiv_chord i j hij).symm
    simp [blockChord, Finset.sum_filter, Fin.sum_univ_four, e] at h2
    exact h2.symm

/-- Over a field of characteristic zero, the associators of the proofs are the Drinfel'd series. -/
theorem isDrinfeldSeries_iff {K : Type*} [Field K] [CharZero K] (Φ : Canon.FreeSeries K (Fin 2)) :
    IsDrinfeldSeries Φ ↔ Associator.IsDrinfeldSeries (freeSeriesEquiv K _ Φ) :=
  isDrinfeldSeries_iff_isDrinfeldAssociator Φ

end Published3.Links
