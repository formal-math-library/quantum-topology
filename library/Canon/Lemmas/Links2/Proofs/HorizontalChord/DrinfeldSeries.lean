import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.Links2.Proofs.HorizontalChord.StrandBlocks
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Drinfeld series

The proofs call a series in two noncommuting variables a Drinfeld series if it is group-like and
its value on three strands satisfies skew symmetry, the pentagon relation and one hexagon relation
in the algebras of horizontal chord diagrams on three and four strands.  The official definition
asks for the two-cycle relation and a hexagon relation with six factors in the free algebra, and for
the pentagon relation.  Both say the same.

## Main results

* `Published2.Links.HorizontalChord.isDrinfeldSeries_iff`: a series is a Drinfeld series if and only
  if it is a Drinfeld associator with parameter `1`.
-/

noncomputable section

namespace Published2.Links.HorizontalChord

open Canon (chord)
open Canon.HorizontalChordAlgebra Canon.FiniteType
open Associator (eval)
open _root_.ChordDiagram (HorizontalAlgebra)
open PowerSeries (halfExp)

variable {R : Type*} [CommRing R] {S : Type*} [Ring S] [Algebra R S] {n : ℕ}

/-- The value of a Drinfeld series of the proofs on three strands, in an algebra. -/
theorem map_onThreeStrands (f : Canon.HorizontalChordAlgebra R 3 →ₐ[R] S)
    (Φ : Canon.FreeSeries R (Fin 2)) :
    PowerSeries.map f.toRingHom (onThreeStrands Φ).1 =
      eval (freeSeriesEquiv R (Fin 2) Φ) (f (chord 0 1)) (f (chord 1 2)) := by
  ext d
  rw [Associator.coeff_eval, component_freeSeriesEquiv, PowerSeries.coeff_map]
  refine (congrArg f (component_onThreeStrands Φ d)).trans ?_
  refine (AlgHom.comp_apply f _ _).symm.trans
    (DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun i => ?_)) _)
  fin_cases i <;> simp

/-- A series with its strands replaced, in an algebra. -/
theorem map_strandMapSeries (f : Canon.HorizontalChordAlgebra R n →ₐ[R] S)
    (g : Fin n → Option (Fin 3)) (x : Canon.gradedCompletion (degree R 3)) :
    PowerSeries.map f.toRingHom (strandMapSeries g x).1 =
      PowerSeries.map (f.comp (strandMap g)).toRingHom x.1 := by
  ext d
  have h : Canon.GradedCompletion.component d (strandMapSeries g x) =
      strandMap g (Canon.GradedCompletion.component d x) := Canon.GradedCompletion.component_map ..
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact congrArg f h

/-- The half-twist of a combination of chords, in an algebra. -/
theorem map_expHalf [Algebra ℚ R] (f : Canon.HorizontalChordAlgebra R n →ₐ[R] S)
    (a : degree R n 1) {x} (hx : x = Canon.GradedCompletion.of 1 a) (h) :
    PowerSeries.map f.toRingHom (expHalf x h).1 = halfExp R (f a) := by
  subst hx
  rw [← PowerSeries.map_halfExp R f]
  refine congrArg _ ?_
  have hφ : ∀ d a, (AlgEquiv.refl : Canon.HorizontalChordAlgebra R n ≃ₐ[R] _) a ∈ degree R n d ↔
    a ∈ degree R n d := fun _ _ => Iff.rfl
  have he : Completion.equiv AlgEquiv.refl hφ
      (algebraMap ℚ R (1 / 2) • Canon.GradedCompletion.of 1 a) =
        GradedCompletion.ofHomogeneous (degree R n) 1 (algebraMap ℚ R (1 / 2) • a) :=
    GradedCompletion.ext fun d => by
      rw [Completion.component_equiv, GradedCompletion.component_ofHomogeneous, ← map_smul,
        Canon.GradedCompletion.component_of]
      rfl
  ext d
  have h1 := GradedCompletion.component_exp_ofHomogeneous_one (algebraMap ℚ R (1 / 2) • a) d
  rw [← he, ← Completion.equiv_exp _ (by rw [map_smul, h, smul_zero]),
    Completion.component_equiv] at h1
  rw [PowerSeries.coeff_halfExp]
  refine Eq.trans h1 ?_
  rw [Submodule.coe_smul, smul_pow, smul_smul, ← map_pow, ← map_mul, mul_inv, one_div, inv_pow,
    mul_comm]

/-- The relations for a Drinfeld series of the proofs, as equations of power series. -/
theorem isDrinfeldSeries_iff_eval [Algebra ℚ R] (Φ : Canon.FreeSeries R (Fin 2)) :
    let ev (a b : Canon.HorizontalChordAlgebra R 3) := eval (freeSeriesEquiv R (Fin 2) Φ) a b
    let ev' (a b : Canon.HorizontalChordAlgebra R 4) := eval (freeSeriesEquiv R (Fin 2) Φ) a b
    IsDrinfeldSeries Φ ↔
      Associator.IsGroupLike (freeSeriesEquiv R (Fin 2) Φ) ∧
      ev (chord 0 1) (chord 1 2) * ev (chord 1 2) (chord 0 1) = 1 ∧
      ev (chord 1 2) (chord 0 1) * ev (chord 0 1) (chord 1 2) = 1 ∧
      ev' (chord 1 2) (chord 2 3) * ev' (chord 0 1 + chord 0 2) (chord 1 3 + chord 2 3) *
          ev' (chord 0 1) (chord 1 2) =
        ev' (chord 0 1) (chord 1 2 + chord 1 3) * ev' (chord 0 2 + chord 1 2) (chord 2 3) ∧
      ev (chord 1 2) (chord 0 2) * halfExp R (chord 0 1 + chord 0 2) *
          ev (chord 0 1) (chord 1 2) =
        halfExp R (chord 0 2) * ev (chord 0 1) (chord 0 2) * halfExp R (chord 0 1) := by
  intro ev ev'
  have inj : ∀ {n} {x y : Canon.gradedCompletion (degree R n)}, x = y ↔
      PowerSeries.map (AlgHom.id R (Canon.HorizontalChordAlgebra R n)).toRingHom x.1 =
        PowerSeries.map (AlgHom.id R (Canon.HorizontalChordAlgebra R n)).toRingHom y.1 := by
    refine fun {n x y} => ⟨fun h => h ▸ rfl, fun h => Subtype.ext (PowerSeries.ext fun d => ?_)⟩
    have := congrArg (PowerSeries.coeff d) h
    rwa [PowerSeries.coeff_map, PowerSeries.coeff_map] at this
  have h01 := (Canon.chord_comm (R := R) (1 : Fin 3) 0)
  have h12 := (Canon.chord_comm (R := R) (2 : Fin 3) 1)
  have h02 := (Canon.chord_comm (R := R) (2 : Fin 3) 0)
  refine and_congr ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩ ?_
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  · rw [inj]
    simp only [MulMemClass.coe_mul, map_mul, map_strandMapSeries, map_onThreeStrands]
    simp [blockChord, Finset.sum_filter, Fin.sum_univ_three, ev, h01, h12]
  · rw [inj]
    simp only [MulMemClass.coe_mul, map_mul, map_strandMapSeries, map_onThreeStrands]
    simp [blockChord, Finset.sum_filter, Fin.sum_univ_three, ev, h01, h12]
  · rw [inj]
    simp only [pentagonLeft, pentagonRight, MulMemClass.coe_mul, map_mul, map_strandMapSeries,
      map_onThreeStrands]
    simp [blockChord, Finset.sum_filter, Fin.sum_univ_four, ev']
  · rw [inj]
    simp only [hexagonLeft, hexagonRight, MulMemClass.coe_mul, map_mul, map_strandMapSeries,
      map_onThreeStrands]
    rw [map_expHalf _ _ (x := chordSeries 0 1) rfl, map_expHalf _ _ (x := chordSeries 0 2) rfl,
      map_expHalf _ _ (x := chordSeries 0 1 + chordSeries 0 2) (map_add _ _ _).symm]
    simp [blockChord, Finset.sum_filter, Fin.sum_univ_three, ev, h01, h02]

/-- **Drinfeld series.** A series in two noncommuting variables is a Drinfeld series in the sense of
the proofs if and only if it is a Drinfeld associator with parameter `1` in the official sense. -/
theorem isDrinfeldSeries_iff [Algebra ℚ R] (Φ : Canon.FreeSeries R (Fin 2)) :
    IsDrinfeldSeries Φ ↔ Associator.IsDrinfeldAssociator (1 : R) (freeSeriesEquiv R (Fin 2) Φ) := by
  refine (isDrinfeldSeries_iff_eval Φ).trans ⟨?_, fun h => ?_⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    -- the chords `t₁₂` and `t₂₃` go to two elements `x`, `y`, and `t₁₃` to `-x - y`
    let f (x y : FreeAlgebra R (Fin 2)) : Canon.HorizontalChordAlgebra R 3 →ₐ[R] _ :=
      (FreeAlgebra.lift R ![x, y]).comp toFree
    have e1 : ∀ x y, f x y (chord 0 1) = x := fun x y => by simp [f, freeFamily]
    have e2 : ∀ x y, f x y (chord 1 2) = y := fun x y => by simp [f, freeFamily]
    have e3 : ∀ x y, f x y (chord 0 2) = -x - y := fun x y => by simp [f, freeFamily]
    have h5 (x y : FreeAlgebra R (Fin 2)) : eval (freeSeriesEquiv R (Fin 2) Φ) x y *
        eval (freeSeriesEquiv R (Fin 2) Φ) y x = 1 := by
      have := congrArg (PowerSeries.map (f x y).toRingHom) h1
      simpa only [map_mul, Associator.map_eval, map_one, e1, e2] using this
    refine ⟨?_, ?_, h0, h5 _ _⟩
    · set A := FreeAlgebra.ι R (0 : Fin 2)
      set B := FreeAlgebra.ι R (1 : Fin 2)
      have h6 := congrArg (PowerSeries.map (f (-A - B) B).toRingHom) h4
      simp only [map_mul, Associator.map_eval, map_add, PowerSeries.map_halfExp, e1, e2, e3,
        show -(-A - B) - B = A by abel, show -A - B + A = -B by abel] at h6
      rw [Associator.expSeries_half, Associator.expSeries_half, Associator.expSeries_half, ← h6]
      simp only [mul_assoc]
      rw [← mul_assoc (eval _ (-A - B) B), h5, one_mul, ← mul_assoc (halfExp R (-B)),
        PowerSeries.halfExp_neg_mul, one_mul, h5]
    · have e (i j : Fin 4) (h : i ≠ j) : (ChordDiagram.horizontalEquiv R 4).toAlgHom (chord i j) =
          HorizontalAlgebra.chord R i j h := ChordDiagram.horizontalEquiv_chord R h
      have h6 := congrArg (PowerSeries.map (ChordDiagram.horizontalEquiv R 4).toAlgHom.toRingHom) h3
      simp only [map_mul, Associator.map_eval, map_add, e 0 1 (by decide), e 0 2 (by decide),
        e 1 2 (by decide), e 1 3 (by decide), e 2 3 (by decide)] at h6
      exact h6.symm
  · have hc {x : Canon.HorizontalChordAlgebra R 3} (i j k : Fin 3) (hik : i ≠ k) (hjk : j ≠ k)
        (hx : x = chord i j + (chord i k + chord j k)) : Commute x (chord i j) :=
      hx ▸ (Commute.refl _).add_left (Canon.commute_chord_add hik hjk).symm
    refine ⟨h.groupLike, h.eval_swap_mul _ _, h.eval_swap_mul _ _,
      h.eval_pentagon chord Canon.chord_comm
        (fun i j l _ hil hjl => (Canon.commute_chord_add hil hjl).eq)
        fun i j l m _ _ hil him hjl hjm => (Canon.commute_chord hil him hjl hjm).eq,
      h.eval_hexagon _ _ _ (hc 0 1 2 (by decide) (by decide) (by abel))
        (hc 1 2 0 (by decide) (by decide) ?_) (hc 0 2 1 (by decide) (by decide) ?_)⟩
    · rw [Canon.chord_comm 1 0, Canon.chord_comm 2 0]
      abel
    · rw [Canon.chord_comm 2 1]
      abel

end Published2.Links.HorizontalChord
