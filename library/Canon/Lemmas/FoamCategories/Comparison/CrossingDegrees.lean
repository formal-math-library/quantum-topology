/-
The degrees of the maps between neighbouring webs of a crossing.
-/
import Canon.Lemmas.FoamCategories.Comparison.StepMatch

/-!
# The degrees of a step of a crossing

Below the weight of a step every map of rings between neighbouring webs of a crossing has all its
values in the rows: at the colourings the values are divisible by too many differences of pigments,
with no value left to give.  So the morphisms of a step that are not null-homotopic, and the
non-zero graded maps of the modules of the two webs, have degree at least `1`, and two of them in
opposite directions whose degrees sum to `2` have degree `1` each.

## Main results

* `FoamCat.IsRowMap.mem_rows_of_up_of_lt`, `FoamCat.IsRowMap.mem_rows_of_down_of_lt`: below the
  weight of a step there is nothing.
* `FoamCat.one_le_degree_of_ne_zero`: **the degree of a map of the modules of a step**.
-/

open MvPolynomial PresentedBicategory

noncomputable section

namespace FoamCat

open SymModel

variable {k : Type} [Field k] [CharZero k] {a b N : ℕ} {t t' : CrossingState a b}

/-- **Below the weight of a step upwards there is nothing.** -/
theorem IsRowMap.mem_rows_of_up_of_lt (hstep : (t.1 : ℕ) + 1 = t'.1) {D : ℤ}
    (hD : D < 2 * ((b - t.1 : ℕ) : ℤ))
    {f₀ : MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k}
    (hf : IsRowMap t t' D f₀) :
    ∀ p, f₀ p ∈ Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := by
  refine fun p => mem_span_rowRight_of_colourEval t' fun r C h => ?_
  suffices ∀ m r C, IsCrossingColouring t' r C → b - (C \ leftPigments a b).card = m →
      ∀ p, colourEval k t' r C (f₀ p) = 0 from this _ r C h rfl p
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r C h hm
    refine hf.colourEval_eq_zero h fun r₀ h₀ g hg => ?_
    by_contra h0
    have hb : (t'.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t'.1.isLt
    have hj : (C \ leftPigments a b).card ≤ t.1 :=
      h₀.card_lower ▸ Finset.card_le_card h₀.top_sdiff_subset
    have hdeg := le_weight_of_colourEval_ne_zero h
      (hf.homogeneous _ _ (isWeightedHomogeneous_prod_lowerVar t g))
      (fun C₁ h₁ hc₁ => ih _ (by omega) r C₁ h₁ rfl _) h0
    set p := (t.1 : ℕ) - (C \ leftPigments a b).card with hp
    rw [show (t'.1 : ℕ) - (C \ leftPigments a b).card = p + 1 by omega] at hdeg
    have hsum := sum_index_le hg
    have hmul : (p + 1) * (b - t.1) ≤ (p + 1) * (b - (C \ leftPigments a b).card) :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.succ_mul] at hmul
    have h₁ : ((∑ y, (g y).elim 0 fun i => (i : ℕ) + 1 : ℕ) : ℤ) ≤
        ((p * (b - t.1) : ℕ) : ℤ) := by exact_mod_cast hsum
    have h₂ : ((p * (b - t.1) + (b - t.1) : ℕ) : ℤ) ≤
        (((p + 1) * (b - (C \ leftPigments a b).card) : ℕ) : ℤ) := by exact_mod_cast hmul
    rw [Nat.cast_add] at h₂
    linarith

/-- **Below the weight of a step downwards there is nothing.** -/
theorem IsRowMap.mem_rows_of_down_of_lt (hstep : (t'.1 : ℕ) + 1 = t.1) {D : ℤ}
    (hD : D < -2 * ((b - t.1 : ℕ) : ℤ))
    {f₀ : MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k}
    (hf : IsRowMap t t' D f₀) :
    ∀ p, f₀ p ∈ Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := by
  refine fun p => mem_span_rowRight_of_colourEval t' fun r C h => ?_
  suffices ∀ m r C, IsCrossingColouring t' r C → b - (C \ leftPigments a b).card = m →
      ∀ p, colourEval k t' r C (f₀ p) = 0 from this _ r C h rfl p
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r C h hm
    refine hf.colourEval_eq_zero h fun r₀ _ g hg => ?_
    by_contra h0
    have hb : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
    have hj : (C \ leftPigments a b).card ≤ t'.1 :=
      h.card_lower ▸ Finset.card_le_card h.top_sdiff_subset
    have hdeg := le_weight_of_colourEval_ne_zero h
      (hf.homogeneous _ _ (isWeightedHomogeneous_prod_lowerVar t g))
      (fun C₁ h₁ hc₁ => ih _ (by omega) r C₁ h₁ rfl _) h0
    obtain ⟨p, hp⟩ : ∃ p, (t.1 : ℕ) - (C \ leftPigments a b).card = p + 1 :=
      ⟨(t'.1 : ℕ) - (C \ leftPigments a b).card, by omega⟩
    rw [show (t'.1 : ℕ) - (C \ leftPigments a b).card = p by omega] at hdeg
    have hsum := sum_index_le hg
    rw [hp, Nat.succ_mul] at hsum
    have hmul : p * (b - t.1) ≤ p * (b - (C \ leftPigments a b).card) :=
      Nat.mul_le_mul_left _ (by omega)
    have h₁ : ((∑ y, (g y).elim 0 fun i => (i : ℕ) + 1 : ℕ) : ℤ) ≤
        ((p * (b - t.1) + (b - t.1) : ℕ) : ℤ) := by exact_mod_cast hsum
    have h₂ : ((p * (b - t.1) : ℕ) : ℤ) ≤
        ((p * (b - (C \ leftPigments a b).card) : ℕ) : ℤ) := by exact_mod_cast hmul
    rw [Nat.cast_add] at h₁
    linarith

/-- **A map of rings of a step in a degree below `1` has its values in the rows.** -/
theorem CrossingStep.mem_rows_of_degree_lt_one {positive : Bool} (h : CrossingStep positive t t')
    {e : ℤ} (he : e < 1)
    {f₀ : MvPolynomial (crossingWeb a b t).Var k →ₗ[k] MvPolynomial (crossingWeb a b t').Var k}
    (hf : IsRowMap t t' (e + (crossingWeb a b t).shift - (crossingWeb a b t').shift) f₀) :
    ∀ p, f₀ p ∈ Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := by
  have ht : (t.1 : ℕ) ≤ b := Nat.lt_succ_iff.1 t.1.isLt
  cases positive
  · change (t.1 : ℕ) + 1 = t'.1 at h
    refine hf.mem_rows_of_up_of_lt h ?_
    rw [shift_crossingWeb, shift_crossingWeb, Nat.cast_sub ht, ← h]
    push_cast
    linarith
  · change (t'.1 : ℕ) + 1 = t.1 at h
    refine hf.mem_rows_of_down_of_lt h ?_
    rw [shift_crossingWeb, shift_crossingWeb, Nat.cast_sub ht, ← h]
    push_cast
    linarith

section Modules

variable {w : MvPolynomial (crossingWeb a b t).BoundaryVar k}
  {hexact : Koszul.IsExact ((crossingWeb a b t).rowRight k)}
  {hW : ∑ r, (crossingWeb a b t).rowLeft k N r * (crossingWeb a b t).rowRight k r =
    (crossingWeb a b t).boundaryInclusion k w}
  {hexact' : Koszul.IsExact ((crossingWeb a b t').rowRight k)}
  {hW' : ∑ r, (crossingWeb a b t').rowLeft k N r * (crossingWeb a b t').rowRight k r =
    (crossingWeb a b t').boundaryInclusion k w}

/-- **A non-zero map of the modules of a step has degree at least `1`.** -/
theorem one_le_degree_of_ne_zero {positive : Bool} (h : CrossingStep positive t t')
    (φ : ((crossingWeb a b t).stabilisation N w hexact hW).Quot
      →ₗ[MvPolynomial (crossingWeb a b t).BoundaryVar k]
        ((crossingWeb a b t').stabilisation N w hexact' hW').Quot) (e : ℤ)
    (hφ : ∀ (P : MvPolynomial (crossingWeb a b t).Var k) (j : ℤ),
      IsWeightedHomogeneous MarkedWeb.varDegree P (j - (crossingWeb a b t).shift) →
        ∃ Q : MvPolynomial (crossingWeb a b t').Var k,
          IsWeightedHomogeneous MarkedWeb.varDegree Q (j + e - (crossingWeb a b t').shift) ∧
            φ (Submodule.Quotient.mk
              (show ((crossingWeb a b t).stabilisation N w hexact hW).P from P)) =
              Submodule.Quotient.mk
                (show ((crossingWeb a b t').stabilisation N w hexact' hW').P from Q))
    (h0 : φ ≠ 0) : 1 ≤ e := by
  obtain ⟨f₀, hlin, hdeg, hmk⟩ := MarkedWeb.exists_homogeneous_polyMap φ e hφ
  refine not_lt.1 fun he => h0 (LinearMap.ext fun y => ?_)
  have hI : ∀ p ∈ Ideal.span (Set.range ((crossingWeb a b t).rowRight k)),
      f₀ p ∈ Ideal.span (Set.range ((crossingWeb a b t').rowRight k)) := fun p hp =>
    (Submodule.Quotient.mk_eq_zero _).1 ((hmk p).symm.trans
      ((congrArg φ ((Submodule.Quotient.mk_eq_zero _).2 hp)).trans (map_zero φ)))
  have hrow : IsRowMap t t' (e + (crossingWeb a b t).shift - (crossingWeb a b t').shift) f₀ :=
    ⟨hlin, fun p i hp => by rw [← add_sub_assoc, ← add_assoc]; exact hdeg p i hp, hI⟩
  obtain ⟨p, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact (hmk p).trans ((Submodule.Quotient.mk_eq_zero _).2 (h.mem_rows_of_degree_lt_one he hrow p))

end Modules

end FoamCat

end
