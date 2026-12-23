/-
Lemmas only: the shift of a crossed cup depends on the colour alone.
-/
import Canon.Lemmas.FloerLinks.Webster.BoxCrossingPosition
import Canon.Lemmas.FloerLinks.Webster.Moves.CrossedCaps

/-!
# The shift of a crossed cup and the orientation

A crossing between the two ends of a cup and of a cap is evaluated in two ways: the crossed cup
leaves the circle of the exchanged ends, the crossed cap the circle of the ends, and each the
shift of a reversed cup, of one and of the other orientation.  As the values of the two circles
differ by no shift, the shift of a crossed cup depends on the colour alone (Webster,
Proposition 7.11).

## Main definitions

* `FloerLinks.Webster.HasRigidCircles`: the two circles of a pair differ by no shift but zero.

## Main results

* `FloerLinks.Webster.exists_hasReversedFirstCups_of_oriented`
-/

universe u v

open CategoryTheory

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster KLR QuantumGroup

variable {I : Type u} [Fintype I] [DecidableEq I]

variable (C : CartanDatum I) (k : Type v) [Field k] (Q : I → I → MvPolynomial (Fin 2) k)
  [Fact (IsParameterPolynomials C Q)] (w : List I) (D : ℕ) [NeZero D]

/-- If the circle of a pair is, up to a shift, the circle of the exchanged pair, the shift is
zero. -/
abbrev HasRigidCircles : Prop :=
  ∀ (r : Fin (0 + 2) → (I → ℕ) × Bool) (i : Fin (0 + 2 - 1)) (j : Fin (0 + 1)) (h h')
    (e : r ∘ gapSkip j = (r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j) Φ Φ' (x y : ℤ),
    IsDiagramFunctor C D Q w (.cup r j h (.cap r j h (.nil _))) Φ →
      IsDiagramFunctor C D Q w
        (.cup (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.cap (r ∘ ⇑(crossingPerm i)⁻¹) j h' (.nil _))) Φ' →
        Nonempty (Φ ⋙ castFunctor (congrArg (labels C w) e) ≅
          castFunctor (congrArg (labels C w) e) ⋙ Φ' ⋙
            shiftAll C Q D (labels C w ((r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip j)) x y) →
          x = 0 ∧ y = 0

variable {C k Q w D} (hfun : HasDiagramFunctors C k Q w D)

include hfun in
/-- With rigid circles the oriented shifts of a crossed cup and of a crossed cap of the same ends
agree. -/
theorem eq_of_hasRigidCircles (hcirc : HasRigidCircles C k Q w D)
    {a a' t t' : (I → ℕ) × Bool → ℤ} (hcup : HasOrientedReversedCups C k Q w D a t)
    (hcap : HasOrientedCrossedCaps C k Q w D a' t') (x : (I → ℕ) × Bool) :
    a x = a' x ∧ t x = t' x := by
  let i : Fin (0 + 2 - 1) := ⟨0, by omega⟩
  let r : Fin (0 + 2) → (I → ℕ) × Bool := ![x, (x.1, !x.2)]
  have h : r (Fin.succ (0 : Fin (0 + 1))) =
      ((r (Fin.castSucc 0)).1, !(r (Fin.castSucc 0)).2) := rfl
  have hlo : (r ∘ ⇑(crossingPerm i)⁻¹) (Fin.castSucc (0 : Fin (0 + 1))) = (x.1, !x.2) :=
    swapped_apply_of_eq_lo r i _ rfl
  have hhi : (r ∘ ⇑(crossingPerm i)⁻¹) (Fin.succ (0 : Fin (0 + 1))) = x :=
    swapped_apply_of_eq_hi r i _ rfl
  have h' : (r ∘ ⇑(crossingPerm i)⁻¹) (Fin.succ 0) =
      (((r ∘ ⇑(crossingPerm i)⁻¹) (Fin.castSucc 0)).1,
        !((r ∘ ⇑(crossingPerm i)⁻¹) (Fin.castSucc 0)).2) := by
    rw [hlo, hhi]
    simp
  have e := (swapped_comp_gapSkip r i 0 rfl).symm
  have hu := cupMor_crossMor_of_oriented hfun r 0 i rfl h h' hcup
  have ha := crossMor_capMor_of_oriented hfun r 0 i rfl h h' hcap
  rw [show r (Fin.castSucc 0) = x from rfl] at hu ha
  have key : cupMor hfun r 0 h ≫ capMor hfun r 0 h ≫
        shiftMor C Q w D (r ∘ gapSkip 0) (a' x) (t' x) ≫ eqToHom (congrArg (rowObj C Q w D) e) =
      eqToHom (congrArg (rowObj C Q w D) e) ≫ cupMor hfun _ 0 h' ≫ capMor hfun _ 0 h' ≫
        shiftMor C Q w D ((r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip 0) (a x) (t x) := by
    rw [shiftMor_capMor, ← reassoc_of% hu, ha]
  have circle : (cupMor hfun r 0 h ≫ capMor hfun r 0 h) ≫
        eqToHom (congrArg (rowObj C Q w D) e) =
      eqToHom (congrArg (rowObj C Q w D) e) ≫ (cupMor hfun _ 0 h' ≫ capMor hfun _ 0 h') ≫
        shiftMor C Q w D ((r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip 0) (a x + -a' x) (t x + -t' x) := by
    have hS : shiftMor C Q w D ((r ∘ ⇑(crossingPerm i)⁻¹) ∘ gapSkip 0) (a x) (t x) ≫
          shiftMor C Q w D _ (-a' x) (-t' x) =
        shiftMor C Q w D _ (a x + -a' x) (t x + -t' x) :=
      classOf_shiftAll_comp C Q D _ _ _ _
    rw [← hS]
    simp only [Category.assoc]
    rw [← reassoc_of% key, shiftMor_eqToHom e,
      reassoc_of% (shiftMor_neg (C := C) (Q := Q) (w := w) (D := D) (r ∘ gapSkip 0) _ _).1]
  have hz := hcirc r i 0 h h' e _ _ (a x + -a' x) (t x + -t' x)
    (hfun (.cup r 0 h (.cap r 0 h (.nil _)))).1.choose_spec
    (hfun (.cup _ 0 h' (.cap _ 0 h' (.nil _)))).1.choose_spec (classOf_eq_iff.1 ?_)
  · exact ⟨by omega, by omega⟩
  rw [← classOf_comp, ← classOf_comp, ← classOf_comp, classOf_castFunctor,
    diagramMor_eq hfun (hfun _).1.choose_spec, diagramMor_eq hfun (hfun _).1.choose_spec,
    diagramMor_cup, diagramMor_cap, diagramMor_nil, diagramMor_cup, diagramMor_cap,
    diagramMor_nil, Category.comp_id, Category.comp_id]
  exact circle

variable
  (hres : ∀ {l : ℕ} (ls : Fin l → I → ℕ) (ν : Multiset I), HasUpperResolutions C Q D ls ν)
  (hbraid : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool) (i j : Fin (n - 1)), (j : ℕ) = i + 1 →
    FunctorsAgree C Q w D (.positive r i (.positive _ j (.positive _ i (.nil _))))
      (.positive r j (.positive _ i (.positive _ j (.nil _)))))
  (hslide : ∀ {n : ℕ} (r : Fin (n + 2) → (I → ℕ) × Bool) (j j' : Fin (n + 1))
    (i₁ i₂ : Fin (n + 2 - 1)), (i₁ : ℕ) = j + 1 → (i₂ : ℕ) = j → (j' : ℕ) = j + 1 → ∀ h h',
    FunctorsAgree C Q w D (.cup r j h (.positive r i₁ (.positive _ i₂ (.nil _))))
      (.cup ((r ∘ ⇑(crossingPerm i₁)⁻¹) ∘ ⇑(crossingPerm i₂)⁻¹) j' h' (.nil _)))
  (hzig : HasLeftZigzags C k Q w D) (hcapSlide : HasRightCapSlides C k Q w D)
  (hcupSlide : HasLeftCupSlides C k Q w D) (hpass : HasCrossingCapMoves C k Q w D)
  (hcaps : HasCapCapMoves C k Q w D) (hcirc : HasRigidCircles C k Q w D)

include hfun hres hbraid hslide hzig hcapSlide hcupSlide hpass hcaps hcirc in
/-- **With rigid circles the shift of a crossed cup depends on the colour alone.** -/
theorem exists_hasReversedFirstCups_of_oriented {A T : (I → ℕ) × Bool → ℤ}
    (h0 : HasOrientedReversedFirstCups C k Q w D A T) :
    ∃ a t : (I → ℕ) → ℤ, HasReversedFirstCups C k Q w D a t := by
  have hrev : HasOrientedReversedCups C k Q w D A T :=
    hasReversedCups_of_first hfun hres hbraid hslide h0
  have hsym := eq_of_hasRigidCircles hfun hcirc (a := A) (t := T)
    (a' := fun x => A (x.1, !x.2)) (t' := fun x => T (x.1, !x.2)) hrev
    (hasCrossedCaps_of_reversedCups hfun hzig hcapSlide hcupSlide hpass hcaps hrev)
  have hb : ∀ x, A x = A (x.1, true) ∧ T x = T (x.1, true) := by
    rintro ⟨c, b⟩
    cases b
    · exact hsym (c, false)
    · exact ⟨rfl, rfl⟩
  refine ⟨fun c => A (c, true), fun c => T (c, true), ?_⟩
  intro n r i j hi hj h h' e Φ Φ' hΦ hΦ'
  obtain ⟨h1, h2⟩ := hb (r j.castSucc)
  beta_reduce
  rw [← h1, ← h2]
  exact h0 r i j hi hj h h' e Φ Φ' hΦ hΦ'

end FloerLinks.Webster

end
