/-
Lifting a brick by the number of pigments keeps dual families and integral splittings.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickStepWeights
import Canon.Lemmas.LinkPoly.FoamEvaluation.UnimodularRelation

/-!
# Lifts, dual families and integral splittings

The step of `N` units at a low brick moves every pigment, so each family goes to one family, no
pair of pigments changes, and the foams both ways have degree zero.

* `GlFoam.Brick.exists_matchesColourings_web_lift`: the foams of a lift match the colourings.
* `GlFoam.Brick.hasDualFamilies_web_lift`, `GlFoam.Brick.hasIntegralSplitting_web_lift`: the webs
  before and after have dual families, and integral splittings, together.
-/

namespace GlFoam

namespace Brick

open Finsupp (single)
open FoamBetween

variable {N : ℕ} {H K : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- In a step of `N` units every pigment moves, and so no pair of pigments changes. -/
theorem stepEuler_eq_zero_of_card {b a : Fin N → ℤ × ℤ →₀ ℤ}
    (h : (Finset.univ.filter fun x => a x p ≠ b x p).card = N) (i j : Fin N) :
    stepEuler p b a i j = 0 := by
  have h' := Finset.eq_univ_of_card _ (h.trans (Fintype.card_fin N).symm)
  simp only [Finset.eq_univ_iff_forall, Finset.mem_filter, Finset.mem_univ, true_and] at h'
  rw [stepEuler, if_pos ⟨fun e => absurd e (h' i), fun e => absurd e (h' j)⟩]

/-- The weight of a step with decoration one is invertible between fillable families. -/
theorem isSpecialUnit_of_weight {H' : ℤ × ℤ →₀ ℤ} (W : FoamBetween (web H) (web H'))
    {b : HeightFamily H N} {a : HeightFamily H' N} {q : MvPolynomial (Fin N) ℤ} {w : RatFunInt N}
    (hw : colourMatrix N W (familyColouring H b.1) (familyColouring H' a.1) =
      algebraMap (MvPolynomial (Fin N) ℤ) (RatFunInt N) q * w) (hq : q = 1)
    (hsq : w ^ 2 * webSquare (Γ := web H) (familyColouring H b.1) =
      stepSquare p b.1 a.1 * webSquare (Γ := web H') (familyColouring H' a.1))
    (hb : IsFillable (Γ := web H) (familyColouring H b.1))
    (ha : IsFillable (Γ := web H') (familyColouring H' a.1)) (L : Type) [Field L]
    (h : MvPolynomial (Fin N) ℤ →+* L)
    (hX : Function.Injective fun i : Fin N => h (MvPolynomial.X i)) :
    IsSpecialUnit h (colourMatrix N W (familyColouring H b.1) (familyColouring H' a.1)) := by
  have hm := colourMatrix_mem_specialisable hX W (familyColouring H b.1)
    (familyColouring H' a.1)
  rw [hw, hq, map_one, one_mul] at hm ⊢
  exact IsSpecialUnit.of_sq hm (isSpecialUnit_webSquare hX hb)
    (isSpecialUnit_stepSquare hX _ _ _) (isSpecialUnit_webSquare hX ha) hsq

/-- The foam that lowers by `N` the height `K` to `H`, and what is needed of it. -/
theorem exists_foam_lower (hN : 0 < N) (e : K + single p (-(N : ℤ)) = H) :
    ∃ g : FoamBetween (web K) (web H), g.toDecoratedFoam.IsHomogeneous ∧
      ∀ (b : HeightFamily K N) (a : HeightFamily H N),
        (IsStep p a.1 b.1 → (∃ c : Colouring N g.toFoam,
            g.bottomPigments c = familyColouring K b.1 ∧ g.topPigments c = familyColouring H a.1) ∧
          (IsFillable (Γ := web K) (familyColouring K b.1) →
            IsFillable (Γ := web H) (familyColouring H a.1) →
              g.toDecoratedFoam.degree N = 0 ∧
                ∀ (L : Type) [Field L] (h : MvPolynomial (Fin N) ℤ →+* L),
                  (Function.Injective fun i : Fin N => h (MvPolynomial.X i)) → IsSpecialUnit h
                    (colourMatrix N g (familyColouring K b.1) (familyColouring H a.1)))) ∧
        (¬ IsStep p a.1 b.1 →
          colourMatrix N g (familyColouring K b.1) (familyColouring H a.1) = 0) := by
  subst e
  refine ⟨brickLower K p hN 1,
    (isHomogeneous_brick hN 1 (MvPolynomial.isHomogeneous_one _ _)).2, fun b a => ⟨fun hs =>
    ⟨exists_colouring_brickLower hN 1 b a hs, fun hf hf' => ?_⟩,
    colourMatrix_brickLower_eq_zero hN 1 b a⟩⟩
  have hcard := card_moved_lower b a hs
  constructor
  · rw [degree_brickLower hN 1 b a hs hf hf']
    simp [stepEuler_eq_zero_of_card hcard]
  · obtain ⟨w, hw, hsq, -⟩ := exists_weight_brickLower hN 1 b a hs
    exact isSpecialUnit_of_weight _ hw (by rw [stepNumerator, dif_pos hcard]; simp) (hsq hf) hf hf'

/-- The foams of a lift match the colourings. -/
theorem exists_matchesColourings_web_lift (hN : 0 < N) (hb : IsBounded N H) (hp : IsLow H p) :
    ∃ f g s e, MatchesColourings (N := N) (Γ := web H) (Γ' := web (H + single p (N : ℤ))) f g s
      e := by
  obtain ⟨g, hgh, hg⟩ := exists_foam_lower (H := H) (K := H + single p (N : ℤ)) (p := p) hN
    (by rw [add_assoc, ← Finsupp.single_add, add_neg_cancel, Finsupp.single_zero, add_zero])
  set L := liftEquiv hp hb
  have hstep : ∀ b, IsStep p b.1 (L b).1 := fun b x => by
    refine ⟨fun q hq => ?_, Or.inr ?_⟩
    · simp [L, liftEquiv, hq]
    · simp [L, liftEquiv]
  set e := (colouringEquiv H N).symm.trans (L.trans (colouringEquiv (H + single p (N : ℤ)) N))
  have he : ∀ b, e (colouringEquiv H N b) = colouringEquiv _ N (L b) := fun b =>
    congrArg (fun b => colouringEquiv _ N (L b)) ((colouringEquiv H N).symm_apply_apply b)
  have huniq : ∀ b a, IsStep p b.1 a.1 → a = L b := fun b a hs => by
    have hcard := Finset.eq_univ_of_card _
      ((card_moved_raise b a hs).trans (Fintype.card_fin N).symm)
    simp only [Finset.eq_univ_iff_forall, Finset.mem_filter, Finset.mem_univ, true_and] at hcard
    refine Subtype.ext (funext fun x => ?_)
    rw [isStep_iff.1.1 hs x, if_pos (hcard x)]
    rfl
  refine ⟨brickRaise H p hN 1, g, 0, e, by rw [moyEvaluation_web_lift hp hb]; simp,
    (isHomogeneous_brick hN 1 (MvPolynomial.isHomogeneous_one _ _)).1, hgh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro γ
  all_goals obtain ⟨b, rfl⟩ := (colouringEquiv H N).surjective γ
  all_goals erw [he b]
  · intro hf hf'
    refine ⟨?_, by simpa using (((hg (L b) b).1 (hstep b)).2 hf' hf).1⟩
    rw [degree_brickRaise hN 1 b (L b) (hstep b) hf hf']
    simp [stepEuler_eq_zero_of_card (card_moved_raise b (L b) (hstep b))]
  · exact exists_colouring_brickRaise hN 1 b (L b) (hstep b)
  · exact ((hg (L b) b).1 (hstep b)).1
  · intro γ' hne
    obtain ⟨a, rfl⟩ := (colouringEquiv _ N).surjective γ'
    exact colourMatrix_brickRaise_eq_zero hN 1 b a fun hs =>
      hne (congrArg _ (huniq b a hs))
  · intro γ' hne
    obtain ⟨a, rfl⟩ := (colouringEquiv _ N).surjective γ'
    exact (hg a b).2 fun hs => hne (congrArg _ (huniq b a hs))
  · intro hf hf' F _ h hX
    refine ⟨?_, (((hg (L b) b).1 (hstep b)).2 hf' hf).2 F h hX⟩
    obtain ⟨w, hw, hsq, -⟩ := exists_weight_brickRaise hN 1 b (L b) (hstep b)
    exact isSpecialUnit_of_weight _ hw
      (by rw [stepNumerator, dif_pos (card_moved_raise b (L b) (hstep b))]; simp) (hsq hf) hf hf' F
      h hX

/-- **Lifts.**  Lifting a low brick by `N` keeps the property of having dual families. -/
theorem hasDualFamilies_web_lift (hb : IsBounded N H) (hp : IsLow H p) :
    HasDualFamilies N (web H) ↔ HasDualFamilies N (web (H + single p (N : ℤ))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨f, g, s, e, h⟩ := exists_matchesColourings_web_lift hN hb hp
  exact h.hasDualFamilies_iff

/-- Lifting a low brick by `N` keeps the property of having an integral splitting. -/
theorem hasIntegralSplitting_web_lift (hb : IsBounded N H) (hp : IsLow H p) :
    HasIntegralSplitting N (web H) ↔ HasIntegralSplitting N (web (H + single p (N : ℤ))) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  obtain ⟨f, g, s, e, h⟩ := exists_matchesColourings_web_lift hN hb hp
  exact h.hasIntegralSplitting_iff

end Brick

end GlFoam
