/-
Two diagrams whose chains differ by a power of `q` only.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CurlZip
import Canon.Lemmas.LinkPoly.FoamEvaluation.EulerSpecialChain
import Canon.Lemmas.LinkPoly.FoamEvaluation.ResolutionValues

/-!
# Circles of colours `1` and `2` for `gl_2`

Two circles of colours `1` and `2` that cross twice have, for `gl_2`, one resolution with a
value that is not zero.  So their chains are free of rank `2` and live in homological degree `0`;
linking the circles lowers their powers of `q` by `2`.

* `GlFoam.PairShift.hasHomogeneousBasis`: the bases.
* `GlFoam.PairShift.chainRank_eq`: the ranks.
-/

namespace GlFoam.PairShift

set_option maxSynthPendingDepth 3

open Witness DrawnDiagram ResolutionValues LaurentPolynomial

/-- The resolutions of the circles have homogeneous bases. -/
theorem hasHomogeneousBasis (l : Bool) (r : (twoCircles l 1 2 one_pos two_pos).State) :
    HasHomogeneousBasis 2 ((twoCircles l 1 2 one_pos two_pos).resolution r) :=
  ((twoCircles l 1 2 one_pos two_pos).hasDualFamilies_resolution_of_moves 2
    (isTraceInvariant_hasDualFamilies 2) (Brick.brickMoves_hasDualFamilies 2) r).hasHomogeneousBasis

/-- A resolution with a rung at one of the crossings has an upright thicker than `2`. -/
theorem moyEvaluation_eq_zero (l : Bool) (r : (twoCircles l 1 2 one_pos two_pos).State)
    (c : Fin 2) (hc : (r c : ℕ) = 1) :
    ((twoCircles l 1 2 one_pos two_pos).resolution r).moyEvaluation 2 = 0 := by
  classical
  have h3 : (twoCircles l 1 2 one_pos two_pos).pieceThickness r (.inr (c, 2)) = 3 := by
    rw [pair_thickness]
    fin_cases c <;> simp at hc <;> simp [pairThickness, ladderLabel, hc]
  obtain ⟨e, he⟩ := (twoCircles l 1 2 one_pos two_pos).exists_pieceAt (r := r)
    (x := .inr (c, 2)) (by rw [h3]; decide)
  refine Finset.sum_eq_zero fun γ hγ => absurd ((Finset.mem_filter.1 hγ).2.1 e) ?_
  have h := (γ e).card_le_univ
  rw [Fintype.card_fin] at h
  show (γ e).card ≠ (twoCircles l 1 2 one_pos two_pos).pieceThickness r
    ((twoCircles l 1 2 one_pos two_pos).pieceAt r e)
  rw [he, h3]
  omega

/-- The chains have the rank `q + q⁻¹` in degree `0`, times `q⁻²` if the circles are linked. -/
theorem chainRank_eq (l : Bool) (i : ℤ) : (twoCircles l 1 2 one_pos two_pos).chainRank 2 i =
    if i = 0 then T (if l then -2 else 0) * ([-1, 1].map T).sum else 0 := by
  classical
  let D := twoCircles l 1 2 one_pos two_pos
  have hlt : ∀ (r : D.State) (c : Fin 2), (r c : ℕ) = 0 ∨ (r c : ℕ) = 1 := fun r c => by
    have hm : min (D.leftColour c) (D.rightColour c) + 1 = 2 := by
      rw [(pair_colours c).1, (pair_colours c).2]
      fin_cases c <;> rfl
    have h := (r c).isLt
    omega
  let r₀ : D.State := fun _ => 0
  have hd : D.stateDegree r₀ = 0 := by simp [stateDegree, r₀]
  have hs : D.stateShift 2 r₀ = if l then -2 else 0 := by
    cases l <;> simp [D, r₀, stateShift, baseShift, crossingSign, pair_positive, pair_colours,
      Fin.sum_univ_two]
  have hz : ∀ r : D.State, r ≠ r₀ → (D.resolution r).moyEvaluation 2 = 0 := fun r hr => by
    obtain ⟨c, hc⟩ := Function.ne_iff.1 hr
    exact moyEvaluation_eq_zero l r c ((hlt r c).resolve_left fun h => hc (Fin.ext h))
  unfold chainRank
  by_cases hi : i = 0
  · subst hi
    rw [if_pos rfl]
    rw [Finset.sum_eq_single (⟨r₀, hd⟩ : {r : D.State // D.stateDegree r = 0})
      (fun r _ hr => by rw [hz r.1 fun h => hr (Subtype.ext h), mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), hs,
      pair_mixed r₀ (funext fun c => by fin_cases c <;> rfl)]
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [hz r.1 fun h => hi (r.2.symm.trans (by rw [h, hd])), mul_zero]

/-- Linking changes the rank. -/
theorem rank_ne : T (0 : ℤ) * ([-1, 1].map T).sum ≠
    (T (-2) * ([-1, 1].map T).sum : LaurentPolynomial ℤ) := by
  intro h
  have h' := congrArg
    (LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 (2 : ℚ) two_ne_zero)) h
  simp [LaurentPolynomial.eval₂_T] at h'
  norm_num at h'

/-- Outside the degree `0` a basis of homogeneous chains is empty. -/
theorem eq_zero_of_ne {l : Bool} {i : ℤ} (hi : i ≠ 0) {n : ℕ} (deg : Fin n → ℤ)
    (h : (twoCircles l 1 2 one_pos two_pos).chainRank 2 i = ∑ a, T (deg a)) : n = 0 := by
  rw [chainRank_eq, if_neg hi] at h
  have h' := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  simp [LaurentPolynomial.eval₂_T] at h'
  exact_mod_cast h'.symm

/-- In the degree `0` it has two elements. -/
theorem eq_two_of_zero {l : Bool} {n : ℕ} (deg : Fin n → ℤ)
    (h : (twoCircles l 1 2 one_pos two_pos).chainRank 2 0 = ∑ a, T (deg a)) : n = 2 := by
  rw [chainRank_eq, if_pos rfl] at h
  have h' := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)) h
  simp [LaurentPolynomial.eval₂_T] at h'
  exact_mod_cast h'.symm

/-- The chains away from the degree `0` are zero. -/
theorem subsingleton_chain (l : Bool) {i : ℤ} (hi : i ≠ 0) :
    Subsingleton (∀ r : {r : (twoCircles l 1 2 one_pos two_pos).State //
      (twoCircles l 1 2 one_pos two_pos).stateDegree r = i},
        StateSpace 2 ℚ ((twoCircles l 1 2 one_pos two_pos).resolution r.1)) := by
  obtain ⟨n, b, deg, -, -, h⟩ :=
    (twoCircles l 1 2 one_pos two_pos).exists_chain_homogeneousBasis 2 (hasHomogeneousBasis l) i
  obtain rfl := eq_zero_of_ne hi deg h
  exact b.repr.toEquiv.subsingleton

end GlFoam.PairShift
