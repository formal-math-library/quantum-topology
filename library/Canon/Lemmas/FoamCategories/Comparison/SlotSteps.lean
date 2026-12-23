/-
The product of a map at one piece and identifications at the others as a step between states.
-/
import Canon.Lemmas.FoamCategories.Comparison.GluedMaps
import Canon.Lemmas.FoamCategories.Comparison.StateSplits

/-!
# A step at one piece

Between two tuples of terms that agree away from one place, the step of split factors changes the
member of the basis at that place by `δ` there, with the sign of the degrees of the places before.
The product of a map at one glued piece and identifications at the others does the same with the
expansion of the map, so it is the step up to that sign.

* `FoamCat.ColouredKR.splitStep_single`: a step on the basis.
* `FoamCat.ColouredKR.eq_smul_splitStep`: **a map of this form is a multiple of the step**.
* `FoamCat.IsGluing.reduce_tensor_slot`: **a product of maps at one piece**, ends at zero.
-/

noncomputable section

namespace FoamCat

open MvPolynomial

namespace ColouredKR

variable {k σ : Type} [CommRing k] {wt : σ → ℤ} {m : ℕ} {F : Fin m → Factor k σ}
  {S : Fin m → Type} {P : ∀ l, StateSplit (F l) (S l)} {s s' : ∀ l, S l} {i : Fin m}

/-- **A step on the basis**: `δ` at the changed place, identifications at the others, and the
sign of the degrees before it. -/
theorem splitStep_single (hG : ∀ l, (F l).IsDeltaGraded wt)
    (hi : (P i).degree (s' i) = (P i).degree (s i) + 1)
    (e : ∀ l, (splitTerms P s l).Gen → (splitTerms P s' l).Gen)
    (he : ∀ l ≠ i, ∀ u,
      (((P l).equiv (s' l)).symm (e l u)).1 = (((P l).equiv (s l)).symm u).1)
    (a : (splitTerms P s i).Gen → (splitTerms P s' i).Gen →₀ MvPolynomial σ k)
    (ha : ∀ u u', a u u' =
      (F i).δ (((P i).equiv (s i)).symm u).1 (((P i).equiv (s' i)).symm u').1)
    (g : ∀ l, (splitTerms P s l).Gen) :
    splitStep P s s' (Finsupp.single g 1) =
      ((∑ l ∈ Finset.univ.filter (· < i), (P l).degree (s l)).negOnePow : ℤ) •
        (a (g i)).mapDomain (Function.update (fun l => e l (g l)) i) := by
  classical
  refine Finsupp.ext fun g' => ?_
  rw [splitStep_single_apply_of_step hG hi, Finsupp.smul_apply]
  have hiff : (∀ l ≠ i, splitGen P s' g' l = splitGen P s g l) ↔
      Function.update (fun l => e l (g l)) i (g' i) = g' := by
    constructor
    · refine fun h => funext fun l => ?_
      rcases eq_or_ne l i with rfl | hl
      · rw [Function.update_self]
      · rw [Function.update_of_ne hl]
        exact ((P l).equiv (s' l)).symm.injective (Subtype.ext ((he l hl _).trans (h l hl).symm))
    · intro h l hl
      have := congrFun h l
      rw [Function.update_of_ne hl] at this
      exact (congrArg (fun u => (((P l).equiv (s' l)).symm u).1) this.symm).trans (he l hl _)
  by_cases h : ∀ l ≠ i, splitGen P s' g' l = splitGen P s g l
  · rw [if_pos h]
    refine congrArg _ (Eq.trans ?_ (congrArg _ (hiff.1 h)))
    rw [Finsupp.mapDomain_apply (Function.update_injective _ i), ha]
    rfl
  · rw [if_neg h, Finsupp.mapDomain_of_notMem_range, smul_zero]
    rintro ⟨u, rfl⟩
    exact h (hiff.2 (by simp))

/-- **A map that is a multiple of this on the basis is that multiple of the step**, up to its
sign. -/
theorem eq_smul_splitStep (hG : ∀ l, (F l).IsDeltaGraded wt)
    (hi : (P i).degree (s' i) = (P i).degree (s i) + 1)
    (e : ∀ l, (splitTerms P s l).Gen → (splitTerms P s' l).Gen)
    (he : ∀ l ≠ i, ∀ u,
      (((P l).equiv (s' l)).symm (e l u)).1 = (((P l).equiv (s l)).symm u).1)
    (a : (splitTerms P s i).Gen → (splitTerms P s' i).Gen →₀ MvPolynomial σ k)
    (ha : ∀ u u', a u u' =
      (F i).δ (((P i).equiv (s i)).symm u).1 (((P i).equiv (s' i)).symm u').1)
    (c : k) (L : Total (splitTerms P s) →ₗ[MvPolynomial σ k] Total (splitTerms P s'))
    (hL : ∀ g, L (Finsupp.single g 1) =
      c • (a (g i)).mapDomain (Function.update (fun l => e l (g l)) i)) :
    L = (c * ((∑ l ∈ Finset.univ.filter (· < i), (P l).degree (s l)).negOnePow : ℤ)) •
      splitStep P s s' := by
  refine Finsupp.lhom_ext fun g p => ?_
  rw [show Finsupp.single g p = p • Finsupp.single g (1 : MvPolynomial σ k) by simp, map_smul,
    map_smul, hL, LinearMap.smul_apply, splitStep_single hG hi e he a ha,
    ← Int.cast_smul_eq_zsmul k, smul_smul, mul_assoc, ← Int.cast_mul, ← Units.val_mul,
    Int.units_mul_self, Units.val_one, Int.cast_one, mul_one]

end ColouredKR

namespace IsGluing

variable {E I : Type} {colE : E → ℕ} {colI : I → ℕ} {m : ℕ} {B : Fin m → Type}
  {col : ∀ i, B i → ℕ} {W W' : ∀ i, MarkedWeb (B i) (col i)} {φ : ∀ i, B i → E ⊕ I}
  (h' : IsGluing colE colI W' φ) [Fintype I] {k : Type} [CommRing k]

/-- **A product of a map at one piece and identifications at the others**, with the ends at
zero, on the basis. -/
theorem reduce_tensor_slot (f : ∀ l, (W l).Space k →ₗ[k] (W' l).Space k) {i : Fin m}
    (e : ∀ l, Finset (Fin (W l).numRows) × ((W l).InnerVar →₀ ℕ) →
      Finset (Fin (W' l).numRows) × ((W' l).InnerVar →₀ ℕ))
    (he : ∀ l ≠ i, ∀ u, f l (ColouredKR.basisElement k (W l) u) =
      ColouredKR.basisElement k (W' l) (e l u))
    (c : k) (χ : (W i).Space k →ₗ[k] (W' i).Space k) (hχ : f i = c • χ) (g : Gens W) :
    h'.reduce k (h'.tensor k fun l => f l (ColouredKR.basisElement k (W l) (g l))) =
      c • Finsupp.mapRange (killEnds k colE colI) (map_zero _)
        ((ColouredKR.expand (W' i) (φ i) (h'.colour_eq i)
          (χ (ColouredKR.basisElement k (W i) (g i)))).mapDomain
            (Function.update (fun l => e l (g l)) i)) := by
  classical
  rw [← h'.reduce_tensor_update, ← map_smul, ← MultilinearMap.map_update_smul]
  refine congrArg _ (congrArg _ (funext fun l => ?_))
  rcases eq_or_ne l i with rfl | hl
  · rw [Function.update_self, hχ, LinearMap.smul_apply]
  · rw [Function.update_of_ne hl, he l hl]

end IsGluing

end FoamCat

end
