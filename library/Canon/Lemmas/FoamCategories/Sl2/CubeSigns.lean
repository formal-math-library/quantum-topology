/-
Signs on the edge maps of the Khovanov cube that square to zero anticommute.
-/
import Canon.Lemmas.Khovanov.CubeComparison
import Canon.Lemmas.Khovanov.EdgeSigns
import Canon.Lemmas.Khovanov.EdgeMapCommute
import Canon.Lemmas.Khovanov.EdgeWeights

/-!
# Integral cubes of resolutions with signs

A cube of resolutions obtained from foams carries on each edge the multiplication or the
comultiplication of Khovanov up to a sign, and the signs are only known to give a differential.
Over the integers this is enough: the two ways around a square have a common non-zero coefficient,
so the signs anticommute.

## Main results

* `FoamCat.Sl2.sign_antisymm_of_sq_eq_zero`: signs that give a differential anticommute.
-/

namespace FoamCat.Sl2

open KhovanovB Diagram Function

variable {D : PD}

/-- The matrix of the signed sum of the unsigned edge maps of the cube of smoothings. -/
def signedCube (D : PD) (sgn : D.State → D.Crossing → ℤ) (x y : EnhancedState D) : ℤ :=
  ∑ c : D.Crossing, sgn x.state c * edgeIncidence mulCoeff comulCoeff D c x y

/-- If the signed sum of the edge maps of a planar diagram squares to zero, then the two products
of the signs around every square of the cube are opposite. -/
theorem sign_antisymm_of_sq_eq_zero (hD : D.IsPlanar) (sgn : D.State → D.Crossing → ℤ)
    (hsq : ∀ x z, ∑ y, signedCube D sgn x y * signedCube D sgn y z = 0)
    (s : D.State) {c c' : D.Crossing} (hne : c ≠ c') (hc : s c = false) (hc' : s c' = false) :
    sgn s c * sgn (update s c true) c' = -(sgn s c' * sgn (update s c' true) c) := by
  classical
  set s₁ : D.State := update (update s c true) c' true with hs₁
  obtain ⟨ℓ₂, hne₀⟩ := CubeCommutes.exists_sum_edgeEntry_mul_edgeEntry_ne_zero D.circleOf
    (fun c => D.edgeOf (c, 0)) (fun c => D.edgeOf (c, 2)) D.circleOf_surjective
    (isMergeSplit_of_isPlanar hD).mergeOrSplit hc hc' hne s₁ hs₁ (fun _ => false) rfl rfl rfl
  let x : EnhancedState D := ⟨s, fun _ => false⟩
  let z : EnhancedState D := ⟨s₁, ℓ₂⟩
  let T : D.Crossing → D.Crossing → ℤ := fun k k' =>
    ∑ y, edgeIncidence mulCoeff comulCoeff D k x y * edgeIncidence mulCoeff comulCoeff D k' y z
  have hT : T c c' ≠ 0 := by
    intro h0
    apply hne₀
    rw [← h0]
    refine (Fintype.sum_equiv (EnhancedState.equivSigma D) _ _ fun y => ?_).symm
    rw [edgeIncidence_eq_edgeEntry hD, edgeIncidence_eq_edgeEntry hD]
    rfl
  have hsupp : ∀ k k', T k k' ≠ 0 → (k = c ∧ k' = c') ∨ (k = c' ∧ k' = c) := by
    intro k k' hkk
    obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hkk
    obtain ⟨hk, hyk⟩ := state_of_edgeIncidence_ne_zero (left_ne_zero_of_mul hy)
    obtain ⟨hk', hzk⟩ := state_of_edgeIncidence_ne_zero (right_ne_zero_of_mul hy)
    rw [hyk] at hk' hzk
    change s k = false at hk
    change update s k true k' = false at hk'
    change s₁ = update (update s k true) k' true at hzk
    have hkk' : k' ≠ k := fun h => by simp [h] at hk'
    rw [update_of_ne hkk'] at hk'
    have hk1 : k = c ∨ k = c' := by
      have h5 := congrFun hzk k
      simp only [hs₁, update_apply] at h5
      grind
    have hk2 : k' = c ∨ k' = c' := by
      have h5 := congrFun hzk k'
      simp only [hs₁, update_apply] at h5
      grind
    grind
  have hmid : ∀ k k' (y : EnhancedState D),
      sgn x.state k * edgeIncidence mulCoeff comulCoeff D k x y *
          (sgn y.state k' * edgeIncidence mulCoeff comulCoeff D k' y z) =
        sgn s k * sgn (update s k true) k' *
          (edgeIncidence mulCoeff comulCoeff D k x y *
            edgeIncidence mulCoeff comulCoeff D k' y z) := by
    intro k k' y
    by_cases h : edgeIncidence mulCoeff comulCoeff D k x y = 0
    · rw [h]; ring
    · rw [(state_of_edgeIncidence_ne_zero h).2]; ring
  have key : ∑ k, ∑ k', sgn s k * sgn (update s k true) k' * T k k' = 0 := by
    refine Eq.trans ?_ (hsq x z)
    simp only [T, Finset.mul_sum, signedCube, Finset.sum_mul, ← hmid]
    conv_lhs => rw [Finset.sum_comm]
    conv_lhs => enter [2, k']; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hcomm : T c c' = T c' c := sum_edgeIncidence_mul_comm hD hne x z
  have h0 : ∀ k k', ¬((k = c ∧ k' = c') ∨ (k = c' ∧ k' = c)) → T k k' = 0 := fun k k' h =>
    not_not.1 (mt (hsupp k k') h)
  rw [Fintype.sum_eq_add c c' hne, Fintype.sum_eq_single c', Fintype.sum_eq_single c,
    ← hcomm] at key
  · have h7 := (mul_eq_zero.1 ((add_mul (sgn s c * sgn (update s c true) c')
      (sgn s c' * sgn (update s c' true) c) (T c c')).trans key)).resolve_right hT
    linear_combination h7
  · intro k hk
    rw [h0 c' k (by grind), mul_zero]
  · intro k hk
    rw [h0 c k (by grind), mul_zero]
  · intro k hk
    exact Finset.sum_eq_zero fun k' _ => by rw [h0 k k' (by grind), mul_zero]

end FoamCat.Sl2
