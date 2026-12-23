import Canon.Lemmas.GukovManolescu.TrefoilSum.Circles
import Canon.Lemmas.GukovManolescu.TrefoilSum.HalfSurgery
import Canon.Lemmas.GukovManolescu.TrefoilSum.SumPosition
import Canon.Lemmas.Knot.SphereConnectedSum.Basic

/-!
# The sum of two trefoils by surgery on two stars

Two stars of circles, framed `-1`, `-2`, `-3` each, hang on the great circle in two opposite caps of
the 3-sphere.  The surgery on them is the 3-sphere, and the great circle becomes a connected sum of
two positive trefoils.

## Main results

* `GukovManolescu.TrefoilSum.exists_isSurgeryMap_isSphereConnectedSum`

Lemma-level file: no notion of the library is defined here.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Knot Knot.SphereTube Plumbing Manifold3
open Disproofs.GukovManolescu (starWeight twinParent twinWeight firstStar secondStar)

noncomputable section

namespace GukovManolescu.TrefoilSum

/-- The point of the 3-sphere at which the first star hangs. -/
def eastPole : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩

/-- The height over the equator of the first pole is the first coordinate. -/
theorem inner_eastPole (x : EuclideanSpace ℝ (Fin 4)) :
    ⟪(eastPole : EuclideanSpace ℝ (Fin 4)), x⟫ = x 0 := by
  simp [eastPole, EuclideanSpace.inner_single_left]

/-- The two stars. -/
theorem exists_twoStars :
    ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 7) (T : Tube L),
      IsMeridianTree L twinParent ∧ (∀ t, L 0 t = greatCircle 0 t) ∧
        T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = twinWeight i) ∧
        (∀ i x, 1 / 2 < (T (firstStar i) x : EuclideanSpace ℝ (Fin 4)) 0) ∧
        ∀ i x, (T (secondStar i) x : EuclideanSpace ℝ (Fin 4)) 0 < -(1 / 2) := by
  let U : ℕ → Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := fun i =>
    if i ≤ 3 then {x | 1 / 2 < (x : EuclideanSpace ℝ (Fin 4)) 0}
    else {x | (x : EuclideanSpace ℝ (Fin 4)) 0 < -(1 / 2)}
  have hc : Continuous fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
    (x : EuclideanSpace ℝ (Fin 4)) 0 := by fun_prop
  have hU : ∀ i, IsOpen (U i) := fun i => by
    by_cases hi : i ≤ 3
    · simpa only [U, if_pos hi] using isOpen_lt continuous_const hc
    · simpa only [U, if_neg hi] using isOpen_lt hc continuous_const
  obtain ⟨L, T₀, h, h0, hT₀, hL⟩ := exists_isMeridianTree_mem twinParent
    (fun i => if i ≤ 3 then 0 else Real.pi) hU 6 fun i h1 h2 => by
      interval_cases i <;> simp [twinParent, U, coe_greatCircle] <;> norm_num
  obtain ⟨T, hT, hw, hTV⟩ := exists_tube_forall_mem T₀ hT₀ twinWeight
    (V := fun i => if i.val = 0 then Set.univ else U i) (fun i => by
      split_ifs
      exacts [isOpen_univ, hU i]) fun i t => by
      split_ifs with hi
      exacts [trivial, hL i hi t]
  refine ⟨L, T, h, h0, hT, hw, fun i x => ?_, fun i x => ?_⟩
  · have := hTV (firstStar i) x
    fin_cases i <;> exact this
  · have := hTV (secondStar i) x
    fin_cases i <;> exact this

/-- The great circle and the first star. -/
def firstTree : Fin 4 ↪ Fin 7 := ⟨![0, 1, 2, 3], by decide⟩

/-- The great circle and the second star. -/
def secondTree : Fin 4 ↪ Fin 7 := ⟨![0, 4, 5, 6], by decide⟩

/-- **The sum of two positive trefoils by surgery.** -/
theorem exists_isSurgeryMap_isSphereConnectedSum :
    ∃ (L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 7) (T : Tube L)
      (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
      (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (U : Tube K),
      IsMeridianTree L twinParent ∧ (∀ t, L 0 t = greatCircle 0 t) ∧
        T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = twinWeight i) ∧
        IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink (Fin.succAboveEmb 0)) 0 1
          (Manifold.sphereOrientation 3) g ∧
        U.PreservesOrientation (Manifold.sphereOrientation 3) ∧ (∀ i x, U i x = g (T 0 x)) ∧
        IsSphereConnectedSum (torusKnot 2 3 (by decide)) (torusKnot 2 3 (by decide)) K := by
  obtain ⟨L, T, h, h0, hT, hw, h1, h2⟩ := exists_twoStars
  have hneg : ∀ x : EuclideanSpace ℝ (Fin 4),
      ⟪((-eastPole : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : EuclideanSpace ℝ (Fin 4)), x⟫ =
        -x 0 := fun x => by rw [coe_neg_sphere, inner_neg_left, inner_eastPole]
  have hC : ∀ t, (greatCircle 0 t : EuclideanSpace ℝ (Fin 4)) 0 = Real.cos t := fun t => by
    simp [coe_greatCircle]
  -- the surgeries on the two stars
  have e₁ : ∀ i, firstTree (Fin.succEmb 3 i) = firstStar i := by decide
  have e₂ : ∀ i, secondTree (Fin.succEmb 3 i) = secondStar i := by decide
  obtain ⟨g₁, K₁, hg₁, hid₁, hi₁, hK₁, hs₁⟩ := exists_isSurgeryMap_eq_self eastPole
    (T := T.sublink firstTree) (a := 1 / 4) (b := 1 / 2)
    (Disproofs.GukovManolescu.isMeridianTree_sublink h firstTree (by decide) (by decide)) h0
    (fun i => hT _) (fun i => (hw _).trans (by revert i; decide)) (by norm_num) (by norm_num)
    (by norm_num) fun i t => by
      rw [inner_eastPole, ← (T.sublink firstTree).core]
      exact (e₁ i ▸ h1 i (t, 0)).le
  obtain ⟨g₂, K₂, hg₂, hid₂, hi₂, hK₂, hs₂⟩ := exists_isSurgeryMap_eq_self (-eastPole)
    (T := T.sublink secondTree) (a := 1 / 4) (b := 1 / 2)
    (Disproofs.GukovManolescu.isMeridianTree_sublink h secondTree (by decide) (by decide)) h0
    (fun i => hT _) (fun i => (hw _).trans (by revert i; decide)) (by norm_num) (by norm_num)
    (by norm_num) fun i t => by
      rw [hneg, ← (T.sublink secondTree).core]
      exact le_neg_of_le_neg (e₂ i ▸ h2 i (t, 0)).le
  simp only [inner_eastPole, hneg, hC] at hid₁ hid₂ hs₁ hs₂
  -- the surgery on both
  let f₁ : Fin 3 ↪ Fin 6 := ⟨![0, 1, 2], by decide⟩
  let f₂ : Fin 3 ↪ Fin 6 := ⟨![3, 4, 5], by decide⟩
  have e₁' : ∀ i, Fin.succAboveEmb 0 (f₁ i) = firstTree (Fin.succEmb 3 i) := by decide
  have e₂' : ∀ i, secondStar i = Fin.succAboveEmb 0 (f₂ i) := by decide
  have hg : IsSurgeryMap (Manifold.sphereOrientation 3) (T.sublink (Fin.succAboveEmb 0)) 0 1
      (Manifold.sphereOrientation 3) (g₂ ∘ g₁) :=
    Export.SphereGluing.isSurgeryMap_of_split f₁ f₂ (by decide) (by decide) (fun i x => rfl)
      (fun j x => (congrArg (fun a => T a x) (e₂ j)).trans
        ((hid₁ (T (secondStar j) x) (by linarith [h2 j x])).symm.trans
          (congrArg (fun a => g₁ (T a x)) (e₂' j)))) (fun i => hT _)
      (hg₁.of_equiv ((T.sublink (Fin.succAboveEmb 0)).sublink f₁) (Equiv.refl _)
        fun i x => congrArg (fun a => T a x) (e₁' i)) hg₂
  obtain ⟨K, U, hU, hUg⟩ := hg.exists_pushedTube hT (b := 0) (by decide)
  have hK : ∀ t, K 0 t = g₂ (g₁ (greatCircle 0 t)) := fun t => by
    rw [← U.core, hUg, T.core, h0]
    rfl
  refine ⟨L, T, g₂ ∘ g₁, K, U, h, h0, hT, hw, hg, hU, hUg,
    (isSphereConnectedSum_of_eq_greatCircle (K₁ := K₂) (K₂ := K₁) (a := 1 / 4) (by norm_num)
      (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_) (fun t ht => ?_)
      fun t ht => ?_).congr hi₂.symm hi₁.symm (.refl _)⟩
  · rw [hK₂, hid₂ _ (by rw [hC]; linarith)]
  · linarith [hs₂ t (by linarith)]
  · rw [hK₁, hid₁ _ (by rwa [hC])]
  · exact hs₁ t ht
  · rw [hK, ← hK₁, hid₂]
    rcases ht.eq_or_lt with ht | ht
    · rw [hK₁, hid₁ _ (by rw [hC]; linarith), hC]
      linarith
    · linarith [hs₁ t ht]
  · rw [hK, hid₁ _ (by rw [hC]; linarith), hK₂]

end GukovManolescu.TrefoilSum

end
