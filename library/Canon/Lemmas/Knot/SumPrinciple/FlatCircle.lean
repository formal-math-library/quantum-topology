/-
The sum principle for a knot that runs along the unit circle where it crosses the plane `x = 0`.
-/
import Canon.Lemmas.Knot.CappedSum
import Canon.Lemmas.Knot.ConnectedSumUnique
import Canon.Lemmas.Knot.PrimeGenus
import Canon.Lemmas.Knot.SumPrinciple.Glue

/-!
# The sum principle in the flat model, circle germ

Let `k` be a knot of `ℝ³` that lies in `x < 0` at the parameters with `cos t < 0`, in `x > 0` at
those with `cos t > 0`, and runs along the unit circle `C t = (cos t, sin t, 0)` at the parameters
with `|cos t| < η`.  So `k` crosses the plane `x = 0` twice, at `(0, ±1, 0)`, along the circle.

A *closing circle* is a second knot `w` with the same three properties.  The two halves of `k` are
closed by the halves of `w`: `κ₁` follows `k` where `cos t ≤ 0` and `w` elsewhere, `κ₂` follows
`w` where `cos t ≤ 0` and `k` elsewhere.  When `w` is a trivial knot,

* `κ₁` is isotopic to the left half of `k` closed by the right half of the circle `C`, and `κ₂` to
  the right half of `k` closed by the left half of `C`
  (`Knot.isotopic_left_closure_of_circle_germ`, `Knot.isotopic_right_closure_of_circle_germ`);
  in particular the closures do not depend on the closing circle.

The proof is algebra on sum positions: the closing circle is cut by the plane into two knots of
which it is the sum, so both are trivial when it is, and `κ₁` is the sum of the standard closure
of the left half of `k` and one of these trivial knots.
-/

open scoped Manifold ContDiff

namespace Knot

/-- Two knots that agree near the parameters with `cos t = 0`, the first on the side `x ≤ 0` of
the plane `x = 0` where `cos t ≤ 0` and the second in `x > 0` where `cos t > 0`, give a knot that
follows the first where `cos t ≤ 0` and the second elsewhere. -/
theorem exists_link_of_halves_of_sides (a b : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) {η : ℝ}
    (hη : 0 < η) (hab : ∀ t, |Real.cos t| < η → a 0 t = b 0 t)
    (ha : ∀ t, Real.cos t ≤ 0 → (a 0 t) 0 ≤ 0) (hb : ∀ t, 0 < Real.cos t → 0 < (b 0 t) 0) :
    ∃ k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      ∀ t, k 0 t = if Real.cos t ≤ 0 then a 0 t else b 0 t := by
  refine exists_link_of_halves a b hη hab fun s t hs ht h => ?_
  have h1 := ha s hs
  have h2 := hb t ht
  rw [h] at h1
  linarith

/-- Curves `a` and `b` of `ℝ³` that run along the unit circle at the parameters with
`|cos t| < η`, the first in `x < 0` where `cos t < 0` and the second in `x > 0` where `cos t > 0`:
the left half of `a` closed by the right half of the circle, the right half of `b` closed by the
left half of the circle, and the left half of `a` followed by the right half of `b` are in sum
position. -/
theorem isSumPosition_of_circle_germ {a b m₁ m₂ m : ℝ → EuclideanSpace ℝ (Fin 3)} {η : ℝ}
    (hη : 0 < η) (ha : ∀ t, |Real.cos t| < η → a t = unknotCurve t)
    (hb : ∀ t, |Real.cos t| < η → b t = unknotCurve t)
    (haneg : ∀ t, Real.cos t < 0 → (a t) 0 < 0) (hbpos : ∀ t, 0 < Real.cos t → 0 < (b t) 0)
    (h₁ : ∀ t, m₁ t = if Real.cos t ≤ 0 then a t else unknotCurve t)
    (h₂ : ∀ t, m₂ t = if Real.cos t ≤ 0 then unknotCurve t else b t)
    (h : ∀ t, m t = if Real.cos t ≤ 0 then a t else b t) : IsSumPosition m₁ m₂ m := by
  refine ⟨⟨-η, by linarith, fun t ht => ?_, fun t ht => ?_⟩,
    ⟨η, hη, fun t ht => ?_, fun t ht => ?_⟩, fun t ht => ?_, fun t ht => ?_⟩
  · rw [h₁ t]
    split_ifs with h0
    · exact ha t (abs_lt.2 ⟨ht, by linarith⟩)
    · rfl
  · rw [h₁ t, if_pos ht.le]
    exact haneg t ht
  · rw [h₂ t]
    split_ifs with h0
    · rfl
    · exact hb t (abs_lt.2 ⟨by linarith, ht⟩)
  · rw [h₂ t, if_neg (not_le.2 ht)]
    exact hbpos t ht
  · rw [h t, h₂ t]
    split_ifs with h0
    · exact ha t (by rw [le_antisymm h0 ht, abs_zero]; exact hη)
    · rfl
  · rw [h t, h₁ t, if_pos ht, if_pos ht]

variable {k w κ₁ κ₂ k₁ k₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {η : ℝ}

/-- A curve that runs along the unit circle near the parameters with `cos t = 0` and lies in
`x < 0` where `cos t < 0` lies in `x ≤ 0` where `cos t ≤ 0`. -/
theorem apply_zero_nonpos_of_circle_germ {a : ℝ → EuclideanSpace ℝ (Fin 3)} (hη : 0 < η)
    (ha : ∀ t, |Real.cos t| < η → a t = unknotCurve t)
    (haneg : ∀ t, Real.cos t < 0 → (a t) 0 < 0) (t : ℝ) (ht : Real.cos t ≤ 0) : (a t) 0 ≤ 0 := by
  rcases lt_or_eq_of_le ht with h | h
  · exact (haneg t h).le
  · rw [ha t (by rw [h, abs_zero]; exact hη), unknotCurve_apply_zero, h]

/-- The left half of a knot that crosses the plane `x = 0` along the unit circle, closed by the
right half of the circle, and its right half, closed by the left half of the circle, are knots,
and the three knots are in sum position. -/
theorem exists_isSumPosition_of_circle_germ (k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (hη : 0 < η) (hk : ∀ t, |Real.cos t| < η → k 0 t = unknotCurve t)
    (hkneg : ∀ t, Real.cos t < 0 → (k 0 t) 0 < 0) (hkpos : ∀ t, 0 < Real.cos t → 0 < (k 0 t) 0) :
    ∃ k₁ k₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1,
      (∀ t, k₁ 0 t = if Real.cos t ≤ 0 then k 0 t else unknotCurve t) ∧
      (∀ t, k₂ 0 t = if Real.cos t ≤ 0 then unknotCurve t else k 0 t) ∧
      IsSumPosition (k₁ 0) (k₂ 0) (k 0) := by
  obtain ⟨k₁, hk₁⟩ := exists_link_of_halves_of_sides k unknot hη hk
    (apply_zero_nonpos_of_circle_germ hη hk hkneg) fun t ht => ht
  obtain ⟨k₂, hk₂⟩ := exists_link_of_halves_of_sides unknot k hη (fun t ht => (hk t ht).symm)
    (fun t ht => ht) hkpos
  exact ⟨k₁, k₂, hk₁, hk₂, isSumPosition_of_circle_germ hη hk hk hkneg hkpos hk₁ hk₂
    fun _ => (ite_self _).symm⟩

/-- The two halves of a trivial knot that crosses the plane `x = 0` along the unit circle, each
closed by the other half of the circle, are trivial knots. -/
theorem isotopic_unknot_of_circle_germ (hη : 0 < η)
    (hw : ∀ t, |Real.cos t| < η → w 0 t = unknotCurve t)
    (hwneg : ∀ t, Real.cos t < 0 → (w 0 t) 0 < 0) (hwpos : ∀ t, 0 < Real.cos t → 0 < (w 0 t) 0)
    (hwu : w.IsotopicB unknot) {u₁ u₂ : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₁ : ∀ t, u₁ 0 t = if Real.cos t ≤ 0 then w 0 t else unknotCurve t)
    (h₂ : ∀ t, u₂ 0 t = if Real.cos t ≤ 0 then unknotCurve t else w 0 t) :
    u₁.IsotopicB unknot ∧ u₂.IsotopicB unknot :=
  (IsConnectedSum.of_isSumPosition (isSumPosition_of_circle_germ hη hw hw hwneg hwpos h₁ h₂
    fun _ => (ite_self _).symm)).isotopic_unknot hwu

/-- **Closures of the left half.**  Let the knots `k` and `w` cross the plane `x = 0` along the
unit circle, and let `w` be trivial.  The left half of `k` closed by the right half of `w` is
isotopic to the left half of `k` closed by the right half of the circle. -/
theorem isotopic_left_closure_of_circle_germ (hη : 0 < η)
    (hk : ∀ t, |Real.cos t| < η → k 0 t = unknotCurve t)
    (hw : ∀ t, |Real.cos t| < η → w 0 t = unknotCurve t)
    (hkneg : ∀ t, Real.cos t < 0 → (k 0 t) 0 < 0)
    (hwneg : ∀ t, Real.cos t < 0 → (w 0 t) 0 < 0) (hwpos : ∀ t, 0 < Real.cos t → 0 < (w 0 t) 0)
    (hwu : w.IsotopicB unknot)
    (hκ₁ : ∀ t, κ₁ 0 t = if Real.cos t ≤ 0 then k 0 t else w 0 t)
    (hk₁ : ∀ t, k₁ 0 t = if Real.cos t ≤ 0 then k 0 t else unknotCurve t) :
    κ₁.IsotopicB k₁ := by
  obtain ⟨u₁, hu₁⟩ := exists_link_of_halves_of_sides w unknot hη hw
    (apply_zero_nonpos_of_circle_germ hη hw hwneg) fun t ht => ht
  obtain ⟨u₂, hu₂⟩ := exists_link_of_halves_of_sides unknot w hη (fun t ht => (hw t ht).symm)
    (fun t ht => ht) hwpos
  have hu := (isotopic_unknot_of_circle_germ hη hw hwneg hwpos hwu hu₁ hu₂).2
  have hs : IsConnectedSum k₁ u₂ κ₁ :=
    IsConnectedSum.of_isSumPosition (isSumPosition_of_circle_germ hη hk hw hkneg hwpos hk₁ hu₂ hκ₁)
  exact (isConnectedSum_unknot_right_iff.1
    (hs.congr (Link.IsotopicB.refl k₁) hu (Link.IsotopicB.refl κ₁))).symm

/-- **Closures of the right half.**  Let the knots `k` and `w` cross the plane `x = 0` along the
unit circle, and let `w` be trivial.  The right half of `k` closed by the left half of `w` is
isotopic to the right half of `k` closed by the left half of the circle. -/
theorem isotopic_right_closure_of_circle_germ (hη : 0 < η)
    (hk : ∀ t, |Real.cos t| < η → k 0 t = unknotCurve t)
    (hw : ∀ t, |Real.cos t| < η → w 0 t = unknotCurve t)
    (hkpos : ∀ t, 0 < Real.cos t → 0 < (k 0 t) 0)
    (hwneg : ∀ t, Real.cos t < 0 → (w 0 t) 0 < 0) (hwpos : ∀ t, 0 < Real.cos t → 0 < (w 0 t) 0)
    (hwu : w.IsotopicB unknot)
    (hκ₂ : ∀ t, κ₂ 0 t = if Real.cos t ≤ 0 then w 0 t else k 0 t)
    (hk₂ : ∀ t, k₂ 0 t = if Real.cos t ≤ 0 then unknotCurve t else k 0 t) :
    κ₂.IsotopicB k₂ := by
  obtain ⟨u₁, hu₁⟩ := exists_link_of_halves_of_sides w unknot hη hw
    (apply_zero_nonpos_of_circle_germ hη hw hwneg) fun t ht => ht
  obtain ⟨u₂, hu₂⟩ := exists_link_of_halves_of_sides unknot w hη (fun t ht => (hw t ht).symm)
    (fun t ht => ht) hwpos
  have hu := (isotopic_unknot_of_circle_germ hη hw hwneg hwpos hwu hu₁ hu₂).1
  have hs : IsConnectedSum u₁ k₂ κ₂ :=
    IsConnectedSum.of_isSumPosition (isSumPosition_of_circle_germ hη hw hk hwneg hkpos hu₁ hk₂ hκ₂)
  exact (isConnectedSum_unknot_left_iff.1
    (hs.congr hu (Link.IsotopicB.refl k₂) (Link.IsotopicB.refl κ₂))).symm

end Knot
