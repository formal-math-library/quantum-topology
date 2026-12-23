/-
Holomorphic maps of half planes with punctures that carry ends to ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.EndChange
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.Velocities
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Turn

/-!
# Maps of half planes with punctures

The half plane is turned about by `z ↦ a - z⁻¹`, which carries infinity to the real point `a` and
the origin to infinity.  This map and its inverse are holomorphic and real on the boundary.  In the
coordinates of strips at the ends they are translations or exchanges of the ends, up to
exponentially small terms.

## Main definitions

* `KnotContact.IsHalfPlaneMap x y h`: holomorphic maps from the half plane with the punctures `x` to
  that with the punctures `y`.
* `KnotContact.IsEndMap x y h e b e'`: the end `e` goes to the end `e'`.

## Main results

* `KnotContact.isHalfPlaneMap_turn`, `KnotContact.isHalfPlaneMap_turnInv`
-/

open Set
open scoped ContDiff
open Complex (I)

noncomputable section

namespace KnotContact

variable {k l : ℕ}

/-- A holomorphic map from the half plane with the punctures `x` to that with the punctures `y`,
real on the boundary. -/
structure IsHalfPlaneMap (x : Fin k → ℝ) (y : Fin l → ℝ) (h : ℂ → ℂ) : Prop where
  /-- The half plane goes to itself. -/
  mapsTo_upperHalf : MapsTo h upperHalf upperHalf
  /-- No other point goes to a puncture. -/
  ne : ∀ z ∈ puncturedHalf x, ∀ j, h z ≠ y j
  /-- The map is holomorphic. -/
  analyticAt : ∀ z ∈ puncturedHalf x, AnalyticAt ℂ h z
  /-- It is real on the boundary. -/
  ofReal_re : ∀ s : ℝ, ((h s).re : ℂ) = h s

/-- In the coordinates of strips the map `h` carries the end `e` to the end `e'`, and exchanges the
ends of the strip if `b` is true. -/
def IsEndMap (x : Fin k → ℝ) (y : Fin l → ℝ) (h : ℂ → ℂ) (e : Option (Fin k)) (b : Bool)
    (e' : Option (Fin l)) : Prop :=
  flipSign b (endSign e) = endSign e' ∧ ∃ φ, IsStripChange (endSign e) b φ ∧
    ∃ R, ∀ w ∈ stripTail (endSign e) R, h (endPoint x e w) = endPoint y e' (φ w)

variable {x : Fin k → ℝ} {y : Fin l → ℝ} {h : ℂ → ℂ}

namespace IsHalfPlaneMap

theorem mapsTo (H : IsHalfPlaneMap x y h) : MapsTo h (puncturedHalf x) (puncturedHalf y) :=
  fun z hz => ⟨H.mapsTo_upperHalf hz.1, H.ne z hz⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ξ : ℂ → F}

theorem contDiffOn_comp (H : IsHalfPlaneMap x y h) (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf y)) :
    ContDiffOn ℝ ∞ (fun z => ξ (h z)) (puncturedHalf x) :=
  hξ.comp (fun z hz => ((H.analyticAt z hz).contDiffAt.restrict_scalars ℝ).contDiffWithinAt)
    H.mapsTo

/-- The chain rule. -/
theorem fderivWithin_comp (H : IsHalfPlaneMap x y h) (hξ : ContDiffOn ℝ ∞ ξ (puncturedHalf y))
    {z : ℂ} (hz : z ∈ puncturedHalf x) : fderivWithin ℝ (fun z => ξ (h z)) upperHalf z =
      (fderivWithin ℝ ξ upperHalf (h z)).comp (ContinuousLinearMap.mul ℝ ℂ (deriv h z)) := by
  have h1 : DifferentiableWithinAt ℝ ξ upperHalf (h z) :=
    ((hξ _ (H.mapsTo hz)).mono_of_mem_nhdsWithin
      (puncturedHalf_mem_nhdsWithin (H.mapsTo hz))).differentiableWithinAt (by simp)
  have h2 : HasFDerivAt h (ContinuousLinearMap.mul ℝ ℂ (deriv h z)) z :=
    ((H.analyticAt z hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).congr_fderiv
      (by ext; simp [mul_comm])
  exact (h1.hasFDerivWithinAt.comp z h2.hasFDerivWithinAt H.mapsTo_upperHalf).fderivWithin
    (uniqueDiffOn_upperHalf z hz.1)

/-- An end in the coordinates of strips. -/
theorem isEndMap (H : IsHalfPlaneMap x y h) {e : Option (Fin k)} {b : Bool} {e' : Option (Fin l)}
    {M : ℂ → ℂ} {m : ℝ} (hs : flipSign b (endSign e) = endSign e') (hm : 0 < m)
    (hM : AnalyticAt ℂ M 0) (h0 : M 0 = m) (hN : ∀ w, endPoint x e w ∈ puncturedHalf x →
      h (endPoint x e w) - (e'.elim 0 y : ℝ) =
        Complex.exp (flipStrip b w) * M (Complex.exp (-endSign e * w))) :
    IsEndMap x y h e b e' := by
  obtain ⟨R, hR⟩ := exists_mapsTo_endPoint x e
  obtain ⟨φ, hφ, R', hR'⟩ := exists_isStripChange (endSign_eq e) b hm hM h0 fun w hw =>
    ⟨by simpa [upperHalf] using H.mapsTo_upperHalf (hR hw).1, hN w (hR hw)⟩
  exact ⟨hs, φ, hφ, R', fun w hw => sub_eq_iff_eq_add'.1 (hR' w hw).symm⟩

end IsHalfPlaneMap

section Turn

open LinkCoordinates (turnedPoint sub_inv_ne sub_inv_mem_upperHalf)

variable {x : Fin (k + 1) → ℝ}

/-- **The half plane turned about**, such that infinity goes to the first puncture. -/
theorem isHalfPlaneMap_turn (x : Fin (k + 1) → ℝ) :
    IsHalfPlaneMap (turnedPoint x) x fun z => x 0 - z⁻¹ where
  mapsTo_upperHalf _ hz := sub_inv_mem_upperHalf _ hz
  ne _ hz := (sub_inv_ne hz.2).2
  analyticAt _ hz := analyticAt_const.sub (analyticAt_id.inv (sub_inv_ne hz.2).1)
  ofReal_re s := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.ofReal_re]

theorem isEndMap_turn_none : IsEndMap (turnedPoint x) x (fun z => x 0 - z⁻¹) none true (some 0) :=
  (isHalfPlaneMap_turn x).isEndMap (M := fun _ => 1) rfl one_pos analyticAt_const (by simp)
    fun w _ => by simp [endPoint, flipStrip, Complex.exp_sub, neg_div]

theorem isEndMap_turn_last :
    IsEndMap (turnedPoint x) x (fun z => x 0 - z⁻¹) (some (Fin.last k)) true none :=
  (isHalfPlaneMap_turn x).isEndMap (M := fun v => 1 - x 0 * v) (by simp [flipSign, endSign]) one_pos
    (by fun_prop) (by simp) fun w _ => by
      have := Complex.exp_ne_zero w
      simp [endPoint, endSign, flipStrip, Complex.exp_sub]
      field_simp
      ring

theorem isEndMap_turn_castSucc (hx : ∀ i : Fin k, x i.succ ≠ x 0) (i : Fin k) :
    IsEndMap (turnedPoint x) x (fun z => x 0 - z⁻¹) (some i.castSucc) false (some i.succ) := by
  have h0 : (x 0 - x i.succ)⁻¹ ≠ 0 := inv_ne_zero (sub_ne_zero.2 (hx i).symm)
  set β := (x 0 - x i.succ)⁻¹ with hβ
  have h1 : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h0
  refine (isHalfPlaneMap_turn x).isEndMap (M := fun v => (β * (β + v))⁻¹) (m := (β ^ 2)⁻¹) rfl
    (by positivity) (.inv (by fun_prop) (by simpa using h1)) (by simp [sq]) fun w hw => ?_
  have h2 := (sub_inv_ne hw.2).1
  have h3 : ((some i.succ).elim 0 x : ℝ) = x 0 - β⁻¹ := by simp [hβ]
  have h4 : endPoint (turnedPoint x) (some i.castSucc) w = β + Complex.exp w := by
    simp [endPoint, turnedPoint, hβ]
  rw [h4] at h2 ⊢
  rw [h3]
  simp [endSign, flipStrip]
  field_simp
  ring

/-- The inverse map. -/
theorem isHalfPlaneMap_turnInv (x : Fin (k + 1) → ℝ) :
    IsHalfPlaneMap x (turnedPoint x) fun z => (x 0 - z)⁻¹ where
  mapsTo_upperHalf z hz := by
    have hz' : 0 ≤ z.im := hz
    simpa [upperHalf, Complex.inv_im] using div_nonneg hz' (Complex.normSq_nonneg _)
  ne z hz i := by
    have h0 : (x 0 : ℂ) - z ≠ 0 := sub_ne_zero.2 (hz.2 0).symm
    induction i using Fin.lastCases with
    | last => simpa using h0
    | cast i =>
      rw [turnedPoint, Fin.snoc_castSucc, Complex.ofReal_inv]
      intro h1
      have h2 := inv_injective h1
      rw [Complex.ofReal_sub, sub_right_inj] at h2
      exact hz.2 _ h2
  analyticAt z hz := (analyticAt_const.sub analyticAt_id).inv (sub_ne_zero.2 (hz.2 0).symm)
  ofReal_re s := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re]

theorem isEndMap_turnInv_zero :
    IsEndMap x (turnedPoint x) (fun z => (x 0 - z)⁻¹) (some 0) true none :=
  (isHalfPlaneMap_turnInv x).isEndMap (M := fun _ => 1) (by simp [flipSign, endSign]) one_pos
    analyticAt_const (by simp) fun w _ => by
      simp [endPoint, flipStrip, Complex.exp_sub, neg_div, inv_neg]

theorem isEndMap_turnInv_none :
    IsEndMap x (turnedPoint x) (fun z => (x 0 - z)⁻¹) none true (some (Fin.last k)) :=
  (isHalfPlaneMap_turnInv x).isEndMap (M := fun v => (1 - x 0 * v)⁻¹) rfl one_pos
    (.inv (by fun_prop) (by simp)) (by simp) fun w hw => by
      have h1 := Complex.exp_ne_zero w
      have h2 : (x 0 : ℂ) - Complex.exp w ≠ 0 := by
        simpa [endPoint] using sub_ne_zero.2 (hw.2 0).symm
      have h3 : Complex.exp w - x 0 ≠ 0 := by rwa [← neg_sub, neg_ne_zero]
      simp [endPoint, endSign, flipStrip, Complex.exp_sub, Complex.exp_neg]
      field_simp
      ring

theorem isEndMap_turnInv_succ (hx : ∀ i : Fin k, x i.succ ≠ x 0) (i : Fin k) :
    IsEndMap x (turnedPoint x) (fun z => (x 0 - z)⁻¹) (some i.succ) false (some i.castSucc) := by
  have h0 : x 0 - x i.succ ≠ 0 := sub_ne_zero.2 (hx i).symm
  have h1 : (x 0 - x i.succ : ℂ) ≠ 0 := by exact_mod_cast h0
  refine (isHalfPlaneMap_turnInv x).isEndMap (m := ((x 0 - x i.succ) ^ 2)⁻¹)
    (M := fun v => ((x 0 - x i.succ) * (x 0 - x i.succ - v))⁻¹) rfl
    (by positivity) (.inv (by fun_prop) (by simpa using h1)) (by simp [sq]) fun w hw => ?_
  have h2 : (x 0 : ℂ) - (x i.succ + Complex.exp w) ≠ 0 := sub_ne_zero.2 (hw.2 0).symm
  have h3 : (x 0 : ℂ) - x i.succ - Complex.exp w ≠ 0 := by rwa [sub_sub]
  simp [endPoint, turnedPoint, endSign, flipStrip]
  field_simp
  ring

end Turn

end KnotContact

end
