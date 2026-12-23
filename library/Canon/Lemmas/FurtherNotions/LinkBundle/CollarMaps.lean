import Canon.CobordismSingularities.Structured.Bord

/-!
# Maps of coordinate spaces that are products near hyperplanes

An isomorphism of manifolds with corners that respects their collars keeps the distances from the
walls and near a wall does not otherwise depend on the distance.  In coordinates it is given by a
collar map: a map of `ℝ^R` that keeps the first `k` coordinates and whose other coordinates do not
change when some of the first `k` move near zero.

## Main definitions

* `FurtherNotions.LinkBundle.IsCollarMap k ε ψ`: collar maps.
* `FurtherNotions.LinkBundle.vectorMap ψ`: the map of points and vectors of `ℝ^∞` that a map of `ℝ^R`
  gives.

## Main results

* `FurtherNotions.LinkBundle.IsCollarMap.vectorMap_add`: moving along a collar commutes with the map of
  vectors.
-/

open CobordismSingularities Filter HigherBord

open scoped ContDiff Topology

noncomputable section

namespace FurtherNotions.LinkBundle

variable {R R' k : ℕ} {ε : ℝ}

/-- A map of `ℝ^R` that keeps the first `k` coordinates and whose other coordinates do not change
when some of the first `k` coordinates move within `(-ε, ε)`. -/
structure IsCollarMap (k : ℕ) (ε : ℝ) (ψ : (Fin R → ℝ) → Fin R → ℝ) : Prop where
  /-- The first `k` coordinates stay. -/
  keep : ∀ (p : Fin R → ℝ) (c : Fin R), (c : ℕ) < k → ψ p c = p c
  /-- The other coordinates do not depend on small values of the first `k`. -/
  const : ∀ p p' : Fin R → ℝ,
    (∀ c : Fin R, p c ≠ p' c → (c : ℕ) < k ∧ |p c| < ε ∧ |p' c| < ε) →
      ∀ c : Fin R, k ≤ (c : ℕ) → ψ p c = ψ p' c

/-- The map of points and vectors of `ℝ^∞` given by a map of the first coordinates and its
derivative. -/
def vectorMap (ψ : (Fin R → ℝ) → Fin R' → ℝ) (y : PointVector) : PointVector :=
  (extendZero R' (ψ fun c => y.1 c), extendZero R' (fderiv ℝ ψ (fun c => y.1 c) fun c => y.2 c))

/-- The first coordinates of a sequence that extends a vector by zero are this vector. -/
theorem extendZero_coe (e : Fin R → ℝ) : (fun c : Fin R => extendZero R e c) = e :=
  funext fun c => by simp [extendZero]

/-- On the vectors in `ℝ^R` the map of vectors is given by the map and its derivative. -/
theorem vectorMap_extendZero (ψ : (Fin R → ℝ) → Fin R' → ℝ) (e u : Fin R → ℝ) :
    vectorMap ψ (extendZero R e, extendZero R u) =
      (extendZero R' (ψ e), extendZero R' (fderiv ℝ ψ e u)) := by
  simp only [vectorMap, extendZero_coe]

namespace IsCollarMap

variable {ψ : (Fin R → ℝ) → Fin R → ℝ}

/-- The derivative of a collar map at a vector keeps its first coordinates. -/
theorem fderiv_keep (h : IsCollarMap k ε ψ) (hψ : Differentiable ℝ ψ) (p u : Fin R → ℝ)
    {c : Fin R} (hc : (c : ℕ) < k) : fderiv ℝ ψ p u c = u c := by
  have h1 := hasFDerivAt_pi'.1 (hψ p).hasFDerivAt c
  have h2 : (fun p => ψ p c) = fun p => p c := funext fun p => h.keep p c hc
  rw [h2] at h1
  exact congrArg (fun L : (Fin R → ℝ) →L[ℝ] ℝ => L u)
    (h1.unique (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R => ℝ) c).hasFDerivAt)

/-- The other coordinates of the derivative of a collar map do not depend on small values of the
first coordinates, nor on the components of the vector there. -/
theorem fderiv_const (h : IsCollarMap k ε ψ) (hψ : Differentiable ℝ ψ) {p p' u u' : Fin R → ℝ}
    (hp : ∀ c : Fin R, p c ≠ p' c ∨ u c ≠ u' c → (c : ℕ) < k ∧ |p c| < ε ∧ |p' c| < ε)
    {c : Fin R} (hc : k ≤ (c : ℕ)) : fderiv ℝ ψ p u c = fderiv ℝ ψ p' u' c := by
  classical
  let D : Set (Fin R) := {c | p c ≠ p' c ∨ u c ≠ u' c}
  let κ : (Fin R → ℝ) →L[ℝ] Fin R → ℝ := ContinuousLinearMap.pi fun d =>
    if d ∈ D then 0 else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin R => ℝ) d
  have hκ : ∀ w d, κ w d = if d ∈ D then 0 else w d := fun w d => by
    simp only [κ, ContinuousLinearMap.pi_apply]
    split_ifs <;> rfl
  have key : ∀ q v : Fin R → ℝ, (∀ d ∈ D, (d : ℕ) < k ∧ |q d| < ε) →
      fderiv ℝ ψ q v c = fderiv ℝ ψ (κ q) (κ v) c := by
    intro q v hq
    have h1 := hasFDerivAt_pi'.1 (hψ q).hasFDerivAt c
    have h2 := (hasFDerivAt_pi'.1 (hψ (κ q)).hasFDerivAt c).comp q κ.hasFDerivAt
    have hev : (fun w => ψ w c) =ᶠ[𝓝 q] (fun w => ψ w c) ∘ κ := by
      have hsmall : ∀ᶠ w in 𝓝 q, ∀ d ∈ D, |w d| < ε := by
        refine (Set.toFinite D).eventually_all.2 fun d hd => ?_
        exact ((continuous_apply d).abs.continuousAt).eventually (gt_mem_nhds (hq d hd).2)
      filter_upwards [hsmall] with w hw
      refine h.const w (κ w) (fun d hd => ?_) c hc
      have hdD : d ∈ D := by
        by_contra hdD
        exact hd (by rw [hκ, if_neg hdD])
      refine ⟨(hq d hdD).1, hw d hdD, ?_⟩
      rw [hκ, if_pos hdD, abs_zero]
      exact (abs_nonneg _).trans_lt (hw d hdD)
    exact congrArg (fun L : (Fin R → ℝ) →L[ℝ] ℝ => L v) (h1.unique (h2.congr_of_eventuallyEq hev))
  rw [key p u fun d hd => ⟨(hp d hd).1, (hp d hd).2.1⟩,
    key p' u' fun d hd => ⟨(hp d hd).1, (hp d hd).2.2⟩]
  have e1 : κ p = κ p' := funext fun d => by
    rw [hκ, hκ]
    split_ifs with hd
    · rfl
    · exact not_not.1 fun h0 => hd (Or.inl h0)
  have e2 : κ u = κ u' := funext fun d => by
    rw [hκ, hκ]
    split_ifs with hd
    · rfl
    · exact not_not.1 fun h0 => hd (Or.inr h0)
  rw [e1, e2]

/-- Moving along a collar, by a small value of one of the first coordinates, commutes with the map
of vectors. -/
theorem vectorMap_add (h : IsCollarMap k ε ψ) (hψ : Differentiable ℝ ψ) (hR : k ≤ R) {c : ℕ}
    (hc : c < k) {a : ℝ} (b : ℝ) {y : PointVector} (h0 : |y.1 c| < ε) (h1 : |a + y.1 c| < ε) :
    vectorMap ψ (Pi.single c a + y.1, Pi.single c b + y.2) =
      (Pi.single c a + (vectorMap ψ y).1, Pi.single c b + (vectorMap ψ y).2) := by
  have hdiff : ∀ (t s : ℝ) (d : Fin R), (d : ℕ) ≠ c →
      (Pi.single c t + y.1 : ℕ → ℝ) d = y.1 d ∧ (Pi.single c s + y.2 : ℕ → ℝ) d = y.2 d :=
    fun t s d hd => by simp [Pi.single_eq_of_ne hd]
  have hcond : ∀ d : Fin R, (Pi.single c a + y.1 : ℕ → ℝ) d ≠ y.1 d ∨
      (Pi.single c b + y.2 : ℕ → ℝ) d ≠ y.2 d →
        (d : ℕ) < k ∧ |(Pi.single c a + y.1 : ℕ → ℝ) d| < ε ∧ |y.1 d| < ε := by
    intro d hd
    have hdc : (d : ℕ) = c := by
      by_contra hne
      rcases hd with hd | hd
      · exact hd (hdiff a b d hne).1
      · exact hd (hdiff a b d hne).2
    rw [hdc]
    refine ⟨hc, ?_, h0⟩
    simpa using h1
  refine Prod.ext (funext fun d => ?_) (funext fun d => ?_)
  · show extendZero R (ψ fun d : Fin R => (Pi.single c a + y.1 : ℕ → ℝ) d) d =
      (Pi.single c a : ℕ → ℝ) d + extendZero R (ψ fun d : Fin R => y.1 d) d
    by_cases hd : d < R
    · simp only [extendZero, dif_pos hd]
      rcases lt_or_ge d k with hk | hk
      · rw [h.keep _ _ hk, h.keep _ _ hk]
        rfl
      · rw [h.const _ (fun d : Fin R => y.1 d) (fun d hd => hcond d (Or.inl hd)) ⟨d, hd⟩ hk,
          Pi.single_eq_of_ne (by omega), zero_add]
    · simp only [extendZero, dif_neg hd, add_zero]
      rw [Pi.single_eq_of_ne (show d ≠ c by omega)]
  · show extendZero R (fderiv ℝ ψ (fun d : Fin R => (Pi.single c a + y.1 : ℕ → ℝ) d)
        fun d : Fin R => (Pi.single c b + y.2 : ℕ → ℝ) d) d =
      (Pi.single c b : ℕ → ℝ) d +
        extendZero R (fderiv ℝ ψ (fun d : Fin R => y.1 d) fun d : Fin R => y.2 d) d
    by_cases hd : d < R
    · simp only [extendZero, dif_pos hd]
      rcases lt_or_ge d k with hk | hk
      · rw [h.fderiv_keep hψ _ _ (c := ⟨d, hd⟩) hk, h.fderiv_keep hψ _ _ (c := ⟨d, hd⟩) hk]
        rfl
      · rw [h.fderiv_const hψ (p' := fun d : Fin R => y.1 d) (u' := fun d : Fin R => y.2 d)
          hcond (c := ⟨d, hd⟩) hk, Pi.single_eq_of_ne (by omega), zero_add]
    · simp only [extendZero, dif_neg hd, add_zero]
      rw [Pi.single_eq_of_ne (show d ≠ c by omega)]

end IsCollarMap

end FurtherNotions.LinkBundle
