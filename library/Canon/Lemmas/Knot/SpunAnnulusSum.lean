/-
The sum of a knot with its reversed mirror image cobounds an embedded annulus with a round circle.
-/
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Knot.SliceSum
import Canon.Lemmas.Knot.SpunAnnulus
import Canon.Lemmas.Knot.StandardCap.Ambient
import Canon.Lemmas.Knot.TopStandardCap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The spun annulus of a sum of a knot with its reversed mirror image

A knot of `ℝ³` in *top-standard position* is the unit circle of the plane `z = 0` except on a
window `b₁ < sin s < b₂` of its left half, with `0 < b₁ < b₂ < 1`, where it stays in a slab
`-r₀ < x < 0` with `r₀ < 1`.  Such a knot is right-capped; its reflection in the plane `x = 0`,
run backwards, is left-capped and represents the reversed mirror image, and the sum of the two is
the closed curve made of the left half of the knot and of the mirror image of that arc.  The
spun annulus of the arc (`Knot.Annulus.SpinArc.exists_annulus`) is then an embedded annulus in
`ℝ³ × [0, 1]` from the sum to a round circle.

No concordance is mentioned in this file: the annulus is given as a map of the plane with the
seven properties that make a concordance.

## Main results

* `Knot.Annulus.exists_spinArc`: the arc functions of a knot in top-standard position.
* `Knot.exists_isSumPosition_of_topStandard`: its sum with its reflection, by the arc functions.
* `Knot.exists_annulus_of_topStandard`: the sum of a knot in top-standard position and its
  reflection cobounds a collared embedded annulus in `ℝ³ × [0, 1]` with a knot isotopic to the
  unknot.
* `Knot.exists_annulus_mirror_reverse`: every knot of `ℝ³` has a connected sum with its reversed
  mirror image that cobounds such an annulus with a knot isotopic to the unknot.
-/

open scoped ContDiff Topology Manifold

namespace Knot

namespace Annulus

section Arc

/-- The parameter of the point of the left half of the unit circle whose sine is `B`. -/
noncomputable def arcParam (B : ℝ) : ℝ := Real.pi - Real.arcsin B

/-- The sine of the parameter with sine `B` is `B`. -/
theorem sin_arcParam {B : ℝ} (hB : |B| ≤ 1) : Real.sin (arcParam B) = B := by
  rw [arcParam, Real.sin_pi_sub, Real.sin_arcsin (neg_le_of_abs_le hB) (le_of_abs_le hB)]

/-- The cosine of the parameter with sine `B` is `-√(1 - B²)`: the point lies on the left half of
the circle. -/
theorem cos_arcParam (B : ℝ) : Real.cos (arcParam B) = -Real.sqrt (1 - B ^ 2) := by
  rw [arcParam, Real.cos_pi_sub, Real.cos_arcsin]

/-- The parameter with sine `B` depends smoothly on `B` in `(-1, 1)`. -/
theorem contDiffAt_arcParam {B : ℝ} (hB : |B| < 1) : ContDiffAt ℝ ∞ arcParam B := by
  have h := abs_lt.1 hB
  exact contDiffAt_const.sub (Real.contDiffAt_arcsin (by linarith) (by linarith))

/-- A periodic curve takes at a parameter of the left half of the circle the same value as at the
standard parameter with the same sine. -/
theorem apply_eq_apply_arcParam
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {s : ℝ}
    (hs : Real.cos s ≤ 0) : k 0 s = k 0 (arcParam (Real.sin s)) := by
  have hc : Real.cos s = Real.cos (arcParam (Real.sin s)) := by
    rw [cos_arcParam, ← Real.cos_sq', Real.sqrt_sq_eq_abs, abs_of_nonpos hs, neg_neg]
  have hsin : Real.sin s = Real.sin (arcParam (Real.sin s)) :=
    (sin_arcParam (Real.abs_sin_le_one s)).symm
  obtain ⟨n, hn⟩ := exists_int_sub_eq_of_cos_eq_of_sin_eq hc hsin
  have h1 : s = arcParam (Real.sin s) + n * (2 * Real.pi) := by linarith
  calc k 0 s = k 0 (arcParam (Real.sin s) + n * (2 * Real.pi)) := by rw [← h1]
    _ = k 0 (arcParam (Real.sin s)) := (k.periodic 0).int_mul n _

/-- A function given by a smooth formula on a window inside `(0, 1)` and by another one outside
is smooth when the two formulas agree on the rest of `(-1, 1)`. -/
theorem contDiff_ite_window {b₁ b₂ : ℝ} {g h : ℝ → ℝ} (hb₁ : 0 < b₁) (hb₂ : b₂ < 1)
    (hg : ∀ B, |B| < 1 → ContDiffAt ℝ ∞ g B) (hh : ContDiff ℝ ∞ h)
    (hgh : ∀ B, |B| < 1 → ¬(b₁ < B ∧ B < b₂) → g B = h B) :
    ContDiff ℝ ∞ (fun B => if b₁ < B ∧ B < b₂ then g B else h B) := by
  rw [contDiff_iff_contDiffAt]
  intro B
  by_cases hB : |B| < 1
  · refine (hg B hB).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hB] with B' hB'
    by_cases hw : b₁ < B' ∧ B' < b₂
    · rw [if_pos hw]
    · rw [if_neg hw, hgh B' hB' hw]
  · refine hh.contDiffAt.congr_of_eventuallyEq ?_
    rcases le_abs.1 (not_lt.1 hB) with h1 | h1
    · filter_upwards [Ioi_mem_nhds (show b₂ < B by linarith)] with B' hB'
      rw [if_neg (fun hw => absurd hw.2 (not_lt.2 (le_of_lt hB')))]
    · filter_upwards [Iio_mem_nhds (show B < b₁ by linarith)] with B' hB'
      rw [if_neg (fun hw => absurd hw.1 (not_lt.2 (le_of_lt hB')))]

/-- **The arc of a knot in top-standard position.**  A knot that is the unit circle of the plane
`z = 0` except on a window `b₁ < sin s < b₂` of its left half, where it stays in the slab
`-r₀ < x < 0`, has arc functions as in `Knot.Annulus.SpinArc`: on its left half it is
`s ↦ (Ξ (sin s) cos s, Y (sin s), Z (sin s))`. -/
theorem exists_spinArc (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {b₁ b₂ r₀ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hb₂ : b₂ < 1) (hr₀ : 0 < r₀) (hr₁ : r₀ < 1)
    (hstd : ∀ s, ¬(Real.cos s < 0 ∧ b₁ < Real.sin s ∧ Real.sin s < b₂) → k 0 s = unknotCurve s)
    (hslab : ∀ s, Real.cos s < 0 → b₁ < Real.sin s → Real.sin s < b₂ →
      -r₀ < (k 0 s) 0 ∧ (k 0 s) 0 < 0) :
    ∃ Ξ Y Z : ℝ → ℝ, SpinArc Ξ Y Z b₁ b₂ r₀ ∧ ∀ s, Real.cos s ≤ 0 →
      k 0 s = !₂[Ξ (Real.sin s) * Real.cos s, Y (Real.sin s), Z (Real.sin s)] := by
  classical
  have hwin : ∀ B, b₁ < B → B < b₂ → |B| < 1 := fun B h1 h2 =>
    abs_lt.2 ⟨by linarith, by linarith⟩
  have hsq : ∀ B, |B| < 1 → 0 < Real.sqrt (1 - B ^ 2) := fun B hB =>
    Real.sqrt_pos.2 (one_sub_sq_pos hB)
  have hout : ∀ B, |B| ≤ 1 → ¬(b₁ < B ∧ B < b₂) →
      k 0 (arcParam B) = !₂[-Real.sqrt (1 - B ^ 2), B, 0] := by
    intro B hB hw
    rw [hstd (arcParam B) (by rw [sin_arcParam hB]; exact fun h => hw h.2), unknotCurve,
      cos_arcParam, sin_arcParam hB]
  have hin : ∀ B, b₁ < B → B < b₂ →
      -r₀ < (k 0 (arcParam B)) 0 ∧ (k 0 (arcParam B)) 0 < 0 := by
    intro B h1 h2
    have hB := hwin B h1 h2
    have hs := sin_arcParam hB.le
    exact hslab (arcParam B) (by rw [cos_arcParam]; linarith [hsq B hB]) (by rw [hs]; exact h1)
      (by rw [hs]; exact h2)
  -- the three arc functions
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ : ℝ → ℝ, Ξ = fun B =>
      if b₁ < B ∧ B < b₂ then -(k 0 (arcParam B)) 0 / Real.sqrt (1 - B ^ 2) else 1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ → ℝ, Y = fun B =>
      if b₁ < B ∧ B < b₂ then (k 0 (arcParam B)) 1 else B := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ → ℝ, Z = fun B =>
      if b₁ < B ∧ B < b₂ then (k 0 (arcParam B)) 2 else 0 := ⟨_, rfl⟩
  have hcoord : ∀ (i : Fin 3) (B : ℝ), |B| < 1 →
      ContDiffAt ℝ ∞ (fun B => (k 0 (arcParam B)) i) B := fun i B hB =>
    (contDiff_euclidean.1 (k.contDiff 0) i).contDiffAt.comp B (contDiffAt_arcParam hB)
  have hsmΞ : ContDiff ℝ ∞ Ξ := by
    rw [hΞ]
    refine contDiff_ite_window hb₁ hb₂ (fun B hB => ?_) contDiff_const (fun B hB hw => ?_)
    · refine ((hcoord 0 B hB).neg).div ?_ (hsq B hB).ne'
      exact (contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt (one_sub_sq_pos hB).ne'
    · rw [hout B hB.le hw]
      have := (hsq B hB).ne'
      simp only [Matrix.cons_val_zero, neg_neg]
      field_simp
  have hsmY : ContDiff ℝ ∞ Y := by
    rw [hY]
    refine contDiff_ite_window hb₁ hb₂ (fun B hB => hcoord 1 B hB) contDiff_id (fun B hB hw => ?_)
    rw [hout B hB.le hw]
    simp
  have hsmZ : ContDiff ℝ ∞ Z := by
    rw [hZ]
    refine contDiff_ite_window hb₁ hb₂ (fun B hB => hcoord 2 B hB) contDiff_const
      (fun B hB hw => ?_)
    rw [hout B hB.le hw]
    simp
  have hpos : ∀ B, 0 < Ξ B := by
    intro B
    rw [hΞ]
    by_cases hw : b₁ < B ∧ B < b₂
    · simp only [if_pos hw]
      exact div_pos (neg_pos.2 (hin B hw.1 hw.2).2) (hsq B (hwin B hw.1 hw.2))
    · simp only [if_neg hw]
      exact one_pos
  -- the knot on its left half
  have key : ∀ s, Real.cos s ≤ 0 →
      k 0 s = !₂[Ξ (Real.sin s) * Real.cos s, Y (Real.sin s), Z (Real.sin s)] := by
    intro s hs
    by_cases hw : b₁ < Real.sin s ∧ Real.sin s < b₂
    · have hB := hwin _ hw.1 hw.2
      have hc : Real.cos s = -Real.sqrt (1 - Real.sin s ^ 2) := by
        rw [← Real.cos_sq', Real.sqrt_sq_eq_abs, abs_of_nonpos hs, neg_neg]
      have hne := (hsq _ hB).ne'
      have e0 : Ξ (Real.sin s) * Real.cos s = (k 0 (arcParam (Real.sin s))) 0 := by
        rw [hΞ]
        simp only [if_pos hw]
        rw [hc]
        field_simp
      have e1 : Y (Real.sin s) = (k 0 (arcParam (Real.sin s))) 1 := by
        rw [hY]
        simp only [if_pos hw]
      have e2 : Z (Real.sin s) = (k 0 (arcParam (Real.sin s))) 2 := by
        rw [hZ]
        simp only [if_pos hw]
      rw [e0, e1, e2, apply_eq_apply_arcParam k hs]
      ext i
      fin_cases i <;> rfl
    · rw [hstd s (fun h => hw h.2), unknotCurve, hΞ, hY, hZ]
      simp only [if_neg hw, one_mul]
  have keyB : ∀ B, |B| ≤ 1 →
      k 0 (arcParam B) = !₂[-(Ξ B * Real.sqrt (1 - B ^ 2)), Y B, Z B] := by
    intro B hB
    have h := key (arcParam B) (by rw [cos_arcParam]; linarith [Real.sqrt_nonneg (1 - B ^ 2)])
    rw [sin_arcParam hB, cos_arcParam, mul_neg] at h
    exact h
  refine ⟨Ξ, Y, Z, ⟨hsmΞ, hsmY, hsmZ, hpos, hb₁, hb, hb₂, hr₀, hr₁, ?_, ?_, ?_, ?_⟩, key⟩
  · -- standard outside the window
    intro B hw
    rw [hΞ, hY, hZ]
    simp only [if_neg hw, and_self]
  · -- the slab
    intro B h1 h2
    have hB := hwin B h1 h2
    have hx := hin B h1 h2
    have hne := (hsq B hB).ne'
    have h3 : Ξ B ^ 2 * (1 - B ^ 2) = (k 0 (arcParam B)) 0 ^ 2 := by
      rw [hΞ]
      simp only [if_pos (And.intro h1 h2)]
      rw [div_pow, Real.sq_sqrt (one_sub_sq_pos hB).le, neg_sq]
      field_simp [(one_sub_sq_pos hB).ne']
    rw [h3]
    nlinarith [hx.1, hx.2]
  · -- injectivity
    intro B B' hB hB' hΞe hYe hZe
    have h1 : Ξ B * Real.sqrt (1 - B ^ 2) = Ξ B' * Real.sqrt (1 - B' ^ 2) := by
      have e1 : (Ξ B * Real.sqrt (1 - B ^ 2)) ^ 2 = (Ξ B' * Real.sqrt (1 - B' ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (one_sub_sq_nonneg hB),
          Real.sq_sqrt (one_sub_sq_nonneg hB'), hΞe]
      exact (pow_left_inj₀ (mul_nonneg (hpos B).le (Real.sqrt_nonneg _))
        (mul_nonneg (hpos B').le (Real.sqrt_nonneg _)) two_ne_zero).1 e1
    have h2 : k 0 (arcParam B) = k 0 (arcParam B') := by
      rw [keyB B hB, keyB B' hB', h1, hYe, hZe]
    obtain ⟨n, hn⟩ := (k.injective h2).2
    have h3 : arcParam B = arcParam B' + n * (2 * Real.pi) := by linarith
    have h4 : Real.sin (arcParam B) = Real.sin (arcParam B') := by
      rw [h3, Real.sin_add_int_mul_two_pi]
    rwa [sin_arcParam hB, sin_arcParam hB'] at h4
  · -- regularity
    intro B hB hY0 hZ0 h0
    rcases lt_or_eq_of_le hB with hlt | heq
    · have hsin : Real.sin (arcParam B) = B := sin_arcParam hB
      have hcos : Real.cos (arcParam B) = -Real.sqrt (1 - B ^ 2) := cos_arcParam B
      have hcneg : Real.cos (arcParam B) < 0 := by rw [hcos]; linarith [hsq B hlt]
      have hcsq : Real.cos (arcParam B) ^ 2 = 1 - B ^ 2 := by rw [Real.cos_sq', hsin]
      have hev : k 0 =ᶠ[𝓝 (arcParam B)] fun s =>
          (!₂[Ξ (Real.sin s) * Real.cos s, Y (Real.sin s), Z (Real.sin s)] :
            EuclideanSpace ℝ (Fin 3)) := by
        filter_upwards [(isOpen_lt Real.continuous_cos continuous_const).mem_nhds hcneg] with s hs
        exact key s (le_of_lt hs)
      have hdΞ : HasDerivAt (fun s => Ξ (Real.sin s)) (deriv Ξ B * Real.cos (arcParam B))
          (arcParam B) := by
        have h := (hsmΞ.differentiable (by simp) (Real.sin (arcParam B))).hasDerivAt.comp
          (arcParam B) (Real.hasDerivAt_sin (arcParam B))
        rw [hsin] at h
        exact h
      have hdY : HasDerivAt (fun s => Y (Real.sin s)) (deriv Y B * Real.cos (arcParam B))
          (arcParam B) := by
        have h := (hsmY.differentiable (by simp) (Real.sin (arcParam B))).hasDerivAt.comp
          (arcParam B) (Real.hasDerivAt_sin (arcParam B))
        rw [hsin] at h
        exact h
      have hdZ : HasDerivAt (fun s => Z (Real.sin s)) (deriv Z B * Real.cos (arcParam B))
          (arcParam B) := by
        have h := (hsmZ.differentiable (by simp) (Real.sin (arcParam B))).hasDerivAt.comp
          (arcParam B) (Real.hasDerivAt_sin (arcParam B))
        rw [hsin] at h
        exact h
      have hd : HasDerivAt (fun s =>
          (!₂[Ξ (Real.sin s) * Real.cos s, Y (Real.sin s), Z (Real.sin s)] :
            EuclideanSpace ℝ (Fin 3)))
          (!₂[deriv Ξ B * Real.cos (arcParam B) * Real.cos (arcParam B) +
            Ξ B * (-Real.sin (arcParam B)), deriv Y B * Real.cos (arcParam B),
            deriv Z B * Real.cos (arcParam B)]) (arcParam B) := by
        rw [hasDerivAt_euclidean_iff]
        intro i
        fin_cases i
        · have h : HasDerivAt (fun s => Ξ (Real.sin s) * Real.cos s)
              (deriv Ξ B * Real.cos (arcParam B) * Real.cos (arcParam B) +
                Ξ (Real.sin (arcParam B)) * (-Real.sin (arcParam B))) (arcParam B) :=
            hdΞ.mul (Real.hasDerivAt_cos (arcParam B))
          rw [hsin] at h
          simpa [hsin] using h
        · simpa using hdY
        · simpa using hdZ
      apply k.deriv_ne_zero 0 (arcParam B)
      rw [hev.deriv_eq, hd.deriv, hY0, hZ0, hsin]
      have e : deriv Ξ B * Real.cos (arcParam B) * Real.cos (arcParam B) + Ξ B * -B = 0 := by
        have : deriv Ξ B * Real.cos (arcParam B) * Real.cos (arcParam B) =
            deriv Ξ B * (1 - B ^ 2) := by rw [mul_assoc, ← sq, hcsq]
        rw [this]
        linarith
      rw [e]
      ext i
      fin_cases i <;> simp
    · have hB2 : B ^ 2 = 1 := by rw [← sq_abs, heq, one_pow]
      have h1 : Ξ B * B = 0 := by
        have : (1 : ℝ) - B ^ 2 = 0 := by rw [hB2]; ring
        rw [this, mul_zero, sub_zero] at h0
        exact h0
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact (hpos B).ne' h2
      · rw [h2] at hB2
        norm_num at hB2

end Arc

section Sum

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A smooth map of the plane into a product `E × ℝ` is smooth for the product manifold
structures. -/
theorem contMDiff_of_contDiff {F : ℝ × ℝ → E × ℝ} (hF : ContDiff ℝ ∞ F) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) ∞ F :=
  (Link.contMDiff_prod_iff_contDiff.2 (contDiff_fst.comp hF)).prodMk
    (Link.contMDiff_prod_iff_contDiff.2 (contDiff_snd.comp hF))

/-- A map of the plane into a product `E × ℝ` with injective Fréchet derivative has injective
differential for the product manifold structures. -/
theorem injective_mfderiv_of_injective_fderiv {F : ℝ × ℝ → E × ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) (h : Function.Injective (fderiv ℝ F p)) :
    Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) F p) := by
  have e1 : HasFDerivAt (fun q => (F q).1) ((ContinuousLinearMap.fst ℝ E ℝ).comp (fderiv ℝ F p))
      p := (ContinuousLinearMap.fst ℝ E ℝ).hasFDerivAt.comp p hF.hasFDerivAt
  have e2 : HasFDerivAt (fun q => (F q).2) ((ContinuousLinearMap.snd ℝ E ℝ).comp (fderiv ℝ F p))
      p := (ContinuousLinearMap.snd ℝ E ℝ).hasFDerivAt.comp p hF.hasFDerivAt
  have m1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (fun q => (F q).1) p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact e1.differentiableAt.mdifferentiableAt
  have m2 : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q => (F q).2) p := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact e2.differentiableAt.mdifferentiableAt
  have d1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (fun q => (F q).1) p =
      (ContinuousLinearMap.fst ℝ E ℝ).comp (fderiv ℝ F p) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact e1.fderiv
  have d2 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q => (F q).2) p =
      (ContinuousLinearMap.snd ℝ E ℝ).comp (fderiv ℝ F p) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact e2.fderiv
  have h3 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) F p =
      (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) (fun q => (F q).1) p).prod
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) (fun q => (F q).2) p) :=
    mfderiv_prodMk m1 m2
  rw [h3, d1, d2]
  intro v w hvw
  exact h (Prod.ext (congrArg Prod.fst hvw) (congrArg Prod.snd hvw))

end Sum

end Annulus

open Annulus in
/-- **The sum of a top-standard knot and its reflection.**  It is made of the arc of the knot on
the left of the plane `x = 0` and the mirror image of that arc. -/
theorem exists_isSumPosition_of_topStandard
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {b₁ b₂ r₀ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hb₂ : b₂ < 1)
    (hstd : ∀ s, ¬(Real.cos s < 0 ∧ b₁ < Real.sin s ∧ Real.sin s < b₂) → k 0 s = unknotCurve s)
    (hslab : ∀ s, Real.cos s < 0 → b₁ < Real.sin s → Real.sin s < b₂ →
      -r₀ < (k 0 s) 0 ∧ (k 0 s) 0 < 0)
    {Ξ Y Z : ℝ → ℝ} (key : ∀ s, Real.cos s ≤ 0 →
      k 0 s = !₂[Ξ (Real.sin s) * Real.cos s, Y (Real.sin s), Z (Real.sin s)]) :
    ∃ S : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1,
      IsSumPosition (k 0) (SliceSum.reflect k 0) (S 0) ∧
      ∀ t, S 0 t = !₂[Ξ (Real.sin t) * Real.cos t, Y (Real.sin t), Z (Real.sin t)] := by
  -- the knot is right-capped
  have hcap : IsRightCapped (k 0) := by
    refine ⟨-Real.sqrt (1 - b₂ ^ 2), ?_, fun t ht => ?_, fun t ht => ?_⟩
    · exact neg_lt_zero.2 (Real.sqrt_pos.2 (by nlinarith))
    · refine hstd t (fun hw => ?_)
      have h3 : -Real.cos t < Real.sqrt (1 - b₂ ^ 2) := by linarith
      have h4 := (Real.lt_sqrt (by linarith [hw.1])).1 h3
      nlinarith [Real.sin_sq_add_cos_sq t, hw.2.1, hw.2.2]
    · by_cases hw : b₁ < Real.sin t ∧ Real.sin t < b₂
      · exact (hslab t ht hw.1 hw.2).2
      · rw [hstd t (fun h => hw h.2)]
        exact ht
  obtain ⟨S, hS, hsum⟩ := exists_isSumPosition_of_capped k (SliceSum.reflect k) hcap
    (SliceSum.isLeftCapped_reflect hcap)
  have hSform : ∀ t, S 0 t =
      !₂[Ξ (Real.sin t) * Real.cos t, Y (Real.sin t), Z (Real.sin t)] := by
    intro t
    rw [hS]
    split_ifs with hc
    · exact key t hc
    · rw [SliceSum.reflect_apply,
        key (Real.pi - t) (by rw [Real.cos_pi_sub]; linarith [not_le.1 hc]), Real.sin_pi_sub,
        Real.cos_pi_sub]
      ext i
      fin_cases i <;> simp
  exact ⟨S, hsum, hSform⟩

open Annulus in
/-- **The spun annulus of a knot in top-standard position.**  Let the knot `k` be the unit circle
of the plane `z = 0` except on a window `b₁ < sin s < b₂` of its left half, where it stays in the
slab `-r₀ < x < 0`, with `0 < b₁ < b₂ < 1` and `0 < r₀ < 1`.  Then the sum `S` of `k` and its
reflection in the plane `x = 0` cobounds with a knot isotopic to the unknot, a round circle, a
collared annulus embedded in `ℝ³ × [0, 1]`: the arc of `k` on the left of the plane, spun about
the plane in `ℝ³ × ℝ`. -/
theorem exists_annulus_of_topStandard
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
    {b₁ b₂ r₀ : ℝ} (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hb₂ : b₂ < 1) (hr₀ : 0 < r₀) (hr₁ : r₀ < 1)
    (hstd : ∀ s, ¬(Real.cos s < 0 ∧ b₁ < Real.sin s ∧ Real.sin s < b₂) → k 0 s = unknotCurve s)
    (hslab : ∀ s, Real.cos s < 0 → b₁ < Real.sin s → Real.sin s < b₂ →
      -r₀ < (k 0 s) 0 ∧ (k 0 s) 0 < 0) :
    ∃ (S L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ),
      IsSumPosition (k 0) (SliceSum.reflect k 0) (S 0) ∧ L'.IsotopicB unknot ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ)) ∞ F ∧
      (∀ t u, F (t + 2 * Real.pi, u) = F (t, u)) ∧
      (∃ ε > 0, ∀ t u, u < ε → F (t, u) = (S 0 t, u)) ∧
      (∃ ε > 0, ∀ t u, 1 - ε < u → F (t, u) = (L' 0 t, u)) ∧
      (∀ t u, 0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1) ∧
      (∀ s t u v, F (s, u) = F (t, v) → u = v ∧ ∃ n : ℤ, s - t = n * (2 * Real.pi)) ∧
      ∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ)) F p) := by
  obtain ⟨Ξ, Y, Z, hA, key⟩ := exists_spinArc k hb₁ hb hb₂ hr₀ hr₁ hstd hslab
  obtain ⟨F, r, hr, hF, hper, ⟨ε₀, hε₀, h0⟩, ⟨ε₁, hε₁, h1⟩, hheight, hinj, hfd, -⟩ :=
    hA.exists_annulus
  obtain ⟨S, hsum, hSform⟩ :=
    exists_isSumPosition_of_topStandard k hb₁ hb hb₂ hstd hslab key
  obtain ⟨L', hL', hL'f⟩ := Link.exists_isotopic_smul unknot hr
  have hL'form : ∀ t, L' 0 t = !₂[r * Real.cos t, r * Real.sin t, 0] := by
    intro t
    rw [hL'f]
    ext i
    fin_cases i <;> simp [unknot, unknotCurve]
  exact ⟨S, L', F, hsum, hL'.symm, contMDiff_of_contDiff hF, hper,
    ⟨ε₀, hε₀, fun t u hu => by rw [h0 t u hu, hSform]⟩,
    ⟨ε₁, hε₁, fun t u hu => by rw [h1 t u hu, hL'form]⟩, hheight, hinj,
    fun p => injective_mfderiv_of_injective_fderiv (hF.differentiable (by simp) p) (hfd p)⟩

/-- **The sum of a knot with its reversed mirror image bounds a spun annulus.**  Every knot `K`
of `ℝ³` has a connected sum `S` with its reversed mirror image that cobounds with a knot `L'`
isotopic to the unknot a collared annulus embedded in `ℝ³ × [0, 1]`: a smooth map `F` of the
plane, periodic in its first variable, which is the product over `S` near and below the level
`0` and the product over `L'` near and above the level `1`, keeps the heights of the levels
`0 < u < 1` in `(0, 1)`, is injective modulo the period and has injective differential. -/
theorem exists_annulus_mirror_reverse
    (K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (S L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1)
      (F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ),
      IsConnectedSum K K.mirror.reverse S ∧ L'.IsotopicB unknot ∧
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ)) ∞ F ∧
      (∀ t u, F (t + 2 * Real.pi, u) = F (t, u)) ∧
      (∃ ε > 0, ∀ t u, u < ε → F (t, u) = (S 0 t, u)) ∧
      (∃ ε > 0, ∀ t u, 1 - ε < u → F (t, u) = (L' 0 t, u)) ∧
      (∀ t u, 0 < u → u < 1 → 0 < (F (t, u)).2 ∧ (F (t, u)).2 < 1) ∧
      (∀ s t u v, F (s, u) = F (t, v) → u = v ∧ ∃ n : ℤ, s - t = n * (2 * Real.pi)) ∧
      ∀ p, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))
        (𝓘(ℝ, EuclideanSpace ℝ (Fin 3)).prod 𝓘(ℝ, ℝ)) F p) := by
  obtain ⟨k, b₁, b₂, r₀, hk, hb₁, hb, hb₂, hr₀, hr₁, hstd, hslab⟩ := exists_isotopic_topStandard K
  obtain ⟨S, L', F, hsum, hL', h⟩ := exists_annulus_of_topStandard k hb₁ hb hb₂ hr₀ hr₁ hstd hslab
  exact ⟨S, L', F, (IsConnectedSum.of_isSumPosition hsum).congr hk
    ((SliceSum.reflect_isotopic k).trans hk.mirror.reverse) (Link.IsotopicB.refl S), hL', h⟩

end Knot
