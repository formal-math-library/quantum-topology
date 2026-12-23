/-
The rate at which the integrals of the cut-off pictures of a Morse knot converge.
-/
import Canon.Lemmas.Kontsevich.Invariance.VariationProof
import Canon.Lemmas.Kontsevich.Invariance.WordContinuous
import Canon.Lemmas.Kontsevich.Invariance.RateVariation
import Canon.Lemmas.Kontsevich.Invariance.TruncRegular
import Canon.Lemmas.Kontsevich.Invariance.WordIntegrable
import Canon.Lemmas.Kontsevich.Invariance.FamilyBasic
import Canon.Lemmas.ChordDiagram.Degree
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# The rate of convergence of the cut-off integrals

The picture of a Morse knot is cut off at the distance `η` from its critical levels
(`Picture.trunc`, `Picture.truncFamily`).  In the size `η` of the cut the cut-off pictures form
a regular family, so that a linear functional of the part of degree `m` of their integral is a
continuous function of `η` which, off a finite set of sizes, has the boundary terms of the
variation as its derivative.  These are at most `C η ^ (-3/4)`, and the integrals of the
cut-offs converge to the integral of the picture as `η` decreases to zero.  Hence the integral
of the picture and that of its cut-off of size `η` differ by at most `4 C η ^ (1/4)`, with a
constant that is uniform over a compact interval of times of a family.

## Main results

* `Kontsevich.Invariance.norm_sub_le_of_norm_deriv_le_rpow`,
  `Kontsevich.Invariance.norm_sub_le_of_norm_deriv_le_rpow_of_tendsto`: a function of one
  variable whose derivative is at most `C s ^ (-3/4)` off a countable set.
* `Kontsevich.Invariance.Picture.apply_term`: a linear functional on the part of degree `m` of
  the integral of a picture.
* `Kontsevich.Invariance.Picture.IsMorseLike.norm_apply_term_sub_le`: the rate for one picture.
* `Kontsevich.Invariance.PictureFamily.IsMorseLikeOn.exists_rate`: the rate along a family.
-/

open MeasureTheory ChordDiagram Set Filter Topology

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### A function whose derivative is at most `C s ^ (-3/4)` -/

/-- A continuous function on an interval `(0, η₀)` which off a countable set has a derivative of
norm at most `C s ^ (-3/4)` changes by at most `4 C (y ^ (1/4) - x ^ (1/4))` between two points
`x ≤ y` of the interval. -/
theorem norm_sub_le_of_norm_deriv_le_rpow {g g' : ℝ → ℂ} {T : Set ℝ} (hT : T.Countable)
    {C η₀ : ℝ} (hc : ContinuousOn g (Ioo 0 η₀))
    (hd : ∀ s ∈ Ioo 0 η₀, s ∉ T → HasDerivAt g (g' s) s)
    (hb : ∀ s ∈ Ioo 0 η₀, ‖g' s‖ ≤ C * s ^ (-(3 / 4) : ℝ)) {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) (hy : y < η₀) :
    ‖g y - g x‖ ≤ 4 * C * (y ^ (1 / 4 : ℝ) - x ^ (1 / 4 : ℝ)) := by
  have hsub : ∀ t, t ∈ Ioc x y → t ∈ Ioo 0 η₀ := fun t ht =>
    ⟨hx.trans ht.1, ht.2.trans_lt hy⟩
  have h0 : (0 : ℝ) ∉ uIcc x y := by
    rw [uIcc_of_le hxy]
    exact fun h => absurd h.1 (not_le.2 hx)
  have hbnd : IntervalIntegrable (fun t : ℝ => C * t ^ (-(3 / 4) : ℝ)) volume x y :=
    (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul C
  have hae : ∀ᵐ t ∂volume, t ∈ Ioc x y → ‖deriv g t‖ ≤ C * t ^ (-(3 / 4) : ℝ) := by
    filter_upwards [hT.ae_notMem volume] with t ht htI
    rw [(hd t (hsub t htI) ht).deriv]
    exact hb t (hsub t htI)
  have hint : IntervalIntegrable (deriv g) volume x y := by
    refine hbnd.mono_fun' (measurable_deriv g).aestronglyMeasurable ?_
    rw [uIoc_of_le hxy]
    exact (ae_restrict_iff' measurableSet_Ioc).2 hae
  have hftc : ∫ t in x..y, deriv g t = g y - g x := by
    refine integral_eq_of_hasDerivAt_off_countable_of_le g (deriv g) hxy hT
      (hc.mono fun t ht => ⟨hx.trans_le ht.1, ht.2.trans_lt hy⟩) (fun t ht => ?_) hint
    exact (hd t ⟨hx.trans ht.1.1, ht.1.2.trans hy⟩ ht.2).differentiableAt.hasDerivAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le hxy hae hbnd
  rw [hftc, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(3 / 4)))] at hle
  have he : (-(3 / 4) + 1 : ℝ) = 1 / 4 := by norm_num
  rw [he] at hle
  calc ‖g y - g x‖ ≤ C * ((y ^ (1 / 4 : ℝ) - x ^ (1 / 4 : ℝ)) / (1 / 4)) := hle
    _ = 4 * C * (y ^ (1 / 4 : ℝ) - x ^ (1 / 4 : ℝ)) := by ring

/-- If moreover the function has a limit at `0` from the right, its values differ from the limit
by at most `4 C y ^ (1/4)`. -/
theorem norm_sub_le_of_norm_deriv_le_rpow_of_tendsto {g g' : ℝ → ℂ} {T : Set ℝ}
    (hT : T.Countable) {C η₀ : ℝ} (hc : ContinuousOn g (Ioo 0 η₀))
    (hd : ∀ s ∈ Ioo 0 η₀, s ∉ T → HasDerivAt g (g' s) s)
    (hb : ∀ s ∈ Ioo 0 η₀, ‖g' s‖ ≤ C * s ^ (-(3 / 4) : ℝ)) {G₀ : ℂ}
    (hlim : Tendsto g (𝓝[>] 0) (𝓝 G₀)) {y : ℝ} (hy0 : 0 < y) (hy : y < η₀) :
    ‖G₀ - g y‖ ≤ 4 * C * y ^ (1 / 4 : ℝ) := by
  have h1 : Tendsto (fun x => ‖g y - g x‖) (𝓝[>] 0) (𝓝 ‖g y - G₀‖) :=
    (tendsto_const_nhds.sub hlim).norm
  have h2 : Tendsto (fun x : ℝ => 4 * C * (y ^ (1 / 4 : ℝ) - x ^ (1 / 4 : ℝ))) (𝓝[>] 0)
      (𝓝 (4 * C * (y ^ (1 / 4 : ℝ) - 0))) := by
    have h3 : Tendsto (fun x : ℝ => x ^ (1 / 4 : ℝ)) (𝓝 0) (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
      (Real.continuousAt_rpow_const 0 (1 / 4) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at h3
    exact (tendsto_const_nhds.sub (h3.mono_left nhdsWithin_le_nhds)).const_mul _
  have h4 : ∀ᶠ x in 𝓝[>] (0 : ℝ), ‖g y - g x‖ ≤ 4 * C * (y ^ (1 / 4 : ℝ) - x ^ (1 / 4 : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT hy0] with x hx
    exact norm_sub_le_of_norm_deriv_le_rpow hT hc hd hb hx.1 hx.2.le hy
  have h5 := le_of_tendsto_of_tendsto h1 h2 h4
  rw [sub_zero] at h5
  rw [norm_sub_rev]
  exact h5

/-! ### The part of degree `m` of the integral under a linear functional -/

/-- A linear functional on the part of degree `m` of the integral of a picture: the sum over the
words of the sign times the iterated integral times the value on the class of the diagram. -/
theorem Picture.apply_term (M : Picture) (m : ℕ) (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) :
    ℓ (M.term m) = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
      ∑ w : Fin m → Fin M.c × Fin M.c,
        if ∀ j, (w j).1 < (w j).2 then
          ((wordSign M.up w : ℤ) : ℂ) * M.wordIntegral w *
            ℓ (ReducedSpace.of ℂ (wordDiagram M.up w))
        else 0 := by
  unfold Picture.term
  rw [map_smul, map_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  split_ifs
  · rw [map_smul, smul_eq_mul]
  · rw [map_zero]

/-- A family which is regular over a set of parameters is regular over every smaller set. -/
theorem PictureFamily.IsRegularOn.mono {Q : PictureFamily} {U V : Set ℝ} (h : Q.IsRegularOn U)
    (hVU : V ⊆ U) : Q.IsRegularOn V where
  lo_lt_hi ξ hξ := h.lo_lt_hi ξ (hVU hξ)
  smooth_lo e := (h.smooth_lo e).mono hVU
  smooth_hi e := (h.smooth_hi e).mono hVU
  smooth e := by
    obtain ⟨W, hW, hsub, hsm⟩ := h.smooth e
    exact ⟨W, hW, fun p hp => hsub ⟨hVU hp.1, hp.2⟩, hsm⟩
  pos_ne ξ hξ := h.pos_ne ξ (hVU hξ)

/-- End levels which keep their order over a set of parameters keep it over every smaller
set. -/
theorem PictureFamily.HasConstantOrderOn.mono {Q : PictureFamily} {U V : Set ℝ}
    (h : Q.HasConstantOrderOn U) (hVU : V ⊆ U) : Q.HasConstantOrderOn V := by
  intro e f
  obtain ⟨h1, h2, h3⟩ := h e f
  have k : ∀ {p : ℝ → Prop}, (∀ ξ ∈ U, p ξ) → ∀ ξ ∈ V, p ξ := fun hp ξ hξ => hp ξ (hVU hξ)
  exact ⟨h1.imp k (Or.imp k k), h2.imp k (Or.imp k k), h3.imp k (Or.imp k k)⟩

/-! ### The rate -/

/-- **The cut-off integrals of one picture converge at the rate `η ^ (1/4)`.**  Let the family
of the cut-offs of the picture of a Morse knot be regular for the sizes `η` in `(0, η₀)`, with
end levels that keep their order near every size outside a countable set, and let the boundary
terms of its variation be at most `C η ^ (-3/4)` under a linear functional.  Then the part of
degree `m` of the integral of the picture differs from that of its cut-off of size `η` by at
most `4 C η ^ (1/4)` under this functional. -/
theorem Picture.IsMorseLike.norm_apply_term_sub_le {M : Picture} (hM : M.IsMorseLike) (m : ℕ)
    (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) {C η₀ : ℝ} (hR : M.truncFamily.IsRegularOn (Ioo 0 η₀))
    {T : Set ℝ} (hT : T.Countable)
    (hO : ∀ η ∈ Ioo 0 η₀, η ∉ T →
      ∃ ε > 0, M.truncFamily.HasConstantOrderOn (Ioo (η - ε) (η + ε)))
    (hC : ∀ η ∈ Ioo 0 η₀, ‖ℓ (M.truncFamily.termVariation m η)‖ ≤ C * η ^ (-(3 / 4) : ℝ))
    {η : ℝ} (hη : η ∈ Ioo 0 η₀) :
    ‖ℓ (M.term m) - ℓ ((M.truncFamily.pic η).term m)‖ ≤ 4 * C * η ^ (1 / 4 : ℝ) := by
  have hg : ∀ ξ, ℓ ((M.truncFamily.pic ξ).term m) =
      ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m * ∑ w : Fin m → Fin M.c × Fin M.c,
        if ∀ j, (w j).1 < (w j).2 then
          ((wordSign M.up w : ℤ) : ℂ) * (M.truncFamily.pic ξ).wordIntegral w *
            ℓ (ReducedSpace.of ℂ (wordDiagram M.up w))
        else 0 := fun ξ => (M.truncFamily.pic ξ).apply_term m ℓ
  -- the value of the functional is continuous in the size of the cut
  have hc : ContinuousOn (fun ξ => ℓ ((M.truncFamily.pic ξ).term m)) (Ioo 0 η₀) := by
    simp only [hg]
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun w _ => ?_)
    by_cases hw : ∀ j, (w j).1 < (w j).2
    · simp only [if_pos hw]
      exact (continuousOn_const.mul (hR.continuousOn_wordIntegral isOpen_Ioo w)).mul
        continuousOn_const
    · simp only [if_neg hw]
      exact continuousOn_const
  -- off the countable set it has the boundary terms as its derivative
  have hd : ∀ s ∈ Ioo 0 η₀, s ∉ T →
      HasDerivAt (fun ξ => ℓ ((M.truncFamily.pic ξ).term m))
        (ℓ (M.truncFamily.termVariation m s)) s := by
    intro s hs hsT
    obtain ⟨ε, hε, hord⟩ := hO s hs hsT
    have hU : IsOpen (Ioo (s - ε) (s + ε) ∩ Ioo 0 η₀) := isOpen_Ioo.inter isOpen_Ioo
    exact (hR.mono inter_subset_right).hasDerivAt_term hU (hord.mono inter_subset_left) m ℓ
      ⟨⟨by linarith, by linarith⟩, hs⟩
  -- and it converges to the value on the integral of the picture
  have hlim : Tendsto (fun ξ => ℓ ((M.truncFamily.pic ξ).term m)) (𝓝[>] 0)
      (𝓝 (ℓ (M.term m))) := by
    rw [M.apply_term m ℓ]
    simp only [hg]
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun w _ => ?_)
    by_cases hw : ∀ j, (w j).1 < (w j).2
    · simp only [if_pos hw]
      by_cases hD : (wordDiagram M.up w).HasIsolatedChord
      · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, map_zero]
        simp only [mul_zero]
        exact tendsto_const_nhds
      · exact ((hM.tendsto_wordIntegral_trunc w hw hD).const_mul _).mul_const _
    · simp only [if_neg hw]
      exact tendsto_const_nhds
  exact norm_sub_le_of_norm_deriv_le_rpow_of_tendsto hT hc hd hC hlim hη.1 hη.2

/-- The integral of a picture of a Morse knot differs from the integral of its cut-off by
at most `C η ^ (1/4)`, uniformly over a compact interval of times. -/
theorem PictureFamily.IsMorseLikeOn.exists_rate {F : PictureFamily} {Λ : Set ℝ} (hΛ : IsOpen Λ)
    (h : F.IsMorseLikeOn Λ) {a b : ℝ} (hΛab : Icc a b ⊆ Λ) (m : ℕ)
    (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) :
    ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ u ∈ Icc a b, ∀ η ∈ Ioo 0 η₀,
      ‖ℓ ((F.pic u).term m) - ℓ (((F.trunc η).pic u).term m)‖ ≤ C * η ^ (1 / 4 : ℝ) := by
  obtain ⟨C, η₁, hη₁, hC⟩ := h.exists_norm_termVariation_truncFamily_le hΛ hΛab m ℓ
  obtain ⟨η₂, hη₂, hreg⟩ := h.exists_isRegularOn_truncFamily
  refine ⟨4 * C, min η₁ η₂, lt_min hη₁ hη₂, fun u hu η hη => ?_⟩
  obtain ⟨hR, T, hT⟩ := hreg u (hΛab hu)
  have hsub₁ : Ioo 0 (min η₁ η₂) ⊆ Ioo 0 η₁ := Ioo_subset_Ioo_right (min_le_left _ _)
  have hsub₂ : Ioo 0 (min η₁ η₂) ⊆ Ioo 0 η₂ := Ioo_subset_Ioo_right (min_le_right _ _)
  exact (h.pic hΛ (hΛab hu)).norm_apply_term_sub_le m ℓ (hR.mono hsub₂) T.countable_toSet
    (fun s hs hsT => hT s (hsub₂ hs) hsT) (fun s hs => hC u hu s (hsub₁ hs)) hη

end Invariance

end Kontsevich

end
