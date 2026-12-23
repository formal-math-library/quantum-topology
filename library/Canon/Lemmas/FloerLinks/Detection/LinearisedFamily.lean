/-
Lemmas only: a regular zero of three functions kept while the third is made linear.
-/
import Canon.Lemmas.FloerLinks.Detection.LinearReplacement
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# A regular zero during linear replacement

Let three functions have a regular common zero.  The third can be changed near it to any linear
map that has the same derivative along the common kernel of the other two: on the whole segment
from the old function to the new one the three stay regular where something changes, and have no
other common zero there.

## Main results

* `FloerLinks.Detection.exists_linearisedFamily`: the changed function.
-/

open Set Metric Filter Topology Function
open scoped ContDiff

namespace FloerLinks.Detection

variable {E : Type*} [NormedAddCommGroup E]

/-- If a vector is nearly killed by two forms and by a mixture of a third one with one that agrees
with it on their kernel, then it is zero. -/
theorem exists_margin [NormedSpace ℝ E] [FiniteDimensional ℝ E] {f s l : E →L[ℝ] ℝ}
    (hbij : Bijective (f.prod (s.prod l))) (A : E →L[ℝ] ℝ)
    (hA : ∀ v, f v = 0 → s v = 0 → A v = l v) :
    ∃ δ > 0, ∀ (v : E) (σ : ℝ), σ ∈ Icc (0 : ℝ) 1 → |f v| ≤ δ * ‖v‖ → |s v| ≤ δ * ‖v‖ →
      |(1 - σ) * l v + σ * A v| ≤ δ * ‖v‖ → v = 0 := by
  set T := LinearEquiv.ofBijective
    ((f.prod (s.prod l) : E →L[ℝ] ℝ × ℝ × ℝ) : E →ₗ[ℝ] ℝ × ℝ × ℝ) hbij
  set R : ℝ × ℝ × ℝ →L[ℝ] E := LinearMap.toContinuousLinearMap (T.symm : ℝ × ℝ × ℝ →ₗ[ℝ] E)
  have hR : ∀ v, R (f v, s v, l v) = v := fun v => T.symm_apply_apply v
  have hR' : ∀ q, (f (R q), s (R q), l (R q)) = q := fun q => T.apply_symm_apply q
  set B := (A - l).comp R with hB
  set D := ‖R‖ * (2 + ‖B‖) + 1 with hD
  have hD0 : 0 < D := by positivity
  refine ⟨(2 * D)⁻¹, by positivity, fun v σ hσ h1 h2 h3 => ?_⟩
  set e := (2 * D)⁻¹ * ‖v‖ with he
  have he0 : 0 ≤ e := by positivity
  have hkill : (A - l) v = B (f v, s v, 0) := by
    obtain ⟨e1, e2⟩ : f (R (0, 0, l v)) = 0 ∧ s (R (0, 0, l v)) = 0 := by
      have := hR' (0, 0, l v)
      simp only [Prod.mk.injEq] at this
      exact ⟨this.1, this.2.1⟩
    have hz : (A - l) (R (0, 0, l v)) = 0 := by simp [hA _ e1 e2]
    conv_lhs =>
      rw [← hR v, show ((f v, s v, l v) : ℝ × ℝ × ℝ) = (f v, s v, 0) + (0, 0, l v) by simp]
    rw [map_add, map_add, hz, add_zero]
    rfl
  have hBv : |(A - l) v| ≤ ‖B‖ * e := by
    rw [hkill]
    refine (Real.norm_eq_abs _ ▸ B.le_opNorm _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    simp only [Prod.norm_def, Real.norm_eq_abs, abs_zero]
    exact max_le h1 (max_le h2 he0)
  have hl : |l v| ≤ (1 + ‖B‖) * e := by
    have e' : l v = ((1 - σ) * l v + σ * A v) - σ * (A - l) v := by
      simp only [sub_apply]; ring
    rw [e']
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg hσ.1]
    have := mul_le_of_le_one_left (abs_nonneg ((A - l) v)) hσ.2
    linarith
  have hv : ‖v‖ ≤ ‖R‖ * ((2 + ‖B‖) * e) := by
    conv_lhs => rw [← hR v]
    refine (R.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simp only [Prod.norm_def, Real.norm_eq_abs]
    have := mul_nonneg (norm_nonneg B) he0
    exact max_le (by linarith) (max_le (by linarith) (by linarith))
  refine norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg v))
  have hlt : ‖R‖ * ((2 + ‖B‖) * e) ≤ ‖v‖ / 2 := by
    rw [← mul_assoc, he]
    calc ‖R‖ * (2 + ‖B‖) * ((2 * D)⁻¹ * ‖v‖) ≤ D * ((2 * D)⁻¹ * ‖v‖) :=
          mul_le_mul_of_nonneg_right (by linarith) he0
      _ = ‖v‖ / 2 := by field_simp
  linarith

/-- A function with derivative zero at no inner point of a segment in the direction of the
segment has different values at its ends. -/
theorem exists_fderiv_eq_zero_of_eq [NormedSpace ℝ E] {g : E → ℝ} {K : Set E} (hK : Convex ℝ K)
    (hg : ∀ z ∈ K, DifferentiableAt ℝ g z) {p x : E} (hp : p ∈ K) (hx : x ∈ K) (he : g x = g p) :
    ∃ z ∈ K, fderiv ℝ g z (x - p) = 0 := by
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, p + r • (x - p) ∈ K := fun r hr =>
    hK.add_smul_sub_mem hp hx hr
  have hd : ∀ r ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun r : ℝ => g (p + r • (x - p))) (fderiv ℝ g (p + r • (x - p)) (x - p)) r :=
    fun r hr => (hg _ (hmem r hr)).hasFDerivAt.comp_hasDerivAt r
      (by simpa using ((hasDerivAt_id r).smul_const (x - p)).const_add p)
  obtain ⟨r, hr, h0⟩ := exists_hasDerivAt_eq_zero (a := (0 : ℝ)) (b := 1)
    (f := fun r : ℝ => g (p + r • (x - p))) one_pos
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt) (by simp [he])
    fun r hr => hd r (Ioo_subset_Icc_self hr)
  exact ⟨_, hmem r (Ioo_subset_Icc_self hr), h0⟩

variable [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A regular zero kept during linear replacement.** -/
theorem exists_linearisedFamily {U : Set E} (hU : IsOpen U) {F S θ : E → ℝ}
    (hF : ContDiffOn ℝ ∞ F U) (hS : ContDiffOn ℝ ∞ S U) (hθ : ContDiffOn ℝ ∞ θ U) {p : E}
    (hp : p ∈ U) (hFp : F p = 0) (hSp : S p = 0) (hθp : θ p = 0)
    (hbij : Bijective ((fderiv ℝ F p).prod ((fderiv ℝ S p).prod (fderiv ℝ θ p))))
    (A : E →L[ℝ] ℝ)
    (hA : ∀ v, fderiv ℝ F p v = 0 → fderiv ℝ S p v = 0 → A v = fderiv ℝ θ p v)
    {W : Set E} (hW : W ∈ 𝓝 p) {ε : ℝ} (hε : 0 < ε) :
    ∃ (θ' : E → ℝ) (R : ℝ), 0 < R ∧ closedBall p R ⊆ W ∩ U ∧ ContDiffOn ℝ ∞ θ' U ∧
      (∀ x, x ∉ closedBall p R → θ' x = θ x) ∧ (∀ᶠ x in 𝓝 p, θ' x = A (x - p)) ∧
      ∀ x ∈ closedBall p R, ∀ t ∈ Icc (0 : ℝ) 1, |(1 - t) * θ x + t * θ' x| ≤ ε ∧
        Bijective (fderiv ℝ (fun z => (F z, S z, (1 - t) * θ z + t * θ' z)) x) ∧
        (F x = 0 → S x = 0 → (1 - t) * θ x + t * θ' x = 0 → x = p) := by
  obtain ⟨δ, hδ, hmargin⟩ := exists_margin hbij A hA
  have hcont : ∀ {g : E → ℝ}, ContDiffOn ℝ ∞ g U →
      ∀ᶠ x in 𝓝 p, ‖fderiv ℝ g x - fderiv ℝ g p‖ ≤ δ / 2 := fun {g} hg => by
    filter_upwards [((hg.continuousOn_fderiv_of_isOpen hU (by simp)).continuousAt
      (hU.mem_nhds hp)).eventually (closedBall_mem_nhds _ (half_pos hδ))] with x hx
    simpa [dist_eq_norm] using hx
  have hsmall : ∀ᶠ x in 𝓝 p, |θ x| ≤ ε := by
    filter_upwards [(hθ.continuousOn.continuousAt (hU.mem_nhds hp)).eventually
      (closedBall_mem_nhds (θ p) hε)] with x hx
    simpa [hθp, Real.dist_eq] using hx
  obtain ⟨θ', R, hR, hsub, hθ', hoff, hlin, hball⟩ := exists_linearReplacement hU hθ hp hθp A
    (inter_mem hW ((hcont hF).and ((hcont hS).and ((hcont hθ).and hsmall))))
    (ε := min ε (δ / 2)) (lt_min hε (half_pos hδ))
  refine ⟨θ', R, hR, fun x hx => ⟨(hsub hx).1.1, (hsub hx).2⟩, hθ', hoff, hlin, ?_⟩
  have hdiff : ∀ {g : E → ℝ}, ContDiffOn ℝ ∞ g U → ∀ x ∈ U, DifferentiableAt ℝ g x :=
    fun hg x hx => (hg.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
  intro x hx t ht
  -- every row at a point of the ball is close to a row at the centre
  have hrow : ∀ z ∈ closedBall p R, ∀ v,
      (fderiv ℝ F z v = 0 → |fderiv ℝ F p v| ≤ δ / 2 * ‖v‖) ∧
      (fderiv ℝ S z v = 0 → |fderiv ℝ S p v| ≤ δ / 2 * ‖v‖) ∧
      ((1 - t) * fderiv ℝ θ z v + t * fderiv ℝ θ' z v = 0 →
        ∃ σ ∈ Icc (0 : ℝ) 1, |(1 - σ) * fderiv ℝ θ p v + σ * A v| ≤ δ / 2 * ‖v‖) := by
    intro z hz v
    obtain ⟨⟨-, c1, c2, c3, -⟩, -⟩ := hsub hz
    obtain ⟨-, s, hs, c4⟩ := hball z hz
    have key : ∀ (P Q : E →L[ℝ] ℝ), ‖P - Q‖ ≤ δ / 2 → |P v - Q v| ≤ δ / 2 * ‖v‖ := fun P Q h => by
      have h' := (P - Q).le_opNorm v
      rw [Real.norm_eq_abs, sub_apply] at h'
      exact h'.trans (mul_le_mul_of_nonneg_right h (norm_nonneg v))
    refine ⟨fun h => ?_, fun h => ?_, fun h => ⟨t * s, ⟨mul_nonneg ht.1 hs.1,
      mul_le_one₀ ht.2 hs.1 hs.2⟩, ?_⟩⟩
    · simpa [h] using key _ _ c1
    · simpa [h] using key _ _ c2
    · have k3 := key _ _ c3
      have k4 := key _ _ (c4.trans (min_le_right _ _))
      simp only [add_apply, smul_apply, smul_eq_mul] at k4
      calc |(1 - t * s) * fderiv ℝ θ p v + t * s * A v|
          = |((1 - t) * (fderiv ℝ θ z v - fderiv ℝ θ p v) + t * (fderiv ℝ θ' z v -
              ((1 - s) * fderiv ℝ θ p v + s * A v))) -
              ((1 - t) * fderiv ℝ θ z v + t * fderiv ℝ θ' z v)| := by
            rw [← abs_neg]; congr 1; ring
        _ ≤ |(1 - t) * (fderiv ℝ θ z v - fderiv ℝ θ p v)| + |t * (fderiv ℝ θ' z v -
              ((1 - s) * fderiv ℝ θ p v + s * A v))| := by
            rw [h, sub_zero]; exact abs_add_le _ _
        _ ≤ (1 - t) * (δ / 2 * ‖v‖) + t * (δ / 2 * ‖v‖) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]
            exact add_le_add (mul_le_mul_of_nonneg_left k3 (sub_nonneg.2 ht.2))
              (mul_le_mul_of_nonneg_left k4 ht.1)
        _ = δ / 2 * ‖v‖ := by ring
  have hnull : ∀ v, (∃ z ∈ closedBall p R, fderiv ℝ F z v = 0) →
      (∃ z ∈ closedBall p R, fderiv ℝ S z v = 0) →
      (∃ z ∈ closedBall p R, (1 - t) * fderiv ℝ θ z v + t * fderiv ℝ θ' z v = 0) → v = 0 := by
    rintro v ⟨z₁, hz₁, h₁⟩ ⟨z₂, hz₂, h₂⟩ ⟨z₃, hz₃, h₃⟩
    obtain ⟨σ, hσ, h3⟩ := (hrow z₃ hz₃ v).2.2 h₃
    have hle : δ / 2 * ‖v‖ ≤ δ * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
    exact hmargin v σ hσ (((hrow z₁ hz₁ v).1 h₁).trans hle) (((hrow z₂ hz₂ v).2.1 h₂).trans hle)
      (h3.trans hle)
  have hxU : x ∈ U := (hsub hx).2
  have hmix : ∀ z ∈ U, HasFDerivAt (fun z => (1 - t) * θ z + t * θ' z)
      ((1 - t) • fderiv ℝ θ z + t • fderiv ℝ θ' z) z := fun z hz =>
    ((hdiff hθ z hz).hasFDerivAt.const_mul (1 - t)).fun_add
      ((hdiff hθ' z hz).hasFDerivAt.const_mul t)
  refine ⟨?_, ?_, fun h1 h2 h3 => sub_eq_zero.1 (hnull (x - p) ?_ ?_ ?_)⟩
  · obtain ⟨⟨-, -, -, -, c⟩, -⟩ := hsub hx
    have c' := (hball x hx).1.trans (min_le_left _ _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht.2), abs_of_nonneg ht.1]
    calc (1 - t) * |θ x| + t * |θ' x| ≤ (1 - t) * ε + t * ε :=
          add_le_add (mul_le_mul_of_nonneg_left c (sub_nonneg.2 ht.2))
            (mul_le_mul_of_nonneg_left c' ht.1)
      _ = ε := by ring
  · have hd : fderiv ℝ (fun z => (F z, S z, (1 - t) * θ z + t * θ' z)) x =
        (fderiv ℝ F x).prod ((fderiv ℝ S x).prod ((1 - t) • fderiv ℝ θ x + t • fderiv ℝ θ' x)) :=
      ((hdiff hF x hxU).hasFDerivAt.prodMk
        ((hdiff hS x hxU).hasFDerivAt.prodMk (hmix x hxU))).fderiv
    have hinj : Injective (fderiv ℝ (fun z => (F z, S z, (1 - t) * θ z + t * θ' z)) x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [hd] at hv
      simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, add_apply, smul_apply,
        smul_eq_mul] at hv
      exact hnull v ⟨x, hx, hv.1⟩ ⟨x, hx, hv.2.1⟩ ⟨x, hx, hv.2.2⟩
    refine ⟨hinj, ?_⟩
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (LinearEquiv.ofBijective (((fderiv ℝ F p).prod ((fderiv ℝ S p).prod (fderiv ℝ θ p)) :
        E →L[ℝ] ℝ × ℝ × ℝ) : E →ₗ[ℝ] ℝ × ℝ × ℝ) hbij).finrank_eq
      (f := ((fderiv ℝ (fun z => (F z, S z, (1 - t) * θ z + t * θ' z)) x :
        E →L[ℝ] ℝ × ℝ × ℝ) : E →ₗ[ℝ] ℝ × ℝ × ℝ))).1 hinj
  · exact exists_fderiv_eq_zero_of_eq (convex_closedBall p R)
      (fun z hz => hdiff hF z (hsub hz).2) (mem_closedBall_self hR.le) hx (by rw [h1, hFp])
  · exact exists_fderiv_eq_zero_of_eq (convex_closedBall p R)
      (fun z hz => hdiff hS z (hsub hz).2) (mem_closedBall_self hR.le) hx (by rw [h2, hSp])
  · obtain ⟨z, hz, h⟩ := exists_fderiv_eq_zero_of_eq (g := fun z => (1 - t) * θ z + t * θ' z)
      (convex_closedBall p R) (fun z hz => (hmix z (hsub hz).2).differentiableAt)
      (mem_closedBall_self hR.le) hx (by simp [h3, hθp, hlin.self_of_nhds])
    rw [(hmix z (hsub hz).2).fderiv] at h
    exact ⟨z, hz, by simpa using h⟩

end FloerLinks.Detection
