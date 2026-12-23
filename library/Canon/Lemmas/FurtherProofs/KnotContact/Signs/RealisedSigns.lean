/-
Framings and signs of operators realised in Banach spaces.
-/
import Canon.Lemmas.FloerApplications.Taubes.ConstantTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Homotopy
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.FramingIndex

/-!
# Realised operators

A border frames a realised Fredholm operator if the index is right and the extended equation has no
solution but zero.  The signs along the three sides of a triangle of operators multiply.

## Main results

* `FloerAnalysis.Orientation.Realisation.isFraming_of_injective`: framings.
* `FloerAnalysis.Orientation.Realisation.transportSign_eq_mul`: triangles.
-/

open Set SingularInstanton

noncomputable section

namespace FloerAnalysis.Orientation.Realisation

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T] {W E : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [CompleteSpace E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)}
  (R : Realisation U0 T0 Q0 W E)
include R

/-- A border of the right index is a framing if the extended equation has no solution but zero. -/
theorem isFraming_of_injective {D : U → T} {L : W →L[ℝ] E} (hR : R.Realises D L)
    (hL : L.IsFredholm) {b : Border U T} (hψ : ∀ j, b.ψ j ∈ T0)
    (hQ : ∀ i, (fun u => b.Q u i) ∈ Q0) (hi : L.toLinearMap.index + b.m = b.n)
    (h : ∀ u ∈ U0, ∀ p, Border.extend D b.ψ b.Q b.M (u, p) = 0 → u = 0 ∧ p = 0) :
    b.IsFraming D U0 T0 Q0 := by
  obtain ⟨ℓ, hℓ⟩ := R.exists_borderForms hQ
  rw [R.isFraming_iff hR hL b hψ hQ ℓ hℓ]
  set A := bordered L (fun j => R.tgt ⟨b.ψ j, hψ j⟩) ℓ b.M
  have hA : A.IsFredholm := isFredholm_bordered hL _ _ _
  have hinj : Function.Injective A := by
    refine (injective_iff_map_eq_zero A).2 ?_
    rintro ⟨w, p⟩ hwp
    rw [bordered_apply, Prod.mk_eq_zero] at hwp
    have h1 : L w = R.tgt (-∑ j, p j • ⟨b.ψ j, hψ j⟩) := by
      rw [map_neg, map_sum, eq_neg_iff_add_eq_zero, ← hwp.1]
      simp only [map_smul]
    obtain ⟨u, rfl⟩ := hR.regular w _ h1
    have h2 : D u = -∑ j, p j • b.ψ j := by
      have := congrArg Subtype.val (R.tgt_injective ((hR.comm u).symm.trans h1))
      simpa using this
    have h3 : b.Q u + b.M.mulVec p = 0 := by
      rw [← hwp.2]
      exact congrArg (· + _) (funext fun i => hℓ i u)
    obtain ⟨h4, h5⟩ := h u u.2 p (Prod.ext (by rw [Border.extend, h2]; simp) h3)
    obtain rfl : u = 0 := Subtype.ext h4
    rw [map_zero, h5]
    rfl
  have : FiniteDimensional ℝ ((E × (Fin b.n → ℝ)) ⧸ LinearMap.range A.toLinearMap) :=
    hA.finite_coker
  have h1 := LinearMap.index_of_injective (f := A.toLinearMap) hinj
  rw [index_bordered hL, hi, sub_self, zero_eq_neg, Nat.cast_eq_zero, Module.finrank_zero_iff,
    Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top] at h1
  exact ⟨hinj, h1⟩

/-- **Triangles.**  In a square of operators the sign along two sides is that along the third one,
if one border frames the operators of the fourth. -/
theorem transportSign_eq_mul {D : ℝ × ℝ → U → T} {L : ℝ × ℝ → W →L[ℝ] E}
    (hR : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, R.Realises (D p) (L p))
    (hL : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, (L p).IsFredholm)
    (hc : ContinuousOn L (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) {f g h : Border U T}
    (hf : f.IsFraming (D (0, 0)) U0 T0 Q0) (hg : g.IsFraming (D (1, 0)) U0 T0 Q0)
    (hh : ∀ σ ∈ Icc (0 : ℝ) 1, h.IsFraming (D (σ, 1)) U0 T0 Q0) {s t u : ℤ}
    (hs : TransportSign (fun σ => D (σ, 0)) (U0 : Set U) T0 Q0 f g s)
    (ht : TransportSign (fun τ => D (1, τ)) (U0 : Set U) T0 Q0 g h t)
    (hu : TransportSign (fun τ => D (0, τ)) (U0 : Set U) T0 Q0 f h u) : u = s * t := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have e (σ τ : ℝ) : D (σ * min (2 * τ) 1, max (2 * τ - 1) 0) =
      if τ ≤ 1 / 2 then D (σ * (2 * τ), 0) else D (σ, 2 * τ - 1) := by
    split_ifs with hτ
    · rw [min_eq_left (by linarith), max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), max_eq_left (by linarith), mul_one]
  have hm : MapsTo (fun p : ℝ × ℝ => (p.1 * min (2 * p.2) 1, max (2 * p.2 - 1) 0))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := fun p hp =>
    ⟨⟨mul_nonneg hp.1.1 (le_min (by linarith [hp.2.1]) zero_le_one),
      mul_le_one₀ hp.1.2 (le_min (by linarith [hp.2.1]) zero_le_one) (min_le_right _ _)⟩,
      le_max_right _ _, max_le (by linarith [hp.2.2]) zero_le_one⟩
  have hlin (σ : ℝ) (hσ : σ ∈ Icc (0 : ℝ) 1) := (hR (σ, 0) ⟨hσ, h0⟩).isLinearMap
  have hcf := FarFloer.Taubes.transportSign_const (hlin 0 h0) (b := f) hf
  rw [relSign_self hf U0.zero_mem T0.zero_mem (hlin 0 h0).map_zero] at hcf
  have hu' := TransportSign.trans (hlin 0 h0) rfl hf hcf hu
  have hs' := TransportSign.trans (hlin 1 h1) rfl hg hs ht
  rw [one_mul] at hu'
  refine R.transportSign_eq_of_square (fun p hp => hR _ (hm hp)) (fun p hp => hL _ (hm hp))
    (hc.comp (by fun_prop) hm) (f0 := f) (f1 := h) (fun σ _ => ?_) (fun σ hσ => ?_) ?_ ?_
  · rw [e, if_pos (by norm_num)]
    simpa using hf
  · rw [e, if_neg (by norm_num), show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    exact hh σ hσ
  · exact (congrArg (TransportSign · _ _ _ f h u) (funext fun τ => by rw [e, zero_mul])).mp hu'
  · exact (congrArg (TransportSign · _ _ _ f h _) (funext fun τ => by rw [e, one_mul])).mp hs'

end FloerAnalysis.Orientation.Realisation

end
