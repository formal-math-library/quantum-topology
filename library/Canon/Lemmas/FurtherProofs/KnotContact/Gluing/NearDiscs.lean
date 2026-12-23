/-
Discs that converge at all points, after motions of the half plane with matched dilations.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.MatchedEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.SmallMotions
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Discs near their limit

The motions of the punctures with small parameters differ little from the identity, also in the
Lipschitz sense.  Discs that converge at all points are near their limit after such motions, if
these carry punctures to punctures; and with suitable dilations about the punctures they tend there
to the same translates of the cylinders.

## Main results

* `KnotContact.Gluing.exists_norm_endMotion_le`, `KnotContact.Gluing.exists_norm_discMotion_le`:
  motions with small parameters.
* `KnotContact.Compactness.TendstoDisc.eventually_relDist_le`: nearness after the motions.
* `KnotContact.Compactness.TendstoDisc.exists_matched`,
  `KnotContact.Compactness.TendstoDisc.exists_matched_top`: the dilations.
-/

open Set Filter Topology Metric Bornology
open scoped ContDiff

namespace KnotContact.Gluing

open Compactness (TendstoDisc relDist relDist_scaleFibre)

section Motions

variable {k : ℕ} {x : Fin k → ℝ} {ρ R : ℝ}

/-- Motions along Lipschitz fields are near the identity, also in the Lipschitz sense. -/
theorem exists_norm_ofFields_le {U : Type*} [Fintype U] {X : U → ℂ → ℂ} {χ : ℂ → ℝ}
    (hX : ∀ j, ∃ C, LipschitzWith C (X j)) : ∃ l : ℝ, 0 ≤ l ∧ ∀ (q : U → ℝ) (z w : ℂ),
      ‖(Motion.ofFields X χ).map q z - (Motion.ofFields X χ).map q w - (z - w)‖ ≤
        l * ‖q‖ * ‖z - w‖ := by
  choose C hC using hX
  refine ⟨∑ j, (C j : ℝ), by positivity, fun q z w => ?_⟩
  have h1 : (Motion.ofFields X χ).map q z - (Motion.ofFields X χ).map q w - (z - w) =
      ∑ j, q j • (X j z - X j w) := by
    show z + ∑ j, q j • X j z - (w + ∑ j, q j • X j w) - (z - w) = _
    simp only [smul_sub, Finset.sum_sub_distrib]
    ring
  rw [h1, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul, mul_comm (C j : ℝ), mul_assoc]
  have h2 := (hC j).dist_le_mul z w
  rw [dist_eq_norm, dist_eq_norm] at h2
  exact mul_le_mul (norm_le_pi_norm q j) h2 (norm_nonneg _) (norm_nonneg _)

theorem exists_lipschitzWith_endField (hρ : 0 < ρ) (j : Fin k × Fin 2) :
    ∃ C, LipschitzWith C (endField x ρ j) := by
  refine ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := ∞) ?_ (contDiff_endField hρ j)
    (by simp)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (x j.1 : ℂ) (2 * ρ))
    fun z hz => ?_
  by_contra h
  refine hz ?_
  rw [endField, bump_eq_zero hρ (not_le.1 (mt mem_closedBall_iff_norm.2 h)).le, zero_smul]

/-- The motions of the punctures are near the identity. -/
theorem exists_norm_endMotion_le (hρ : 0 < ρ) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ (q : Fin k × Fin 2 → ℝ) (z w : ℂ),
      ‖(endMotion x ρ).map q z - (endMotion x ρ).map q w - (z - w)‖ ≤ l * ‖q‖ * ‖z - w‖ :=
  exists_norm_ofFields_le (exists_lipschitzWith_endField hρ)

/-- The motions of the punctures and of infinity are near the identity. -/
theorem exists_norm_discMotion_le (hρ : 0 < ρ) (hR : 0 < R) :
    ∃ l : ℝ, 0 ≤ l ∧ ∀ (q : Fin k × Fin 2 ⊕ Unit → ℝ) (z w : ℂ),
      ‖(discMotion x ρ R).map q z - (discMotion x ρ R).map q w - (z - w)‖ ≤
        l * ‖q‖ * ‖z - w‖ := by
  refine exists_norm_ofFields_le (Sum.rec (exists_lipschitzWith_endField hρ) fun _ => ?_)
  obtain ⟨C, hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) (n := ∞)
    (f := fun z : ℂ => bump 0 R z • z) (HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : ℂ) (2 * R)) fun z hz => by
        by_contra h
        refine hz ?_
        have h1 : 2 * R ≤ ‖z - (0 : ℝ)‖ := by
          simpa using (not_le.1 (mt mem_closedBall_zero_iff.2 h)).le
        simp only [bump_eq_zero hR h1, zero_smul])
    ((contDiff_bump hR).smul contDiff_id) (by simp)
  refine ⟨1 + C, ?_⟩
  have h1 : (fun z : ℂ => (1 - bump 0 R z) • z) = fun z => id z - bump 0 R z • z := by
    ext1 z
    rw [sub_smul, one_smul, id]
  exact h1 ▸ LipschitzWith.id.sub hC

end Motions

section Near

variable {κ : Type*} [Finite κ] {D : ℕ → Set ℂ} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} {b : κ → ℝ}
  {w : ℂ → Phase}

/-- **Nearness after motions** that tend to the identity and carry the punctures of the limit to
those of the discs. -/
theorem _root_.KnotContact.Compactness.TendstoDisc.eventually_relDist_le
    (h : TendstoDisc D a u b w) (hb : Function.Injective b) (hD : ∀ n, D n ⊆ upperHalf)
    {L : Set Phase} {X : Finset ℂ} {C : ℝ} (hX : X.Nonempty)
    (hXb : ∀ x ∈ X, x.im < 0 ∨ ∃ i, x = b i) (hw : IsBoundedMap L X C w) {φ : ℕ → ℂ → ℂ} {θ : ℕ → ℝ}
    (hθ : Tendsto θ atTop (𝓝 0)) (hφ : ∀ n z w, ‖φ n z - φ n w - (z - w)‖ ≤ θ n * ‖z - w‖)
    (hφ0 : ∀ n, ‖φ n 0‖ ≤ θ n) (hφb : ∀ n i, φ n (b i) = a n i) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z ∈ upperHalf \ X, φ n z ∈ D n → relDist (u n (φ n z)) (w z) ≤ ε := by
  obtain ⟨t, ht, h1⟩ := h.exists_relDist_le hb hD hX hXb hw
  obtain ⟨η, hη, h2⟩ := h1 t (right_mem_Ioc.2 ht) ε hε
  filter_upwards [h2, hθ.eventually_le_const hη] with n hn hθn z hz hzD
  refine hn z hz _ hzD (fun i _ => ?_) fun _ => ?_
  · rw [← hφb n i]
    exact (hφ n z (b i)).trans (mul_le_mul_of_nonneg_right hθn (norm_nonneg _))
  · have h3 := hφ n z 0
    rw [sub_zero] at h3
    have h4 := norm_add_le (φ n z - φ n 0 - z) (φ n 0)
    rw [show φ n z - φ n 0 - z + φ n 0 = φ n z - z by ring] at h4
    nlinarith [hφ0 n, norm_nonneg z]

end Near

variable {V : ℂ → Phase} {α : ℝ} {f : ℂ → Phase} {σ c d : ℝ}

/-- Affine maps of the half plane near a real point. -/
theorem tendsto_affine_upperHalf (hd : 0 < d) (x y : ℝ) :
    Tendsto (fun z : ℂ => (x : ℂ) + d * (z - y)) (𝓝[upperHalf \ {(y : ℂ)}] (y : ℂ))
      (𝓝[upperHalf \ {(x : ℂ)}] (x : ℂ)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · exact ((by fun_prop : Continuous fun z : ℂ => (x : ℂ) + d * (z - y)).tendsto' _ _
      (by simp)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with z hz
    refine ⟨(mul_nonneg hd.le hz.1).trans_eq (by simp), fun h => hz.2 ?_⟩
    have h2 : (d : ℂ) * (z - y) = 0 := add_eq_left.1 h
    exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 hd.ne'))

/-- Dilations of the half plane near infinity. -/
theorem tendsto_mul_upperHalf (hd : 0 < d) : Tendsto (fun z : ℂ => (d : ℂ) * z)
    (cobounded ℂ ⊓ 𝓟 upperHalf) (cobounded ℂ ⊓ 𝓟 upperHalf) := by
  refine tendsto_inf.2 ⟨Tendsto.mono_left ?_ inf_le_left, tendsto_principal.2 ?_⟩
  · refine tendsto_norm_atTop_iff_cobounded.1 ?_
    simpa [abs_of_pos hd] using tendsto_norm_cobounded_atTop.const_mul_atTop hd
  · filter_upwards [mem_inf_of_right (mem_principal_self upperHalf)] with z hz
    change 0 ≤ ((d : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg hd.le hz

/-- A map that tends to a translate of a cylinder at a puncture, in other coordinates. -/
theorem tendsto_relDist_affine
    (hV : ∀ t : ℝ, 0 < t → ∀ z ∈ upperHalf, z ≠ 0 → V (t * z) = scaleFibre (t ^ α) (V z))
    (hc : 0 < c) (hd : 0 < d) {x y : ℝ}
    (hf : Tendsto (fun z => relDist (f z) (scaleFibre σ (V (z - x))))
      (𝓝[upperHalf \ {(x : ℂ)}] (x : ℂ)) (𝓝 0)) :
    Tendsto (fun z : ℂ => relDist (scaleFibre c (f (x + d * (z - y))))
      (scaleFibre (c * (σ * d ^ α)) (V (z - y)))) (𝓝[upperHalf \ {(y : ℂ)}] (y : ℂ)) (𝓝 0) := by
  refine (hf.comp (tendsto_affine_upperHalf hd x y)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have h2 : z - y ∈ upperHalf := by
    have : 0 ≤ z.im := hz.1
    change 0 ≤ (z - y).im
    simpa using this
  rw [Function.comp_apply, add_sub_cancel_left, hV d hd _ h2 (sub_ne_zero.2 hz.2),
    scaleFibre_scaleFibre, ← relDist_scaleFibre hc, scaleFibre_scaleFibre]

/-- The same at infinity. -/
theorem tendsto_relDist_affine_top
    (hV : ∀ t : ℝ, 0 < t → ∀ z ∈ upperHalf, z ≠ 0 → V (t * z) = scaleFibre (t ^ α) (V z))
    (hd : 0 < d)
    (hf : Tendsto (fun z => relDist (f z) (scaleFibre σ (V z))) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)) :
    Tendsto (fun z : ℂ => relDist (f (d * z)) (scaleFibre (σ * d ^ α) (V z)))
      (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
  refine (hf.comp (tendsto_mul_upperHalf hd)).congr' ?_
  filter_upwards [mem_inf_of_right (mem_principal_self upperHalf),
    Eventually.filter_mono inf_le_left (eventually_ne_cobounded (0 : ℂ))] with z hz hz0
  rw [Function.comp_apply, hV d hd _ hz hz0, scaleFibre_scaleFibre]

variable {κ : Type*} {D : ℕ → Set ℂ} {a : ℕ → κ → ℝ} {u : ℕ → ℂ → Phase} {b : κ → ℝ}
  {w : ℂ → Phase} {s : ℝ}

/-- **Matched dilations at a puncture.**  Discs that converge at all points tend to the same
translate of a cylinder as their limit, after dilations about their punctures that tend to the
identity. -/
theorem _root_.KnotContact.Compactness.TendstoDisc.exists_matched (h : TendstoDisc D a u b w)
    (i : κ) (hV : ∀ t : ℝ, 0 < t → ∀ z ∈ upperHalf, z ≠ 0 → V (t * z) = scaleFibre (t ^ α) (V z))
    (hα : α ≠ 0) (hV0 : ∀ z ∈ upperHalf, z ≠ 0 → (V z).2 ≠ 0) (hs : 0 < s)
    (hD : ∀ᶠ n in atTop, ∀ᶠ z in 𝓝[upperHalf \ {(a n i : ℂ)}] (a n i : ℂ), z ∈ D n)
    (hu : ∀ n, ∃ σ : ℝ, 0 < σ ∧ Tendsto (fun z => relDist (u n z) (scaleFibre σ (V (z - a n i))))
      (𝓝[upperHalf \ {(a n i : ℂ)}] (a n i : ℂ)) (𝓝 0))
    (hw : Tendsto (fun z => relDist (w z) (scaleFibre s (V (z - b i))))
      (𝓝[upperHalf \ {(b i : ℂ)}] (b i : ℂ)) (𝓝 0)) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 1) ∧ ∀ n, 0 < d n ∧
      Tendsto (fun z : ℂ => relDist (u n (a n i + d n * (z - b i))) (scaleFibre s (V (z - b i))))
        (𝓝[upperHalf \ {(b i : ℂ)}] (b i : ℂ)) (𝓝 0) := by
  choose σ hσ hu using hu
  obtain ⟨d, hd, hd1⟩ := exists_dilation hα hs hσ
    (h.tendsto_translation i hV0 hs hσ hD (.of_forall hu) hw)
  refine ⟨d, hd1, fun n => ⟨(hd n).1, ?_⟩⟩
  have h1 := tendsto_relDist_affine (y := b i) hV one_pos (hd n).1 (hu n)
  rw [one_mul, (hd n).2] at h1
  simpa [scaleFibre] using h1

/-- **Matched dilations at infinity.** -/
theorem _root_.KnotContact.Compactness.TendstoDisc.exists_matched_top [Finite κ]
    (h : TendstoDisc D a u b w)
    (hV : ∀ t : ℝ, 0 < t → ∀ z ∈ upperHalf, z ≠ 0 → V (t * z) = scaleFibre (t ^ α) (V z))
    (hα : α ≠ 0) (hV0 : ∀ z ∈ upperHalf, z ≠ 0 → (V z).2 ≠ 0) (hs : 0 < s)
    (hD : ∀ᶠ n in atTop, ∀ᶠ z in cobounded ℂ ⊓ 𝓟 upperHalf, z ∈ D n)
    (hu : ∀ n, ∃ σ : ℝ, 0 < σ ∧ Tendsto (fun z => relDist (u n z) (scaleFibre σ (V z)))
      (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0))
    (hw : Tendsto (fun z => relDist (w z) (scaleFibre s (V z))) (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0)) :
    ∃ d : ℕ → ℝ, Tendsto d atTop (𝓝 1) ∧ ∀ n, 0 < d n ∧
      Tendsto (fun z : ℂ => relDist (u n (d n * z)) (scaleFibre s (V z)))
        (cobounded ℂ ⊓ 𝓟 upperHalf) (𝓝 0) := by
  choose σ hσ hu using hu
  obtain ⟨d, hd, hd1⟩ := exists_dilation hα hs hσ
    (h.tendsto_translation_top hV0 hs hσ hD (.of_forall hu) hw)
  refine ⟨d, hd1, fun n => ⟨(hd n).1, ?_⟩⟩
  have h1 := tendsto_relDist_affine_top hV (hd n).1 (hu n)
  rwa [(hd n).2] at h1

end KnotContact.Gluing
