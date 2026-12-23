/-
An involutive Möbius transformation preserving a Jordan disc has at most one fixed point in it.
-/
import Canon.Lemmas.Kleinian.Deformation.Moebius
import Canon.Lemmas.Kleinian.Gluing.Data
import Canon.Lemmas.Port.Topology.ContinuousLog
import Mathlib.Topology.Separation.Lemmas

/-!
# A half-turn in a Jordan disc

In suitable coordinates a half-turn is `z ↦ -z`.  If both of its fixed points lay in a Jordan disc
which it preserves, the closed complement would be a symmetric closed disc in the punctured plane,
so the identity would have a continuous logarithm there, whose increment from `z` to `-z` would be
a constant equal to its own negative: impossible.

## Main results

* `Kleinian.Gluing.moebiusAtInfinity_eq_neg`: a half-turn about `0` and `∞` is `z ↦ -z`.
* `Kleinian.Gluing.IsJordanDisc.eq_of_isFixedPt`: at most one fixed point in the disc.
-/

noncomputable section

open Complex Filter Function Hyperbolic Set Topology
open scoped MatrixGroups OnePoint
open Kleinian.Deformation

namespace Kleinian.Gluing

/-- The transformation `u ↦ I + 1 / u`, carrying a closed disc onto the closed lower half of the
sphere. -/
private def lowerChart : SL(2, ℂ) :=
  ⟨!![-1, I; I, 0], by simp [Matrix.det_fin_two_of]⟩

private theorem lowerChart_coe {u : ℂ} (hu : u ≠ 0) :
    moebiusAtInfinity lowerChart (u : OnePoint ℂ) = ((I + 1 / u : ℂ) : OnePoint ℂ) := by
  rw [moebiusAtInfinity_coe_of_ne (by simp [lowerChart, hu])]
  congr 1
  simp only [moebiusMap, lowerChart]
  simp
  field_simp
  linear_combination (-u) * I_sq

private theorem lowerChart_zero : moebiusAtInfinity lowerChart ((0 : ℂ) : OnePoint ℂ) = ∞ := by
  rw [moebiusAtInfinity_coe, if_pos (by simp [lowerChart])]

private theorem im_nonpos_iff {u : ℂ} (hu : u ≠ 0) :
    (I + 1 / u).im ≤ 0 ↔ ‖u - I / 2‖ ≤ 1 / 2 := by
  have h : 0 < normSq u := normSq_pos.2 hu
  rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2), ← normSq_eq_norm_sq]
  simp only [add_im, I_im, one_div, inv_im, normSq_apply, sub_re, sub_im, div_ofNat_re,
    div_ofNat_im, I_re] at h ⊢
  rw [← neg_le_neg_iff, neg_zero, neg_add, neg_div, neg_neg, le_neg_add_iff_add_le, add_zero,
    one_le_div₀ h]
  constructor <;> intro <;> nlinarith

private theorem upperHalf_compl :
    ((((↑) : ℂ → OnePoint ℂ) '' {z | 0 < z.im})ᶜ : Set (OnePoint ℂ)) =
      moebiusAtInfinity lowerChart ''
        (((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall (I / 2) (1 / 2)) := by
  ext x
  have hsurj := (moebiusHomeomorph lowerChart).surjective x
  obtain ⟨p, rfl⟩ := hsurj
  rw [mem_compl_iff]
  show _ ↔ moebiusHomeomorph lowerChart p ∈ moebiusHomeomorph lowerChart '' _
  rw [(moebiusHomeomorph lowerChart).injective.mem_set_image, moebiusHomeomorph_apply]
  induction p using OnePoint.rec with
  | infty =>
    rw [show moebiusAtInfinity lowerChart ∞ = ((I : ℂ) : OnePoint ℂ) by
      rw [moebiusAtInfinity_infty, if_neg (by simp [lowerChart])]
      simp [lowerChart, neg_div]]
    simp [OnePoint.coe_injective.mem_set_image]
  | coe u =>
    rw [OnePoint.coe_injective.mem_set_image, Metric.mem_closedBall, dist_eq_norm]
    rcases eq_or_ne u 0 with rfl | hu
    · simp [lowerChart_zero]
    · rw [lowerChart_coe hu, OnePoint.coe_injective.mem_set_image, mem_ofPred_eq, not_lt,
        im_nonpos_iff hu]

/-- **A half-turn about `0` and `∞`.** A Möbius transformation fixing `0` and `∞` which carries
`1` to another point and back is `z ↦ -z`. -/
theorem moebiusAtInfinity_eq_neg {G : SL(2, ℂ)}
    (h0 : moebiusAtInfinity G ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ))
    (hi : moebiusAtInfinity G ∞ = ∞)
    (h11 : moebiusAtInfinity G (moebiusAtInfinity G ((1 : ℂ) : OnePoint ℂ)) =
      ((1 : ℂ) : OnePoint ℂ))
    (h1 : moebiusAtInfinity G ((1 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ)) (z : ℂ) :
    moebiusAtInfinity G (z : OnePoint ℂ) = ((-z : ℂ) : OnePoint ℂ) := by
  have c10 : G 1 0 = 0 := by
    by_contra h
    rw [moebiusAtInfinity_infty, if_neg h] at hi
    exact OnePoint.coe_ne_infty _ hi
  have c11 : G 1 1 ≠ 0 := fun h => by
    have := det_entries G
    simp [c10, h] at this
  have hden : ∀ z : ℂ, G 1 0 * z + G 1 1 ≠ 0 := fun z => by simpa [c10] using c11
  have c01 : G 0 1 = 0 := by
    rw [moebiusAtInfinity_coe_of_ne (hden 0), OnePoint.coe_eq_coe] at h0
    simpa [moebiusMap, c11] using h0
  set lam := G 0 0 / G 1 1
  have hlam : ∀ z : ℂ, moebiusAtInfinity G (z : OnePoint ℂ) = ((lam * z : ℂ) : OnePoint ℂ) :=
    fun z => by
      rw [moebiusAtInfinity_coe_of_ne (hden z)]
      simp [moebiusMap, c10, c01, lam, div_mul_eq_mul_div]
  rw [hlam, hlam, OnePoint.coe_eq_coe, mul_one] at h11
  rw [hlam, (mul_self_eq_one_iff.1 h11).resolve_left fun h => h1 (by rw [hlam, h, one_mul]),
    neg_one_mul]

/-- **At most one fixed point in an invariant Jordan disc.** -/
theorem IsJordanDisc.eq_of_isFixedPt {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) {g : SL(2, ℂ)}
    (hinv : ∀ x, moebiusAtInfinity g (moebiusAtInfinity g x) = x)
    (hne : ∃ x, moebiusAtInfinity g x ≠ x) (hgU : MapsTo (moebiusAtInfinity g) U U)
    {x y : OnePoint ℂ} (hx : x ∈ U) (hy : y ∈ U) (hgx : moebiusAtInfinity g x = x)
    (hgy : moebiusAtInfinity g y = y) : x = y := by
  by_contra hxy
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨N, hN0, hN1, hNi⟩ := exists_moebiusAtInfinity_three (p := x) (q := z₀) (r := y)
    (fun e => hz₀ (e ▸ hgx)) hxy (fun e => hz₀ (e ▸ hgy))
  set e := moebiusHomeomorph N
  set G := N * g * N⁻¹
  have hG : ∀ p, moebiusAtInfinity G (e p) = e (moebiusAtInfinity g p) := fun p => by
    simp only [G, e, moebiusHomeomorph_apply, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]
  have e0 : e x = ((0 : ℂ) : OnePoint ℂ) := hN0
  have ei : e y = ∞ := hNi
  have G0 : moebiusAtInfinity G ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
    rw [← e0, hG, hgx]
  have Gi : moebiusAtInfinity G ∞ = ∞ := by rw [← ei, hG, hgy]
  have Ginv : ∀ p, moebiusAtInfinity G (moebiusAtInfinity G p) = p := fun p => by
    obtain ⟨p, rfl⟩ := e.surjective p
    rw [hG, hG, hinv]
  have hneg : ∀ z : ℂ, moebiusAtInfinity G (z : OnePoint ℂ) = ((-z : ℂ) : OnePoint ℂ) :=
    moebiusAtInfinity_eq_neg G0 Gi (Ginv _) fun h => hz₀ (e.injective (by
      rw [← hG, show e z₀ = ((1 : ℂ) : OnePoint ℂ) from hN1, h]))
  obtain ⟨ψ, rfl⟩ := hU
  set Φ : OnePoint ℂ ≃ₜ OnePoint ℂ := ((moebiusHomeomorph lowerChart).trans ψ).trans e
  set U₀ : Set (OnePoint ℂ) := ψ '' ((↑) '' {z : ℂ | 0 < z.im})
  set B : Set ℂ := Metric.closedBall (I / 2) (1 / 2)
  have himg : ((e '' U₀)ᶜ : Set (OnePoint ℂ)) = Φ '' ((↑) '' B) := by
    rw [← e.image_compl, ← ψ.image_compl, upperHalf_compl]
    simp only [← image_comp]
    rfl
  have hK : ∀ u ∈ B, ∃ w : ℂ, w ≠ 0 ∧ Φ (u : OnePoint ℂ) = (w : OnePoint ℂ) := fun u hu => by
    have hnot : Φ (u : OnePoint ℂ) ∉ e '' U₀ := by
      rw [← mem_compl_iff, himg]
      exact mem_image_of_mem _ (mem_image_of_mem _ hu)
    obtain ⟨w, hw⟩ := (OnePoint.ne_infty_iff_exists (x := Φ (u : OnePoint ℂ))).1 fun h => hnot (by
      rw [h, ← ei]
      exact mem_image_of_mem e hy)
    exact ⟨w, fun h => hnot (by rw [← hw, h, ← e0]; exact mem_image_of_mem e hx), hw.symm⟩
  choose! w hw0 hw using hK
  have hwc : ContinuousOn w B := fun u hu => by
    rw [ContinuousWithinAt, OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
    have h : Tendsto (fun a : ℂ => Φ (a : OnePoint ℂ)) (𝓝[B] u) (𝓝 (w u : OnePoint ℂ)) :=
      hw u hu ▸ ((Φ.continuous.comp OnePoint.continuous_coe).tendsto u).mono_left
        nhdsWithin_le_nhds
    exact h.congr' (eventually_mem_nhdsWithin.mono fun a ha => hw a ha)
  -- a logarithm on the disc
  set c : ℂ := I / 2
  set r : ℂ → ℂ := fun u => c + ((1 / 2 / max (1 / 2) ‖u - c‖ : ℝ) : ℂ) * (u - c)
  have hmax : ∀ u : ℂ, 0 < max (1 / 2) ‖u - c‖ := fun u => lt_max_of_lt_left (by norm_num)
  have hrB : ∀ u, r u ∈ B := fun u => by
    rw [Metric.mem_closedBall, dist_eq_norm]
    show ‖c + _ - c‖ ≤ _
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) (hmax u)), div_mul_eq_mul_div,
      div_le_iff₀ (hmax u)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hrid : ∀ u ∈ B, r u = u := fun u hu => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hu
    show c + ((1 / 2 / max (1 / 2) ‖u - c‖ : ℝ) : ℂ) * (u - c) = u
    rw [max_eq_left hu, div_self (by norm_num : (1 / 2 : ℝ) ≠ 0), ofReal_one, one_mul,
      add_sub_cancel]
  have hrc : Continuous r := by
    simp only [r]
    fun_prop (disch := exact fun u => (hmax u).ne')
  obtain ⟨θ, hθc, hθ⟩ := Port.exists_continuous_log (X := ℂ)
    (hwc.comp_continuous hrc hrB) fun u => hw0 _ (hrB u)
  -- the symmetry of the disc
  have hsym : ∀ u ∈ B, ∃ v ∈ B, w v = -w u := fun u hu => by
    have h1 : moebiusAtInfinity G (Φ (u : OnePoint ℂ)) ∈ (e '' U₀)ᶜ := by
      rintro ⟨p, hp, hpe⟩
      have h2 : Φ (u : OnePoint ℂ) ∈ (e '' U₀)ᶜ := himg ▸ mem_image_of_mem _ (mem_image_of_mem _ hu)
      exact h2 ⟨_, hgU hp, by rw [← hG, hpe, Ginv]⟩
    rw [himg] at h1
    obtain ⟨_, ⟨v, hv, rfl⟩, hve⟩ := h1
    refine ⟨v, hv, OnePoint.coe_injective ?_⟩
    rw [← hw v hv, hve, hw u hu, hneg]
  choose! s hsB hs using hsym
  have hsc : ContinuousOn s B := fun u hu => by
    have hcomp : ∀ a ∈ B, ((s a : ℂ) : OnePoint ℂ) =
        Φ.symm (moebiusAtInfinity G (Φ (a : OnePoint ℂ))) := fun a ha => by
      rw [Homeomorph.eq_symm_apply, hw a ha, hneg, hw _ (hsB a ha), hs a ha]
    rw [ContinuousWithinAt, OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff]
    refine (((Φ.symm.continuous.comp ((moebiusHomeomorph G).continuous.comp (Φ.continuous.comp
      OnePoint.continuous_coe))).tendsto u).mono_left nhdsWithin_le_nhds).congr'
      (eventually_mem_nhdsWithin.mono fun a ha => (hcomp a ha).symm) |>.trans ?_
    rw [hcomp u hu]
    exact le_rfl
  set D : ℂ → ℂ := fun u => θ (s (r u)) - θ (r u)
  have hD : Continuous D := ((hθc.comp (hsc.comp_continuous hrc hrB))).sub (hθc.comp hrc)
  have hexp : ∀ u ∈ B, exp (θ u) = w u := fun u hu => by rw [hθ u, comp_apply, hrid u hu]
  have hDexp : ∀ u, exp (D u) = -1 := fun u => by
    rw [exp_sub, hexp _ (hsB _ (hrB u)), hexp _ (hrB u), hs _ (hrB u),
      neg_div, div_self (hw0 _ (hrB u))]
  have hdisc : IsPreconnected (range D) := isPreconnected_range hD
  have hconst : ∀ u v, D u = D v := fun u v => by
    have hsub : range D ⊆ range fun n : ℤ => Real.pi * I + n * (2 * Real.pi * I) := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 ((hDexp a).trans exp_pi_mul_I.symm)
      exact ⟨n, hn.symm⟩
    exact ((Set.countable_range _).isTotallyDisconnected _ hsub hdisc) (mem_range_self u)
      (mem_range_self v)
  have hcB : c ∈ B := Metric.mem_closedBall_self (by norm_num)
  have hss : s (s c) = c := by
    have h1 := hw _ (hsB _ (hsB c hcB))
    rw [hs _ (hsB c hcB), hs c hcB, neg_neg, ← hw c hcB] at h1
    exact OnePoint.coe_injective (Φ.injective h1)
  have h2 := hconst (s c) c
  simp only [D, hrid c hcB, hrid _ (hsB c hcB), hss] at h2
  have h3 : D c = 0 := by
    simp only [D, hrid c hcB]
    linear_combination (-(1 : ℂ) / 2) * h2
  have := hDexp c
  rw [h3, exp_zero] at this
  norm_num at this

end Kleinian.Gluing
