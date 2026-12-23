import Canon.Lemmas.FurtherTheorems.TangleCobordism.Patching.Surface
import Canon.FurtherTheorems.TangleMovie
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# The part of a tangle cobordism between two times

Near two times let a tangle cobordism show two tangles.  Its part between these times, with the time
changed, is a cobordism between the two tangles.

## Main definitions

* `FurtherTheorems.TangleCobordism.atTime σ A`: the preimage of the surface `A` under a change of the
  time.

## Main results

* `FurtherTheorems.TangleCobordism.exists_timeChange`: changes of the time that stay near an interval.
* `FurtherTheorems.TangleCobordism.exists_restriction`: the part of a tangle cobordism.
-/

open Set Filter FurtherTheorems.TangleMovie
open Knot (IsPositiveChart wedge)
open scoped Topology ContDiff Real

namespace FurtherTheorems.TangleCobordism

/-- There is an increasing diffeomorphism of the line onto an open interval that takes `0` and `1`
to two given points and whose values are less than `δ` away from the interval between them. -/
theorem exists_timeChange {r t δ : ℝ} (hrt : r < t) (hδ : 0 < δ) : ∃ σ ρ : ℝ → ℝ,
    ContDiff ℝ ∞ σ ∧ (∀ τ, 0 < deriv σ τ) ∧ σ 0 = r ∧ σ 1 = t ∧
      range σ = Ioo (r - δ) (t + δ) ∧ ContDiffOn ℝ ∞ ρ (range σ) ∧ ∀ τ, ρ (σ τ) = τ := by
  obtain ⟨L, hL, hL'⟩ : ∃ L > 0, L * (π / 2) = (t - r) / 2 + δ :=
    ⟨((t - r) / 2 + δ) / (π / 2), div_pos (by linarith) (by positivity), by field_simp⟩
  have h0 : 0 < (t - r) / 2 / L := div_pos (by linarith) hL
  have h1 : (t - r) / 2 / L < π / 2 := by
    rw [div_lt_iff₀ hL]
    linarith
  have hK := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  generalize hKe : Real.tan ((t - r) / 2 / L) = K at hK
  have hA : Real.arctan K = (t - r) / 2 / L := by
    rw [← hKe, Real.arctan_tan (by linarith) h1]
  let σ : ℝ → ℝ := fun τ => (r + t) / 2 + L * Real.arctan (K * (2 * τ - 1))
  let ρ : ℝ → ℝ := fun u => (Real.tan ((u - (r + t) / 2) / L) / K + 1) / 2
  have hd : ∀ τ, HasDerivAt σ (L * (1 / (1 + (K * (2 * τ - 1)) ^ 2) * (K * (2 * 1)))) τ := fun τ =>
    (((((hasDerivAt_id τ).const_mul 2).sub_const 1).const_mul K).arctan.const_mul L).const_add _
  have hm : ∀ u ∈ Ioo (r - δ) (t + δ), (u - (r + t) / 2) / L ∈ Ioo (-(π / 2)) (π / 2) := by
    intro u hu
    constructor
    · rw [lt_div_iff₀ hL]
      linarith [hu.1]
    · rw [div_lt_iff₀ hL]
      linarith [hu.2]
  have hr : range σ = Ioo (r - δ) (t + δ) := by
    ext u
    constructor
    · rintro ⟨τ, rfl⟩
      have h2 := mul_lt_mul_of_pos_left (Real.neg_pi_div_two_lt_arctan (K * (2 * τ - 1))) hL
      have h3 := mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two (K * (2 * τ - 1))) hL
      constructor <;> simp only [σ] <;> linarith
    · intro hu
      refine ⟨ρ u, ?_⟩
      have h2 := hm u hu
      have h3 : K * (2 * ρ u - 1) = Real.tan ((u - (r + t) / 2) / L) := by
        simp only [ρ]
        field_simp
        ring
      simp only [σ]
      rw [h3, Real.arctan_tan h2.1 h2.2]
      field_simp
      ring
  refine ⟨σ, ρ, contDiff_const.add (contDiff_const.mul (Real.contDiff_arctan.comp (by fun_prop))),
    fun τ => ?_, ?_, ?_, hr, ?_, fun τ => ?_⟩
  · rw [(hd τ).deriv]
    positivity
  · simp only [σ]
    rw [show K * (2 * 0 - 1) = -K by ring, Real.arctan_neg, hA]
    field_simp
    ring
  · simp only [σ]
    rw [show K * (2 * 1 - 1) = K by ring, hA]
    field_simp
    ring
  · rw [hr]
    intro u hu
    have h2 := (Real.contDiffAt_tan (n := ∞)).2 (Real.cos_pos_of_mem_Ioo (hm u hu)).ne'
    have h3 : ContDiffAt ℝ ∞ (fun u => (u - (r + t) / 2) / L) u := by fun_prop
    exact ((((ContDiffAt.comp (g := Real.tan) u h2 h3).div_const K).add
      contDiffAt_const).div_const 2).contDiffWithinAt
  · simp only [σ, ρ]
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hL.ne', Real.tan_arctan]
    field_simp
    ring

section AtTime

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {σ ρ : ℝ → ℝ}

/-- The preimage of a surface under a change of the time. -/
noncomputable def atTime (σ : ℝ → ℝ) (A : Surface (E × ℝ)) : Surface (E × ℝ) :=
  ({p | (p.1, σ p.2) ∈ A.1}, fun p =>
    let D := (ContinuousLinearMap.id ℝ E).prodMap (deriv σ p.2 • ContinuousLinearMap.id ℝ ℝ)
    ((A.2 (p.1, σ p.2)).1.comp D, (A.2 (p.1, σ p.2)).2.comp D))

theorem wedge_atTime (A : Surface (E × ℝ)) (p u v : E × ℝ) :
    wedge ((atTime σ A).2 p) u v =
      wedge (A.2 (p.1, σ p.2)) (u.1, deriv σ p.2 * u.2) (v.1, deriv σ p.2 * v.2) := rfl

/-- The preimage of a smooth oriented surface is one. -/
theorem exists_chart_atTime (hσ : ContDiff ℝ ∞ σ) (hr : IsOpen (range σ))
    (hρ : ContDiffOn ℝ ∞ ρ (range σ)) (hρσ : ∀ τ, ρ (σ τ) = τ) {A : Surface (E × ℝ)}
    (hA : ∀ p ∈ A.1, ∃ V φ, IsPositiveChart A.1 A.2 V φ ∧ p ∈ φ '' V) {p : E × ℝ}
    (hp : p ∈ (atTime σ A).1) :
    ∃ V φ, IsPositiveChart (atTime σ A).1 (atTime σ A).2 V φ ∧ p ∈ φ '' V := by
  obtain ⟨V, φ, hφ, q, hq, e⟩ := hA _ hp
  have hW := isPositiveChart_inter_preimage hφ (hr.preimage continuous_snd)
  have h1 : ∀ q ∈ V ∩ φ ⁻¹' (Prod.snd ⁻¹' range σ), σ (ρ (φ q).2) = (φ q).2 := by
    rintro q ⟨-, τ, hτ⟩
    rw [← hτ, hρσ]
  have h2 : ContDiffOn ℝ ∞ (fun q => ((φ q).1, ρ (φ q).2)) (V ∩ φ ⁻¹' (Prod.snd ⁻¹' range σ)) :=
    hW.contDiffOn.fst.prodMk (hρ.comp hW.contDiffOn.snd fun q hq => hq.2)
  refine ⟨_, fun q => ((φ q).1, ρ (φ q).2), ⟨hW.isOpen, h2, fun q hq q' hq' h => ?_,
    fun V' hV' ho => ?_, fun q hq => ?_⟩, q, ⟨hq, p.2, by rw [e]⟩, by simp only [e, hρσ]⟩
  · obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h
    refine hφ.2.2.1 hq.1 hq'.1 (Prod.ext h3 ?_)
    rw [← h1 q hq, ← h1 q' hq']
    exact congrArg σ h4
  · obtain ⟨U, hU, hV⟩ := hW.2.2.2.1 V' hV' ho
    refine ⟨{p | (p.1, σ p.2) ∈ U}, hU.preimage (continuous_fst.prodMk
      (hσ.continuous.comp continuous_snd)), Set.ext fun p => ?_⟩
    refine Iff.trans ?_ (Set.ext_iff.1 hV (p.1, σ p.2))
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q, hq, Prod.ext rfl (h1 q (hV' hq)).symm⟩
    · rintro ⟨q, hq, h⟩
      exact ⟨q, hq, by simp only [h, hρσ]⟩
  · have h3 : HasFDerivAt (fun q => ((φ q).1, ρ (φ q).2)) _ q :=
      ((h2.contDiffAt (hW.isOpen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have h4 : HasDerivAt σ (deriv σ (ρ (φ q).2)) (ρ (φ q).2) :=
      (hσ.differentiable (by simp) _).hasDerivAt
    have h5 := h3.fst.prodMk (h4.hasFDerivAt.comp q h3.snd)
    have h6 : (fun q => ((φ q).1, σ (ρ (φ q).2))) =ᶠ[𝓝 q] φ := by
      filter_upwards [hW.isOpen.mem_nhds hq] with q' hq'
      exact Prod.ext rfl (h1 q' hq')
    have h7 := (h5.congr_of_eventuallyEq h6.symm).fderiv
    have h8 := hW.wedge_pos hq
    rw [wedge_atTime]
    simp only [h1 q hq]
    rw [h7] at h8
    simpa [mul_comm] using h8

variable {k l : ℕ} {w h : ℝ} {A : Surface ((ℝ × ℝ × ℝ) × ℝ)} {T : TangleB k l}

/-- The levels of the preimage of a surface are those of the surface. -/
theorem isLevel_atTime (hσ : ∀ τ, 0 < deriv σ τ) {τ : ℝ} (hA : IsLevel w h A.1 A.2 T (σ τ)) :
    IsLevel w h (atTime σ A).1 (atTime σ A).2 T τ := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hA
  refine ⟨h1, h2, h3, h4, fun i s => ?_⟩
  have e : ((0, deriv σ τ * 1) : (ℝ × ℝ × ℝ) × ℝ) = deriv σ τ • (0, 1) :=
    Prod.ext (smul_zero _).symm rfl
  have e' : wedge ((atTime σ A).2 (T.curve i s, τ)) (deriv (T.curve i) s, 0) (0, 1) =
      deriv σ τ * wedge (A.2 (T.curve i s, σ τ)) (deriv (T.curve i) s, 0) (0, 1) := by
    rw [wedge_atTime, mul_zero, e]
    simp only [wedge, map_smul, smul_eq_mul]
    ring
  exact e' ▸ mul_pos (hσ τ) (h5 i s)

end AtTime

variable {k l k' l' k₀ l₀ k₁ l₁ : ℕ} {T₀ : TangleB k₀ l₀} {T₁ : TangleB k₁ l₁} {T : TangleB k l}
  {T' : TangleB k' l'}

/-- **The part of a tangle cobordism** between two times near which it shows tangles. -/
theorem exists_restriction (S : TangleMovie.TangleCobordism T₀ T₁) {r t : ℝ} (hrt : r < t)
    (h : ∀ᶠ τ in 𝓝 r, S.HasLevel T τ) (h' : ∀ᶠ τ in 𝓝 t, S.HasLevel T' τ) :
    ∃ (S' : TangleMovie.TangleCobordism T T') (σ : ℝ → ℝ), ContDiff ℝ ∞ σ ∧ StrictMono σ ∧
      σ 0 = r ∧ σ 1 = t ∧ ∀ x τ, (x, τ) ∈ S'.carrier ↔ (x, σ τ) ∈ S.carrier := by
  obtain ⟨δ, hδ, hr, ht⟩ : ∃ δ > 0, (∀ τ ∈ Ioo (r - δ) (r + δ), S.HasLevel T τ) ∧
      ∀ τ ∈ Ioo (t - δ) (t + δ), S.HasLevel T' τ := by
    obtain ⟨δ, hδ, hr⟩ := Metric.eventually_nhds_iff.1 h
    obtain ⟨δ', hδ', ht⟩ := Metric.eventually_nhds_iff.1 h'
    refine ⟨min δ δ', lt_min hδ hδ', fun τ hτ => hr ?_, fun τ hτ => ht ?_⟩ <;>
      rw [Real.dist_eq, abs_lt]
    · constructor <;> linarith [hτ.1, hτ.2, min_le_left δ δ']
    · constructor <;> linarith [hτ.1, hτ.2, min_le_right δ δ']
  obtain ⟨σ, ρ, hσ, hσ', h0, h1, hrange, hρ, hρσ⟩ := exists_timeChange hrt hδ
  have hm := strictMono_of_deriv_pos hσ'
  have hI : ∀ τ, σ τ ∈ Ioo (r - δ) (t + δ) := fun τ => hrange ▸ mem_range_self τ
  have hw := h.self_of_nhds
  have hb : ∀ᶠ τ in 𝓝 0, σ τ < r + δ :=
    hσ.continuous.continuousAt.eventually_lt continuousAt_const (by linarith)
  have ht' : ∀ᶠ τ in 𝓝 1, t - δ < σ τ :=
    continuousAt_const.eventually_lt hσ.continuous.continuousAt (by linarith)
  obtain ⟨η, hη, hb⟩ := Metric.eventually_nhds_iff.1 hb
  obtain ⟨η', hη', ht'⟩ := Metric.eventually_nhds_iff.1 ht'
  obtain ⟨K, hK, hc, hs⟩ := S.side'
  refine ⟨⟨(atTime σ (S.carrier, S.coframe)).1, (atTime σ (S.carrier, S.coframe)).2,
    S.isClosed'.preimage (continuous_fst.prodMk (hσ.continuous.comp continuous_snd)),
    fun p hp => exists_chart_atTime hσ (hrange ▸ isOpen_Ioo) hρ hρσ S.exists_chart' hp,
    ⟨K, hw.1 ▸ hw.2.1 ▸ hK, hc, fun x hx τ => (hs x hx _).trans ?_⟩,
    ⟨η, hη, fun τ hτ => ?_⟩, ⟨η', hη', fun τ hτ => ?_⟩⟩, σ, hσ, hm, h0, h1, fun x τ => Iff.rfl⟩
  · exact (hs x hx r).symm.trans (hw.2.2.2.1 x)
  · have h2 : S.HasLevel T (σ τ) := hr _ ⟨(hI τ).1, by
      rcases lt_or_ge τ 0 with h3 | h3
      · linarith [hm h3]
      · exact hb (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)⟩
    exact hw.1 ▸ hw.2.1 ▸ isLevel_atTime hσ' h2
  · have h2 : S.HasLevel T' (σ τ) := ht _ ⟨by
      rcases lt_or_ge 1 τ with h3 | h3
      · linarith [hm h3]
      · exact ht' (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith), (hI τ).2⟩
    exact hw.1 ▸ hw.2.1 ▸ isLevel_atTime hσ' h2

end FurtherTheorems.TangleCobordism
