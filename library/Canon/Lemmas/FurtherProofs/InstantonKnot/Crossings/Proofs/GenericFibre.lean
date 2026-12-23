/-
A map to the circle is turned so that its fibre over one is transverse to a closed curve.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.GenericLevel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.StraightCurve
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar

/-!
# Transverse fibres by turning the circle

A map to the circle with a regular connected fibre over `1` is turned next to this fibre, so that
the new fibre over `1` is regular, connected and transverse to a closed curve.

## Main results

* `InstantonKnot.exists_transverse_turn`
-/

open Set Filter Topology Complex
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

open PropertyP InstantonFloer.Admissible

/-- The part of the circle near `1` turned by the angle `α`, and the part near `-1` fixed. -/
private def partTurn (α : ℝ) (z : ℂ) : ℂ :=
  z * exp ((α * (Real.smoothTransition (-2 * z.re) - 1) : ℝ) * I)

private theorem partTurn_of_re_nonneg {α : ℝ} {z : ℂ} (hz : 0 ≤ z.re) :
    partTurn α z = exp (-α * I) * z := by
  rw [partTurn, Real.smoothTransition.zero_of_nonpos (by linarith), mul_comm]
  push_cast
  ring_nf

private theorem partTurn_eq_one_iff {α : ℝ} (h0 : 0 ≤ α) (h1 : α < Real.pi / 2) {z : ℂ} :
    partTurn α z = 1 ↔ z = exp (α * I) := by
  have h2 : 0 ≤ (exp (α * I)).re := by
    rw [exp_ofReal_mul_I_re]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], h1.le⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h3 : z = exp ((α * (1 - Real.smoothTransition (-2 * z.re)) : ℝ) * I) := by
      rw [← mul_one (exp _), ← h, partTurn, mul_left_comm, ← exp_add]
      rw [show ((α * (1 - Real.smoothTransition (-2 * z.re)) : ℝ) : ℂ) * I +
        ((α * (Real.smoothTransition (-2 * z.re) - 1) : ℝ) : ℂ) * I = 0 by push_cast; ring,
        exp_zero, mul_one]
    have h4 : 0 ≤ z.re := by
      rw [h3, exp_ofReal_mul_I_re]
      have h5 := Real.smoothTransition.nonneg (-2 * z.re)
      have h6 := Real.smoothTransition.le_one (-2 * z.re)
      exact Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith⟩
    rw [partTurn_of_re_nonneg h4, neg_mul, exp_neg, inv_mul_eq_one₀ (exp_ne_zero _)] at h
    exact h.symm
  · rw [h, partTurn_of_re_nonneg h2, neg_mul, exp_neg, inv_mul_cancel₀ (exp_ne_zero _)]

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {E : N → ℂ} {w : Set N} {n : ℕ}
  {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}

/-- **Transverse fibres by turning the circle.**  A map to the circle is changed in its class, so
that the fibre over `1` is transverse to a closed curve. -/
theorem exists_transverse_turn (hE : IsCircleMap E)
    (hr : ∀ x, E x = 1 → Manifold.angularForm (𝓡 3) E x ≠ 0) (hE1 : IsConnected {x | E x = 1})
    (hc : IsCircles w c) :
    ∃ χ : ℂ → ℂ, χ (-1) = -1 ∧ IsCircleMap (χ ∘ E) ∧ SameClassOn univ E (χ ∘ E) ∧
      (∀ x, χ (E x) = 1 → Manifold.angularForm (𝓡 3) (χ ∘ E) x ≠ 0) ∧
        IsConnected {x | χ (E x) = 1} ∧ IsTransverseCurve (𝓡 3) (χ ∘ E) w := by
  obtain ⟨S, _, _, _, _, _, _, J, ρ, hJ, hρ⟩ := exists_isCollar hE.contMDiff hE.norm_eq_one
    (fun x hx => mfderiv_ne_zero hx (hr x hx)) hE1
  obtain ⟨α, ⟨hα0, hα1⟩, n', c', h1, h2, h3, h4⟩ :=
    hc.exists_isTransverseCurve hE (lt_min hJ.pos Real.pi_div_two_pos)
  obtain ⟨hαρ, hα⟩ := lt_min_iff.1 hα1
  have hmem : α ∈ Ioo (-ρ) ρ := ⟨by linarith [hJ.pos], hαρ⟩
  have hb : ContDiff ℝ ∞ fun z : ℂ => α * (Real.smoothTransition (-2 * z.re) - 1) :=
    contDiff_const.mul ((Real.smoothTransition.contDiff.comp
      (contDiff_const.mul reCLM.contDiff)).sub contDiff_const)
  have hχ : ContDiff ℝ ∞ (partTurn α) :=
    contDiff_id.mul ((ofRealCLM.contDiff.comp hb).mul contDiff_const).cexp
  have hs : IsCircleMap (partTurn α ∘ E) := ⟨hχ.contMDiff.comp hE.contMDiff, fun x => by
    rw [Function.comp_apply, partTurn, norm_mul, norm_exp_ofReal_mul_I, hE.norm_eq_one, mul_one]⟩
  have h5 : ∀ x, partTurn α (E x) = 1 → partTurn α ∘ E =ᶠ[𝓝 x] fun y => exp (-α * I) * E y :=
    fun x hx => by
      have h6 : 0 < (E x).re := by
        rw [(partTurn_eq_one_iff hα0.le hα).1 hx, exp_ofReal_mul_I_re]
        exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα⟩
      filter_upwards [(continuous_re.comp hE.contMDiff.continuous).continuousAt.eventually
        (lt_mem_nhds h6)] with y hy
      exact partTurn_of_re_nonneg (le_of_lt hy)
  have h6 : {x | partTurn α (E x) = 1} = (fun s => J (s, α)) '' univ := by
    ext x
    rw [mem_ofPred_eq, partTurn_eq_one_iff hα0.le hα, image_univ]
    constructor
    · intro hx
      have h7 : arg (E x) = α := by
        rw [hx, arg_exp_mul_I, toIocMod_eq_self]
        exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      obtain ⟨s, hs⟩ := hJ.exists_eq x (by rw [h7, abs_of_pos hα0]; exact hαρ)
      exact ⟨s, h7 ▸ hs⟩
    · rintro ⟨s, rfl⟩
      exact hJ.apply_eq s α hmem
  refine ⟨partTurn α, ?_, hs, ⟨fun x => α * (Real.smoothTransition (-2 * (E x).re) - 1),
    (hb.continuous.comp hE.contMDiff.continuous).continuousOn, fun _ _ => rfl⟩, fun x hx => ?_, ?_,
    n', c', h1, h2, h3, fun k t => ⟨(h4 k t).1, fun ht => ?_⟩⟩
  · rw [partTurn, neg_re, one_re, Real.smoothTransition.one_of_one_le (by norm_num)]
    simp
  · obtain ⟨s, -, rfl⟩ := h6.le hx
    have hd : HasDerivAt ((partTurn α ∘ E) ∘ fun t => J (s, t)) (((1 : ℝ) : ℂ) * I) α := by
      have h7 : HasDerivAt (fun t : ℝ => exp (-α * I) * exp (t * I)) (((1 : ℝ) : ℂ) * I) α := by
        have h8 := (((hasDerivAt_id (α : ℂ)).mul_const I).cexp.const_mul (exp (-α * I))).comp_ofReal
        refine h8.congr_deriv ?_
        rw [← mul_assoc, id, ← exp_add]
        simp
      refine h7.congr_of_eventuallyEq ?_
      have h8 : ContinuousAt (fun t => J (s, t)) α :=
        (hJ.contMDiff.continuous.comp (Continuous.prodMk_right s)).continuousAt
      filter_upwards [h8.eventually (h5 _ hx), isOpen_Ioo.mem_nhds hmem] with t ht ht'
      rw [Function.comp_apply, ht, hJ.apply_eq s t ht']
    intro h0
    refine angularForm_ne_zero_of_hasDerivAt one_ne_zero (γ := fun t => J (s, t)) ?_
      (hs.contMDiff.mdifferentiable (by simp) _) hx hd (by rw [h0]; rfl)
    exact ((hJ.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp)) α
  · rw [h6]
    exact isConnected_univ.image _
      (hJ.contMDiff.continuous.comp (Continuous.prodMk_left α)).continuousOn
  · have h7 := h5 _ ht
    have h8 := (h4 k t).2 (h7.eq_of_nhds.symm.trans ht)
    convert h8 using 2
    unfold Manifold.angularForm
    rw [h7.mfderiv_eq, h7.eq_of_nhds]

end FurtherProofs.InstantonKnot

end
