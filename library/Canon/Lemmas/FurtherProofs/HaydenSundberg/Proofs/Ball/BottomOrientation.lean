/-
Orientations of connected surfaces in a slab that correspond along the bottom.
-/
import Canon.Bridge.Proofs.Knot.Cobordism
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Ball.HeightScaling

/-!
# Orientations that agree at the bottom

A map of space-time that fixes the bottom of the slab and carries one connected cobordism with
nonempty bottom into another respects the orientations: it does so at the bottom, where both are
given by the link and the upward direction.

## Main result

* `FurtherProofs.HaydenSundberg.isPositiveFrame_of_bottom`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Knot
open Canon (SpaceTime tangentSpan)

noncomputable section

namespace FurtherProofs.HaydenSundberg

variable {n m : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {C C' : LinkCobordism L M} {G : SpaceTime → SpaceTime}

/-- **Orientations that agree at the bottom.** -/
theorem isPositiveFrame_of_bottom (hC : IsPreconnected C.surface) (hL : L.carrier.Nonempty)
    (hG : ContDiff ℝ ∞ G) (hGd : ∀ p, Injective (fderiv ℝ G p)) (h0 : ∀ x, G (x, 0) = (x, 0))
    (hup : ∀ p : SpaceTime, p.2 ∈ Ico 0 1 → 0 ≤ (G p).2) (hGC : MapsTo G C.surface C'.surface)
    {p u v : SpaceTime} (h : C.toSlab.IsPositiveFrame p u v) :
    C'.toSlab.IsPositiveFrame (G p) (fderiv ℝ G p u) (fderiv ℝ G p v) := by
  classical
  obtain ⟨B, hB, halt, hne, hpos⟩ := C'.exists_slabForm
  have hGp : ∀ p, HasFDerivAt G (fderiv ℝ G p) p := fun p =>
    (hG.differentiable (by simp) p).hasFDerivAt
  have htan : ∀ p, ∀ u ∈ tangentSpan C.surface p, fderiv ℝ G p u ∈ tangentSpan C'.surface (G p) :=
    fun p u hu => Canon.tangentSpan_le_comap (hGp p).hasFDerivWithinAt hGC hu
  -- the second orientation in a parametrization
  let D : (ℝ × ℝ → SpaceTime) → ℝ × ℝ → ℝ := fun φ q =>
    B (G (φ q)) (fderiv ℝ (G ∘ φ) q (1, 0)) (fderiv ℝ (G ∘ φ) q (0, 1))
  have hD : ∀ {V φ}, IsPositiveChart C.carrier C.coframe V φ → ∀ q ∈ V, φ q ∈ C.surface →
      D φ q ≠ 0 ∧ ∀ u v, C.toSlab.IsPositiveFrame (φ q) u v →
        (C'.toSlab.IsPositiveFrame (G (φ q)) (fderiv ℝ G (φ q) u) (fderiv ℝ G (φ q) v) ↔
          D φ q < 0) := fun {V φ} hφ q hq hqC => by
    have hd : ∀ z, fderiv ℝ (G ∘ φ) q z = fderiv ℝ G (φ q) (fderiv ℝ φ q z) := fun z =>
      DFunLike.congr_fun ((hGp (φ q)).comp q (hφ.differentiableAt hq).hasFDerivAt).fderiv z
    have hmem : ∀ z, fderiv ℝ φ q z ∈ tangentSpan C.surface (φ q) := fun z =>
      C.range_fderiv_le_tangentSpan hφ hq hqC ⟨z, rfl⟩
    refine ⟨hne _ (hGC hqC) _ ?_ _ ?_ ?_, fun u v huv => ?_⟩
    · rw [hd]
      exact htan _ _ (hmem _)
    · rw [hd]
      exact htan _ _ (hmem _)
    · refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      rw [← map_smul, ← map_smul, ← map_add, hd, ← map_zero (fderiv ℝ G (φ q))] at hab
      have h1 := hφ.injective_fderiv hq ((hGd _ hab).trans (map_zero (fderiv ℝ φ q)).symm)
      simpa [Prod.ext_iff] using h1
    · obtain ⟨z, w, rfl, rfl, hzw⟩ := (C.isPositiveFrame_toSlab_iff hφ hq hqC).1 huv
      have e := Knot.LinkCobordism.form_fderiv (φ := G ∘ φ) (q := q) (B (G (φ q)))
        (halt _ (hGC hqC)) z w
      rw [hd, hd] at e
      refine (hpos _ _ _).trans ?_
      rw [e, ← smul_eq_mul, smul_pos_iff_of_neg_left hzw]
      exact ⟨fun h => h.2.2.2, fun h => ⟨hGC hqC, htan _ _ (hmem z), htan _ _ (hmem w), h⟩⟩
  -- the orientations correspond in a locally constant way
  let T : SpaceTime → Bool := fun p => decide (∃ u v, C.toSlab.IsPositiveFrame p u v ∧
    C'.toSlab.IsPositiveFrame (G p) (fderiv ℝ G p u) (fderiv ℝ G p v))
  have hT : ∀ {V φ}, IsPositiveChart C.carrier C.coframe V φ → ∀ q ∈ V, φ q ∈ C.surface →
      (T (φ q) = true ↔ D φ q < 0) := fun {V φ} hφ q hq hqC => by
    rw [decide_eq_true_iff]
    refine ⟨fun ⟨u, v, h1, h2⟩ => ((hD hφ q hq hqC).2 u v h1).1 h2, fun h => ?_⟩
    have h1 : C.toSlab.IsPositiveFrame (φ q) (fderiv ℝ φ q (0, 1)) (fderiv ℝ φ q (1, 0)) :=
      (C.isPositiveFrame_toSlab_iff hφ hq hqC).2 ⟨_, _, rfl, rfl, by norm_num⟩
    exact ⟨_, _, h1, ((hD hφ q hq hqC).2 _ _ h1).2 h⟩
  have hTc : ContinuousOn T C.surface := fun p hp => by
    obtain ⟨V, φ, hφ, r, hr, rfl⟩ := C.exists_chart' p hp.1
    have hGφ : ContDiffOn ℝ ∞ (G ∘ φ) V := hG.comp_contDiffOn hφ.contDiffOn
    have hDc : ContinuousOn (D φ) (V ∩ φ ⁻¹' C.surface) := by
      have h1 : ∀ z, ContinuousOn (fun q => fderiv ℝ (G ∘ φ) q z) (V ∩ φ ⁻¹' C.surface) := fun z =>
        ((hGφ.continuousOn_fderiv_of_isOpen hφ.isOpen (by simp)).clm_apply
          continuousOn_const).mono inter_subset_left
      exact ((hB.comp (hGφ.continuousOn.mono inter_subset_left) fun q hq => hGC hq.2).clm_apply
        (h1 _)).clm_apply (h1 _)
    have hne := (hD hφ r hr hp).1
    obtain ⟨N, hN, hrN, hND⟩ := mem_nhdsWithin.1
      (((hDc r ⟨hr, hp⟩).mul_const (D φ r)).eventually_const_lt (mul_self_pos.2 hne))
    obtain ⟨U, hU, hUe⟩ := hφ.exists_isOpen_image (V' := N ∩ V) inter_subset_right
      (hN.inter hφ.isOpen)
    refine (continuousWithinAt_const (b := T (φ r))).congr_of_eventuallyEq ?_ rfl
    filter_upwards [inter_mem_nhdsWithin C.surface
      (hU.mem_nhds (hUe.subset ⟨r, ⟨hrN, hr⟩, rfl⟩).2)] with y hy
    obtain ⟨x, hx, rfl⟩ := hUe.superset ⟨hy.1.1, hy.2⟩
    have h1 : 0 < D φ x * D φ r := hND ⟨hx.1, hx.2, hy.1⟩
    rw [Bool.eq_iff_iff, hT hφ x hx.2 hy.1, hT hφ r hr hp]
    constructor <;> intro h2 <;> nlinarith
  -- at the bottom they correspond
  obtain ⟨_, hx⟩ := hL
  obtain ⟨i, -⟩ := L.mem_carrier.1 hx
  obtain ⟨w, hw, h1⟩ := C.toSlab.slice_zero.2 i 0
  have h2 : T (L.toPeriodOne.curve i 0, 0) = true := decide_eq_true_iff.2 ⟨_, _, h1, by
    refine ⟨hGC h1.1, htan _ _ h1.2.1, htan _ _ h1.2.2.1, ?_⟩
    obtain ⟨ε, hε, hb⟩ := C'.bottom'
    have e1 : deriv (L.toPeriodOne.curve i) 0 = (2 * Real.pi) • deriv (L i) (2 * Real.pi * 0) :=
      Link.deriv_curve_comp_const_mul (L i) _ 0
    rw [h0, fderiv_bottom hG h0, show C'.coframe (L.toPeriodOne.curve i 0, 0) = _ from
      (hb 0 hε).2 i (2 * Real.pi * 0), e1]
    have h3 := mul_pos (mul_pos Real.two_pi_pos (pow_pos (norm_pos_iff.2
      (L.deriv_ne_zero i (2 * Real.pi * 0))) 2)) (snd_fderiv_pos hG h0 hup
        (hGd (L.toPeriodOne.curve i 0, 0)) hw)
    simpa [wedge, collarCoframe, real_inner_smul_right] using h3⟩
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := C.exists_chart' p h.1.1
  exact ((hD hφ q hq h.1).2 u v h).2
    ((hT hφ q hq h.1).1 ((hC.constant hTc h.1 h1.1).trans h2))

end FurtherProofs.HaydenSundberg

end
