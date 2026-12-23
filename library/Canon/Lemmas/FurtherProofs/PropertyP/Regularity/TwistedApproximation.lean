/-
Approximations of twisted forms with bounds of the derivatives.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.OrderSize
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.TwistedTest

/-!
# Approximations of twisted forms

A twisted form of class `L²_m` is on each compact set the limit in square mean of smooth connections
with supports in one compact set which are bounded in `L²_m`: cut it off, approximate it and average
over the group.

## Main results

* `FurtherProofs.PropertyP.IsTwist.eLpNorm_average_le`: averages do not increase norms.
* `FurtherProofs.PropertyP.IsTwist.exists_seq_isConnection`: the approximation.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

section Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {V : Type*} [NormedAddCommGroup V]

/-- The translates of a compact set. -/
private theorem IsTwist.isCompact_setOf_exists_smul_mem (ht : IsTwist e q) {S : Set M}
    (hS : IsCompact S) : IsCompact {x : M | ∃ g : G, g • x ∈ S} := by
  have h : {x : M | ∃ g : G, g • x ∈ S} = ⋃ g : G, (ht.homeomorph g) ⁻¹' S := by
    ext x
    simp only [mem_iUnion]
    rfl
  rw [h]
  exact isCompact_iUnion fun g => (ht.homeomorph g).isCompact_preimage.2 hS

variable [IsManifold I ∞ M]

/-- Averages commute with the derivatives along a word of the frame. -/
private theorem IsTwist.foldr_frameDeriv_average [NormedSpace ℝ V] {r : G → V →L[ℝ] V}
    (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ) {p : V →L[ℝ] V} {w : M → V}
    (hw : ContMDiff I 𝓘(ℝ, V) ∞ w) (l : List ι) :
    l.foldr (frameDeriv e) (average r p w) = average r p (l.foldr (frameDeriv e) w) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [List.foldr_cons, ih]
    exact funext fun x => ht.frameDeriv_average (contMDiff_foldr_frameDeriv he hw l) i x

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [Fintype ι]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}

/-- **Averages do not increase norms.** -/
theorem IsTwist.eLpNorm_average_le (ht : IsTwist e q) (h : IsIsometricAction r V₀) {f : M → V}
    {p : ℝ≥0∞} (hf : AEStronglyMeasurable f (frameVolume e)) (hp : 1 ≤ p) :
    eLpNorm (average r V₀.starProjection f) p (frameVolume e) ≤ eLpNorm f p (frameVolume e) := by
  have hm (g : G) : AEStronglyMeasurable (fun x => r g⁻¹ (V₀.starProjection (f (g • x))))
      (frameVolume e) :=
    ((r g⁻¹).continuous.comp V₀.starProjection.continuous).comp_aestronglyMeasurable
      (hf.comp_measurePreserving (ht.measurePreserving g))
  have h1 (g : G) : eLpNorm (fun x => r g⁻¹ (V₀.starProjection (f (g • x)))) p (frameVolume e) ≤
      eLpNorm f p (frameVolume e) := by
    refine (eLpNorm_mono fun x => ?_).trans_eq
      (eLpNorm_comp_measurePreserving hf (ht.measurePreserving g))
    rw [h.norm_map]
    exact V₀.norm_starProjection_apply_le _
  have h2 : average r V₀.starProjection f = (Fintype.card G : ℝ)⁻¹ •
      ∑ g : G, fun x => r g⁻¹ (V₀.starProjection (f (g • x))) := funext fun x => by
    rw [Pi.smul_apply, Finset.sum_apply]
    rfl
  have hc : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [h2, eLpNorm_const_smul]
  refine (mul_le_mul' le_rfl ((eLpNorm_sum_le (fun g _ => hm g) hp).trans
    (Finset.sum_le_sum fun g _ => h1 g))).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, enorm_inv hc,
    Real.enorm_natCast, ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _), one_mul]

end Average

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}

/-- **Approximation of twisted forms** of class `L²_m` on a compact set by connections with supports
in one compact set which are bounded in `L²_m`. -/
theorem IsTwist.exists_seq_isConnection (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    (m : ℕ) {a : M → FormSpace} (ha : MemLocFrameL2Sobolev he m a)
    (hac : IsCarried (twistForm q) imaginaryForms a) {L : Set M} (hL : IsCompact L) :
    ∃ (S : Set M) (B : ℕ → M → FormSpace) (C : ℝ≥0), IsCompact S ∧
      (∀ n, IsConnection I q (components (B n))) ∧ (∀ n j, tsupport (components (B n) j) ⊆ S) ∧
      (∀ n, eLpNorm (orderSize e m (components (B n))) 2 (frameVolume e) ≤ C) ∧
      Tendsto (fun n => eLpNorm (B n - a) 2 ((frameVolume e).restrict L)) atTop (𝓝 0) := by
  have hT := ht.isCompact_setOf_exists_smul_mem hL
  obtain ⟨χ, hχ, hχc, hχ1⟩ := exists_testCutoff e hT
  obtain ⟨S, b, hS, hb, hbs, hlim, hbd⟩ := exists_seq_contMDiff_tendsto_of_memFrameL2Sobolev he m
    hχc.isCompact (ha χ hχ hχc) fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have hi := ht.isIsometricAction_twistForm
  have hp := hi.isTwistedProjection
  set B : ℕ → M → FormSpace := fun n =>
    average (twistForm q) imaginaryForms.starProjection (b n) with hB
  have hBs (n : ℕ) : ContMDiff I 𝓘(ℝ, FormSpace) ∞ (B n) := ht.contMDiff_average (hb n)
  have hBc (n : ℕ) : IsCarried (twistForm q) imaginaryForms (B n) := hp.isCarried_average (b n)
  have hconn (n : ℕ) : IsConnection I q (components (B n)) := fun i =>
    ⟨(PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.comp_contMDiff (hBs n),
      fun x => (hBc n).mem x i, fun g x => congrArg (fun a : FormSpace => a i) ((hBc n).smul g x)⟩
  -- the derivatives
  have hfold (j : Fin 4) (l : List (Fin 4)) (hl : l.length ≤ m) : ∃ C : ℝ≥0, ∀ n,
      eLpNorm (l.foldr (frameDeriv e) (components (B n) j)) 2 (frameVolume e) ≤ C := by
    obtain ⟨C, hC⟩ := hbd l hl
    refine ⟨C, fun n => le_trans ?_ (hC n)⟩
    have h1 := foldr_frameDeriv_clm_apply he l
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) j) (hBs n)
    refine (le_of_eq (congrArg (fun f => eLpNorm f 2 _) h1)).trans ((eLpNorm_mono fun x =>
      PiLp.norm_apply_le (l.foldr (frameDeriv e) (B n) x) j).trans ?_)
    rw [hB, ht.foldr_frameDeriv_average he (hb n)]
    exact ht.eLpNorm_average_le hi
      (contMDiff_foldr_frameDeriv he (hb n) l).continuous.aestronglyMeasurable one_le_two
  obtain ⟨C, hC⟩ :=
    exists_eLpNorm_orderSize_le_of_foldr he m (fun n j => (hconn n j).1) one_le_two hfold
  have hTS := ht.isCompact_setOf_exists_smul_mem hS
  refine ⟨_, B, C, hTS, hconn, fun n j => closure_minimal (fun x hx => ?_) hTS.isClosed, hC, ?_⟩
  · by_contra h
    refine hx ?_
    have h1 (g : G) : b n (g • x) = 0 :=
      image_eq_zero_of_notMem_tsupport fun h' => h ⟨g, hbs n h'⟩
    simp [components, hB, average, h1]
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le)
      fun n => ?_
    have h1 : ∀ x ∈ L, (B n - a) x = average (twistForm q) imaginaryForms.starProjection
        (b n - fun x => χ x • a x) x := fun x hx => by
      have h2 : average (twistForm q) imaginaryForms.starProjection (fun x => χ x • a x) x =
          a x := by
        refine Eq.trans ?_ (congrFun (hp.average_eq hac) x)
        have h3 (g : G) : χ (g • x) = 1 := (hχ1 _ ⟨g⁻¹, by rwa [inv_smul_smul]⟩).1
        simp [average, h3]
      rw [Pi.sub_apply, ← h2]
      simp only [hB, average, Pi.sub_apply, map_sub, Finset.sum_sub_distrib, smul_sub]
    refine (eLpNorm_congr_ae (ae_restrict_of_forall_mem hL.measurableSet h1)).trans_le
      ((eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_)
    exact ht.eLpNorm_average_le hi ((hb n).continuous.aestronglyMeasurable.sub
      (ha χ hχ hχc).memLp.1) one_le_two

end FurtherProofs.PropertyP
