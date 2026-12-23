/-
Connections over orbifolds which tend to each other at the ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.NearLimits
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ExactLimits

/-!
# Connections which tend to each other

Connections over a four-orbifold with ends have the same limits if they tend to each other at the
ends.  Two solutions whose difference is small do so after a gauge transformation.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.isAsymptotic_iff`: **the same limits**.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isAsymptotic_of_mem_near`: given limits.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isAsymptotic_of_isNear`: solutions.
-/

open scoped NNReal Quaternion
open Filter
open FurtherProofs.InstantonKnot (norm_imaginaryPart_le tendsto_mul_exp toForm_conjugate
  toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {s : M → ℝ} {A B C : M → FormSpace}

namespace IsAsymptotic

theorem of_eq {c : ℝ} (h : ∀ x, c ≤ s x → B x = A x) : F.IsAsymptotic s A B :=
  ⟨⟨0, 0, c, .zero, fun x hx => by simp [h x hx]⟩, fun hη => ⟨c, fun x hx => by
    rw [h x hx, sub_self, norm_zero]
    exact hη.le⟩⟩

theorem symm (h : F.IsAsymptotic s A B) : F.IsAsymptotic s B A := by
  obtain ⟨K, u, c, hK, hu⟩ := h.exists_isJet
  refine ⟨⟨(-1 : ℝ) • K, fun x => (-1 : ℝ) • u x, c, hK.smul (-1), fun x hx => ?_⟩, fun hη => ?_⟩
  · rw [hu x hx, map_smul, neg_one_smul, add_neg_cancel_right]
  · simpa only [norm_sub_rev] using h.exists_norm_le hη

theorem trans (h : F.IsAsymptotic s A B) (h' : F.IsAsymptotic s B C) : F.IsAsymptotic s A C := by
  obtain ⟨K, u, c, hK, hu⟩ := h.exists_isJet
  obtain ⟨L, v, d, hL, hv⟩ := h'.exists_isJet
  refine ⟨⟨K + L, fun x => u x + v x, max c d, hK.add hL, fun x hx => ?_⟩, fun {η} hη => ?_⟩
  · obtain ⟨h1, h2⟩ := max_le_iff.1 hx
    rw [hv x h2, hu x h1, map_add, add_assoc]
  · obtain ⟨c, hc⟩ := h.exists_norm_le (half_pos hη)
    obtain ⟨d, hd⟩ := h'.exists_norm_le (half_pos hη)
    refine ⟨max c d, fun x hx => ?_⟩
    obtain ⟨h1, h2⟩ := max_le_iff.1 hx
    exact (norm_sub_le_norm_sub_add_norm_sub _ (B x) _).trans
      ((add_le_add (hd x h2) (hc x h1)).trans_eq (add_halves η))

end IsAsymptotic

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {b : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

/-- **The same limits**: connections which tend to each other. -/
theorem Ends.isAsymptotic_iff (h : F.IsAsymptotic W.time A B) :
    W.IsAsymptotic A b ↔ W.IsAsymptotic B b :=
  ⟨fun ⟨A₀, c, h0, h1⟩ => ⟨A₀, c, h0, h1.trans h⟩,
    fun ⟨A₀, c, h0, h1⟩ => ⟨A₀, c, h0, h1.trans h.symm⟩⟩

/-- Connections with the same limits tend to each other. -/
theorem Ends.IsAsymptotic.isAsymptotic (h : W.IsAsymptotic A b) (h' : W.IsAsymptotic B b) :
    F.IsAsymptotic W.time A B := by
  obtain ⟨A₀, c, hA₀, h⟩ := h
  obtain ⟨B₀, d, hB₀, h'⟩ := h'
  refine (h.symm.trans (.of_eq (c := max (max c d) 0 + 1) fun x hx => ?_)).trans h'
  obtain ⟨⟨h1, h2⟩, h3⟩ : (c < W.time x ∧ d < W.time x) ∧ 0 < W.time x := by
    simpa only [max_lt_iff] using (lt_add_one _).trans_le hx
  obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq h3
  rw [W.isEndSystem.apply_map k p hp] at h1 h2
  exact (hB₀ k p.1 p.2 h2).trans (hA₀ k p.1 p.2 h1).symm

variable [I.Boundaryless] [T2Space M]

/-- **Gauge transforms** by one gauge transformation with bounded derivatives. -/
theorem IsAsymptotic.gaugeTransform (h : F.IsAsymptotic s A B) (g : F.boundedGaugeGroup) :
    F.IsAsymptotic s (F.gaugeTransform g.1.1 A) (F.gaugeTransform g.1.1 B) := by
  obtain ⟨K, u, c, hK, hu⟩ := h.exists_isJet
  have h1 : (fun x => ((g⁻¹).1.1 x)⁻¹) = g.1.1 := funext fun x => inv_inv _
  refine ⟨⟨conjugateJets g⁻¹ K, _, c, isJet_conjugateJets g⁻¹ hK, fun x hx => ?_⟩, fun hη => ?_⟩
  · have h2 := congrFun (gaugeTransform_inv_add (g⁻¹).1.2 A (B - A)) x
    rw [add_sub_cancel, h1] at h2
    rw [h2, Pi.add_apply, toForm_conjugate, Pi.sub_apply, hu x hx, add_sub_cancel_left]
  · obtain ⟨c, hc⟩ := h.exists_norm_le hη
    exact ⟨c, fun x hx =>
      (norm_gaugeTransform_sub_gaugeTransform (g.1.2.2 x) B A).trans_le (hc x hx)⟩

namespace Ends

variable [J.Boundaryless] [Finite κ]

/-- Connections whose difference decays exponentially tend to each other. -/
theorem isAsymptotic_of_exp (hA : F.IsConnection A) (hB : F.IsConnection B) {δ : ℝ} (hδ : 0 < δ)
    {C : ℝ≥0} (hC : ∀ x, F.forms.orderSize 1 (fun x => B x - A x) x ≤
      C * ENNReal.ofReal (Real.exp (-δ * W.time x))) : F.IsAsymptotic W.time A B := by
  have hz := hB.sub hA
  obtain ⟨-, K, hK⟩ := exists_isJet_of_exp (W := W) hz.isSmooth_imaginaryPart hδ (C := C) fun x =>
    ((isParallel_imaginaryPart (F := F)).orderSize_le norm_imaginaryPart_le 1 hz.1 x).trans (hC x)
  refine ⟨⟨K, _, 0, hK, fun x _ => ?_⟩, fun hη => ?_⟩
  · rw [toForm_imaginaryPart (hz.2 x), Pi.sub_apply, add_sub_cancel]
  · obtain ⟨c, hc⟩ := eventually_atTop.1 ((tendsto_mul_exp hδ C).eventually_le_const hη)
    exact ⟨c, fun x hx => ((exists_norm_le_of_exp hz.1 hδ hC).1 x).trans (hc _ hx)⟩

variable [∀ k, ConnectedSpace (N k).Slice]

/-- **Solutions near given critical connections** tend to them after a gauge transformation. -/
theorem exists_isAsymptotic_of_mem_near (hN : ∀ k, (N k).term.IsRegular) (hA : F.IsConnection A)
    {B : ∀ k, {B // (N k).term.IsCritical B}} (hB : A ∈ W.near B)
    (hs : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R) :
    ∃ g ∈ F.gaugeGroup, W.IsAsymptotic (F.gaugeTransform g A) fun k => (B k).1 := by
  obtain ⟨g, hg, A₁, hA₁, hAB, δ, hδ, h⟩ := W.exists_orderSize_sub_le_exp_of_mem_near hN hA hB hs
  obtain ⟨C, hC⟩ := h 1
  exact ⟨g, hg, A₁, 1, hAB, isAsymptotic_of_exp hA₁ (hA.gaugeTransform hg) hδ hC⟩

/-- **Solutions which are near each other** tend to each other after a gauge transformation. -/
theorem exists_isAsymptotic_of_isNear (hN : ∀ k, (N k).term.IsRegular) (hA : F.theory.IsField A)
    {x : ∀ k, (N k).CriticalClass} (hx : A ∈ W.withLimits x)
    (hs : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter A R)
    (hB : F.theory.IsField B) (hs' : ∀ k, ∃ R, (W.toEnd k).IsSolutionAfter B R)
    (h : T.IsNear B A) :
    ∃ g : F.boundedGaugeGroup, F.IsAsymptotic W.time A (F.gaugeTransform g.1.1 B) := by
  obtain ⟨g₀, hg₀, b, -, h1⟩ := exists_isAsymptotic hN hA.1 hx hs
  have h2 := h1.mem_near (hA.1.gaugeTransform hg₀)
  obtain ⟨g, hg⟩ := exists_boundedGaugeGroup hA (isField_of_mem_near (hA.1.gaugeTransform hg₀) h2)
    ⟨g₀, hg₀, rfl⟩
  rw [← hg] at h1 h2
  obtain ⟨A₀, R, hA₀, h3, h4⟩ := h2
  have hgB := isField_gaugeTransform g hB
  obtain ⟨u, hu, h6⟩ := exists_isAsymptotic_of_mem_near (W := W) hN hgB.1
    ⟨A₀, R, hA₀, (isNear_gaugeTransform h g.1.2).trans h3, h4⟩ fun k => by
      obtain ⟨r, hr⟩ := hs' k
      exact ⟨max r 0, .gaugeTransform (fun t y ht => hr t y ((le_max_left _ _).trans_lt ht))
        (le_max_right _ _) hB.1 g.1.2⟩
  obtain ⟨v, hv⟩ := exists_boundedGaugeGroup hgB (isField_of_mem_near (hgB.1.gaugeTransform hu)
    (h6.mem_near (hgB.1.gaugeTransform hu))) ⟨u, hu, rfl⟩
  have h7 : F.gaugeTransform (g.1.1 * (g⁻¹).1.1) A = A := (congrArg (F.gaugeTransform · A) (funext
    fun x => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup g.1.2 x))).trans (gaugeTransform_one A)
  have h8 := (h1.isAsymptotic (hv ▸ h6)).gaugeTransform g⁻¹
  rw [← gaugeTransform_mul g.1.2 (g⁻¹).1.2, ← gaugeTransform_mul g.1.2 v.1.2,
    ← gaugeTransform_mul (mul_mem g.1.2 v.1.2) (g⁻¹).1.2, h7] at h8
  exact ⟨g * v * g⁻¹, h8⟩

end Ends

end FurtherProofs.Orbifold.QuaternionBundle
