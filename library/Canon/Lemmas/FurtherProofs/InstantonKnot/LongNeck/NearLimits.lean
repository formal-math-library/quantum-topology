/-
Connections which tend to critical connections at the ends of a four-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CalmEnd
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.FarGauge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GaugeLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Ends

/-!
# Connections near their limits

A connection which tends to critical connections at the ends of a four-manifold is bounded, and it
differs from one which is equal to them far out by a bounded form in `L²`.  Its gauge transforms
with limits tend to critical connections of the same classes.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsAsymptotic.mem_near`
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.IsAsymptotic.exists_isCritical`
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.sgn_nearSigns`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
  {A A₁ : M → FormSpace} [BoundarylessManifold I M] [T2Space M]

omit [J.Boundaryless] in
/-- Connections whose difference is bounded and in `L²` far out. -/
theorem isNear_of_far (W : F.Ends N ε) (hA : F.IsConnection A)
    (hA₁ : F.IsConnection A₁) {c C : ℝ} (hC : ∀ x, c < W.time x → ‖A x - A₁ x‖ ≤ C)
    (hL : MemLp (fun x => A x - A₁ x) 2 (T.volume.restrict {x | c < W.time x})) :
    T.IsNear A A₁ := by
  have hs : F.forms.IsSmooth (A - A₁) := hA.1.sub hA₁.1
  have hK : IsCompact {x | W.time x ≤ c} := W.isEndSystem.isCompact_le c
  have hKc : {x | W.time x ≤ c}ᶜ = {x | c < W.time x} := by
    ext x
    simp
  constructor
  · have hL' : MemLp (A - A₁) 2 (T.volume.restrict {x | W.time x ≤ c}ᶜ) := hKc ▸ hL
    have h1 := ((memLp_indicator_iff_restrict hK.measurableSet).2 (hs.memLp_restrict 2 hK)).add
      ((memLp_indicator_iff_restrict hK.measurableSet.compl).2 hL')
    rwa [indicator_self_add_compl] at h1
  · obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hs.continuous_norm.continuousOn
    refine ⟨max C D, fun x => ?_⟩
    rcases le_or_gt (W.time x) c with hx | hx
    · exact ((norm_norm _).symm.trans_le (hD x hx)).trans (le_max_right _ _)
    · exact (hC x hx).trans (le_max_left _ _)

variable {B : ∀ k, {B // (N k).term.IsCritical B}}

/-- **Connections which tend to critical connections** are near them. -/
theorem IsAsymptotic.mem_near (h : W.IsAsymptotic A fun k => (B k).1) (hA : F.IsConnection A) :
    A ∈ W.near B := by
  obtain ⟨A₁, hA₁, hAB⟩ := exists_isConnection_eq (Φ := W.toEnd) W.isEndSystem
    (b := fun k => (B k).1) fun k => (B k).2.1
  obtain ⟨A₀, c, h0, h1⟩ := h
  obtain ⟨J, u, c', hJ, hu⟩ := h1.exists_isJet
  obtain ⟨c₁, hc₁⟩ := h1.exists_norm_le one_pos
  set r := max (max c c') (max c₁ 1)
  have key (x : M) (hx : r < W.time x) : A x - A₁ x = toForm (u x) ∧ ‖A x - A₁ x‖ ≤ 1 := by
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ : (c < W.time x ∧ c' < W.time x) ∧ c₁ < W.time x ∧ 1 < W.time x := by
      simpa only [r, max_lt_iff] using hx
    have h6 : A₁ x = A₀ x := by
      obtain ⟨k, p, hp, rfl⟩ := W.isEndSystem.exists_map_eq (one_pos.trans h5)
      rw [W.isEndSystem.apply_map k p hp] at h2 h5
      exact (hAB k p.1 p.2 h5).trans (h0 k p.1 p.2 h2).symm
    rw [h6]
    exact ⟨by rw [hu x h3.le, add_sub_cancel_left], hc₁ x h4.le⟩
  refine ⟨A₁, 1, hA₁, W.isNear_of_far hA hA₁ (fun x hx => (key x hx).2) ?_, hAB⟩
  have h2 : MemLp u 2 T.volume := (Lp.memLp J.1.fst).ae_eq hJ.fst_ae_eq
  refine (h2.restrict {x | r < W.time x}).of_le ?_ ?_
  · exact (hA.1.sub hA₁.1).stronglyMeasurable.aestronglyMeasurable
  · refine (ae_restrict_mem (isOpen_lt continuous_const
      W.isEndSystem.contMDiff.continuous).measurableSet).mono fun x hx => ?_
    rw [(key x hx).1, toForm.norm_map]

/-- **Transforms of connections with critical limits** have critical limits of the same classes. -/
theorem IsAsymptotic.exists_isCritical [∀ k, ConnectedSpace (N k).Slice]
    (h : W.IsAsymptotic A fun k => (B k).1) (hA : F.IsConnection A)
    (hN : ∀ k, (N k).term.IsRegular) (hAA₁ : F.IsGaugeEquivalent A A₁)
    {B₁ : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h₁ : W.IsAsymptotic A₁ B₁) :
    ∃ B' : ∀ k, {B // (N k).term.IsCritical B}, (∀ k, (B' k).1 = B₁ k) ∧
      ∀ k, (⟦B' k⟧ : (N k).CriticalClass) = ⟦B k⟧ := by
  obtain ⟨g, hg, rfl⟩ := hAA₁
  choose C hC using fun k => (hN k).exists_hasGap (B k).2
  choose v hv hvB _ using fun k => h.exists_gaugeLimit (k := k) hA hg h₁ (hC k)
  exact ⟨fun k => ⟨B₁ k, hvB k ▸ (B k).2.gaugeTransform (hv k)⟩, fun k => rfl, fun k =>
    Quotient.sound (IsGaugeEquivalent.symm ⟨v k, hv k, hvB k⟩)⟩

variable {Λ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Ψ] [NormedSpace ℝ Ψ] [FiniteDimensional ℝ Ψ] {P : Family F Λ}
  {o : ∀ x, P.Signs (W.withLimits x)} {U : Set Λ} {x : ∀ k, (N k).CriticalClass}
  {z : Λ × (M → FormSpace)}

omit [J.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
/-- The signs at connections which tend to `B`. -/
theorem sgn_nearSigns (hx : (fun k => ⟦B k⟧) = x) (hU : z.1 ∈ U) (hB : z.2 ∈ W.near B)
    (L : Λ × F.theory.bundle.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume × Ψ) :
    (W.nearSigns o U B).sgn z L = (o x).sgn z L := by
  subst hx
  exact Problem.Signs.sgn_mono (K' := {z | z.1 ∈ U ∧ z.2 ∈ W.near B}) _ _ ⟨hU, hB⟩ L

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
