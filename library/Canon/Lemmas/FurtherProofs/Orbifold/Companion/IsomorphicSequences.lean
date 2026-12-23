/-
Sequences of connections on isomorphic bundles over a four-orbifold with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.RelativeSequences
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Equations
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.CutFamily
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Ends

/-!
# Sequences of connections on isomorphic bundles

## Main results

* `FurtherProofs.Orbifold.SliceDatum.IsNear.gaugeTransform`: transforms of a connection near a
  class.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreNearUntil.of_gaugeTransform`: connections on
  isomorphic bundles are near the same classes far out, and have the same charge.
-/

open scoped Manifold Quaternion Topology ENNReal NNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]

/-- **Transforms of connections near a class** are near this class. -/
theorem SliceDatum.IsNear.gaugeTransform {N : SliceDatum J} {δ : ℝ}
    {A : N.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {s : N.CriticalClass} (h : N.IsNear δ A s)
    {g : N.Slice → ℍ[ℝ]} (hg : g ∈ N.bundle.gaugeGroup) :
    N.IsNear δ (N.bundle.gaugeTransform g A) s := by
  obtain ⟨X, hX, u, hu, h⟩ := h
  have h1 : (g * fun y => (g y)⁻¹) = 1 :=
    funext fun y => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hg y)
  refine ⟨X, hX, _, mul_mem (inv_mem_gaugeGroup hg) hu, fun y => ?_⟩
  rw [← gaugeTransform_mul hg (mul_mem (inv_mem_gaugeGroup hg) hu), ← mul_assoc, h1, one_mul]
  exact h y

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T T₀ : MetricFrame I M 4} {F : QuaternionBundle T} {F₀ : QuaternionBundle T₀}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {C : Set M} {ι : Type*}
  {l : Filter ι} {T₁ T₂ : ι → MetricFrame I M 4} {F₁ : ∀ n, QuaternionBundle (T₁ n)}
  {F₂ : ∀ n, QuaternionBundle (T₂ n)} {A₁ A₂ : ι → M → FormSpace} {t : ι → ℝ}
  {u : ∀ k, (N k).CriticalClass} {q : ℝ}

/-- **Connections on isomorphic bundles** are near the same classes far out, if the isomorphisms are
gauge transformations there, and their charges tend to the same number. -/
theorem QuaternionBundle.Ends.AreNearUntil.of_gaugeTransform (h : W.AreNearUntil F₁ l A₁ t u q)
    (hF : F₀.IsRelative F C) (hWC : ∀ x, 0 < W.time x → x ∈ C)
    (hT : ∀ n, (T₂ n).volume = (T₁ n).volume)
    (hA : ∀ᶠ n in l, ∀ x, (F₂ n).HasSameCurvature (F₁ n) (A₂ n) (A₁ n) x) {r : ℝ}
    (hg : ∀ᶠ n in l, ∃ g : M → ℍ[ℝ], ∀ x, r ≤ W.time x →
      (F.IsSmoothAt g x ∧ ‖g x‖ = 1) ∧ A₂ n x = F.gaugeTransform g (A₁ n) x) :
    (hF.ends W hWC).AreNearUntil F₂ l A₂ t u q where
  tendsto := h.tendsto
  exists_lintegral_le := by
    obtain ⟨c, hc⟩ := h.exists_lintegral_le
    refine ⟨c, ?_⟩
    filter_upwards [hc, hA] with n h1 h2
    simp only [hT, (h2 _).endDensity_eq]
    exact h1
  exists_lintegral_lt_le {δ} hδ := by
    obtain ⟨R, hR⟩ := h.exists_lintegral_lt_le hδ
    refine ⟨R, fun r => ?_⟩
    filter_upwards [hR r, hA] with n h1 h2
    simp only [hT, (h2 _).endDensity_eq]
    exact h1
  exists_isNear {δ} hδ := by
    obtain ⟨R, hR⟩ := h.exists_isNear hδ
    refine ⟨max R (max r 1), ?_⟩
    filter_upwards [hR, hg] with n h1 ⟨g, h2⟩ k s hs hst
    obtain ⟨hR, h3⟩ := max_le_iff.1 hs
    obtain ⟨h4, h5⟩ := max_le_iff.1 h3
    have h6 (y : (N k).Slice) := h2 ((W.endAt k).map (s, y))
      (h4.trans_eq (W.time_map k (p := (s, y)) (one_pos.trans_le h5)).symm)
    obtain ⟨h7, h8⟩ := (W.toEnd k).slice_gaugeTransform_of_forall (one_pos.trans_le h5)
      fun y => (h6 y).1
    have h9 : ((hF.ends W hWC).toEnd k).slice (A₂ n) s =
        (W.toEnd k).slice (F.gaugeTransform g (A₁ n)) s :=
      funext fun y => PiLp.ext fun i => congrArg (fun v : FormSpace => v i.succ) (h6 y).2
    exact (h9.trans (h8 _)) ▸ (h1 k s hR hst).gaugeTransform h7
  tendsto_charge := by
    refine h.tendsto_charge.congr' ?_
    filter_upwards [hA] with n h1
    simp only [hT, (h1 _).chargeDensity_eq]
    rfl

end FurtherProofs.Orbifold
