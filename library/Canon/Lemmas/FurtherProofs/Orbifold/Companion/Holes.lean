/-
Energy which concentrates at points of a four-orbifold can be removed.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Fill
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalEquivalence

/-!
# Removing energy which concentrates at points

Let the energy of connections over a four-orbifold concentrate at finitely many points.  It can be
removed if near these points, off smaller and smaller holes, the connections have gauges in which
they extend over the holes without concentration.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.CanBeFilled F l A S`: this property.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.canBeFilled`: it holds for connections which become
  anti-self-dual.
* `FurtherProofs.Orbifold.QuaternionBundle.CanBeFilled.of_gaugeTransform`: connections in other
  gauges.
-/

open scoped Quaternion Topology ENNReal
open Set MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace selfDualForm)

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {l : Filter κ}
  {A : κ → M → FormSpace} {S : Set M}

variable (F l A S) in
/-- Near `S` there are connections `A' n` without concentration, which become anti-self-dual, and
which are `A n` in the gauges `v n` off smaller and smaller holes. -/
def CanBeFilled : Prop :=
  ∀ N ∈ 𝓝ˢ S, ∃ (O : Set M) (v : κ → M → ℍ[ℝ]) (A' : κ → M → FormSpace),
    IsOpen O ∧ S ⊆ O ∧ O ⊆ N ∧ (∀ n, F.IsConnection (A' n)) ∧
    (∀ V ∈ 𝓝ˢ S, ∀ᶠ n in l, ∀ y ∈ O \ V, (F.IsSmoothAt (v n) y ∧ ‖v n y‖ = 1) ∧
      A' n y = F.gaugeTransform (v n) (A n) y) ∧
    (∀ x ∈ S, F.IsCalmAt l A' x) ∧
    ∀ x ∈ S, ∃ V ∈ 𝓝 x, ∀ p ∈ errorExponents, Tendsto (fun n =>
      eLpNorm (selfDualForm (F.selfDualCurvature (A' n))) p (T.volume.restrict V)) l (𝓝 0)

/-- **Energy which concentrates at finitely many points** can be removed, if the connections become
anti-self-dual near these points. -/
theorem canBeFilled [I.Boundaryless] [T2Space M] {ρ : κ → ℝ} (hρ : Tendsto ρ l atTop)
    (hA : ∀ n, F.IsConnection (A n)) (hS : S.Finite) (hx : ∀ x ∈ S, ¬IsClopenOnStrata I {x})
    (hann : ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l,
      ∫⁻ y in V \ W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε)
    (hΛ : ∀ x ∈ S, ∀ ν : ℝ, 0 < ν → ∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ W ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V \ W, ∀ i,
      ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ν * √(F.energyDensity (A n) y))
    (hF : ∀ x ∈ S, ∀ᶠ y in 𝓝[≠] x, ∃ V ∈ 𝓝 y, ∀ p ∈ errorExponents, Tendsto (fun n =>
      eLpNorm (selfDualForm (F.selfDualCurvature (A n))) p (T.volume.restrict V)) l (𝓝 0)) :
    F.CanBeFilled l A S :=
  fun _ hN => exists_pair_of_finite hρ hA hS hx hann hΛ hF hN

/-- **Connections in other gauges**: the connections `B n` whose transforms are `A n` near `S`, off
smaller and smaller holes. -/
theorem CanBeFilled.of_gaugeTransform (h : F.CanBeFilled l A S) {B : κ → M → FormSpace}
    {w : κ → M → ℍ[ℝ]} {U : Set M} (hU : U ∈ 𝓝ˢ S) (hB : ∀ V ∈ 𝓝ˢ S, ∀ᶠ n in l, ∀ y ∈ U \ V,
      (F.IsSmoothAt (w n) y ∧ ‖w n y‖ = 1) ∧ A n y = F.gaugeTransform (w n) (B n) y) :
    F.CanBeFilled l B S := fun N hN => by
  obtain ⟨O, v, A', hO, hSO, hON, hA', hv, hc⟩ := h (N ∩ U) (inter_mem hN hU)
  refine ⟨O, fun n => w n * v n, A', hO, hSO, hON.trans inter_subset_left, hA', fun V hV => ?_, hc⟩
  filter_upwards [hv V hV, hB V hV] with n h1 h2 y hy
  obtain ⟨⟨h3, h4⟩, h5⟩ := h1 y hy
  obtain ⟨⟨h6, h7⟩, h8⟩ := h2 y ⟨(hON hy.1).2, hy.2⟩
  exact ⟨⟨isSmoothAt_mul h6 h3, by simp [h4, h7]⟩, h5.trans ((gaugeTransform_apply_congr _ h8).trans
    (gaugeTransform_mul_apply h6.isDiffAt h3.isDiffAt
      (norm_ne_zero_iff.1 (h7.trans_ne one_ne_zero)) _).symm)⟩

end FurtherProofs.Orbifold.QuaternionBundle
