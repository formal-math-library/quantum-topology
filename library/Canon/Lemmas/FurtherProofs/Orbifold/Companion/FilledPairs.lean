/-
Two fillings of the same connections near different points of a four-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.EndSections
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Fillings
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.PairPatching
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.QuietLimit
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.QuietTails
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalEquivalence

/-!
# Pairs of fillings

The energy of connections over a four-orbifold with cylindrical ends concentrates at finitely many
points.  Near some of these points it is removed by one filling, near the others by another one.
The two fillings are glued to connections of other bundles, and these bundles are isomorphic to each
other.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsFilling.exists_section`: one section glues all pairs,
  in other gauges.
-/

open scoped Manifold Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
  {P : Perturbation F} {ι : Type*} {l : Ultrafilter ι} {A A₁ A₂ : ι → M → FormSpace}
  {S₁ S₂ O₁ O₂ : Set M} {u₁ u₂ : ι → M → ℍ[ℝ]}

omit [T2Space M] in
/-- The self-dual curvature of a filling is bounded in a Lebesgue space. -/
private theorem exists_eLpNorm_le {S O : Set M} {u : ι → M → ℍ[ℝ]}
    (h : F.IsFilling P.equation l A S O u A₁) {x : M} (hx : x ∈ O) : ∃ Λ : ℝ≥0, ∃ V ∈ 𝓝 x,
      ∀ᶠ n in (l : Filter ι), ∀ i,
        eLpNorm (F.selfDualCurvature (A₁ n) i) (5 / 2) (T.volume.restrict V) ≤ Λ := by
  have hp : (5 / 2 : ℝ≥0∞) ∈ errorExponents := by simp [errorExponents]
  obtain ⟨Λ, V, hV, hΛ⟩ := P.exists_eLpNorm_selfDualCurvature_le (one_le_and_ne_top hp).1 x
  obtain ⟨U, hU, hUp⟩ := h.exists_tendsto hx
  refine ⟨1 + Λ, V ∩ U, inter_mem hV hU, ?_⟩
  filter_upwards [(hUp _ hp).eventually_le_const one_pos] with n hn i
  refine (hΛ _ inter_subset_left (A₁ n) (h.isConnection n) i).trans ?_
  push_cast
  exact add_le_add ((eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_right le_rfl)).trans
    hn) le_rfl

/-- **Pairs of fillings**: over `Kᶜ` and `O` the connections are transformed so that one section
transforms them to each other for all `n`. -/
theorem QuaternionBundle.IsFilling.exists_section (W : F.Ends N ε)
    (h₁ : F.IsFilling P.equation l A S₁ O₁ u₁ A₁) (h₂ : F.IsFilling P.equation l A S₂ O₂ u₂ A₂)
    {K O : Set M} (hK : IsClosed K) (hKS : K ∈ 𝓝ˢ S₂) (hO : IsOpen O) (hKO : K ⊆ O)
    (hOS : Oᶜ ∈ 𝓝ˢ S₁) (hO₁ : Kᶜ ⊆ O₁) (hO₂ : O ⊆ O₂) (hWO : ∀ x ∈ O, W.time x ≤ 0) :
    ∃ v : M → ℍ[ℝ], (∀ x ∈ Kᶜ ∩ O, F.IsSmoothAt v x ∧ ‖v x‖ = 1) ∧ ∃ g g' : ι → M → ℍ[ℝ],
      ∀ᶠ n in l, (∀ x ∈ Kᶜ, F.IsSmoothAt (g n) x ∧ ‖g n x‖ = 1) ∧
        (∀ x ∈ O, F.IsSmoothAt (g' n) x ∧ ‖g' n x‖ = 1) ∧ ∀ x ∈ Kᶜ ∩ O,
          F.gaugeTransform (g' n) (A₂ n) x =
            F.gaugeTransform v (F.gaugeTransform (g n) (A₁ n)) x := by
  have h0 {q : ℍ[ℝ]} (hq : ‖q‖ = 1) : q ≠ 0 := norm_ne_zero_iff.1 (by simp [hq])
  have hτ := W.isEndSystem.contMDiff.continuous
  have hv : ∀ᶠ n in (l : Filter ι), ∀ x ∈ Kᶜ ∩ O, (F.IsSmoothAt ((fun y => (u₁ n y)⁻¹) * u₂ n) x ∧
      ‖((fun y => (u₁ n y)⁻¹) * u₂ n) x‖ = 1) ∧
        A₂ n x = F.gaugeTransform ((fun y => (u₁ n y)⁻¹) * u₂ n) (A₁ n) x := by
    filter_upwards [h₁.eventually hOS, h₂.eventually hKS] with n h1 h2 x hx
    obtain ⟨⟨h3, h4⟩, h5⟩ := h1 x ⟨hO₁ hx.1, fun h => h hx.2⟩
    obtain ⟨⟨h6, h7⟩, h8⟩ := h2 x ⟨hO₂ hx.2, hx.1⟩
    refine ⟨⟨isSmoothAt_mul (isSmoothAt_inv h3 (h0 h4)) h6, by simp [h4, h7]⟩, ?_⟩
    rw [h8, gaugeTransform_inv_mul h3 (h0 h4) h6 h5]
  obtain ⟨s, hs, hn⟩ := F.exists_gauge_of_pair (l := l) (O := Kᶜ) (O' := O)
    (Y := {x | W.time x < 2}) hK.isOpen_compl hO (compl_subset_iff_union.1 (by rwa [compl_compl]))
    (isOpen_lt hτ continuous_const) ((W.isEndSystem.isCompact_le 2).of_isClosed_subset
      isClosed_closure (closure_lt_subset_le hτ continuous_const))
    (fun x hx => (hWO x hx).trans_lt two_pos) (fun g hg => by
      obtain ⟨g', h1, h2⟩ := W.exists_extension one_pos one_lt_two (O := Kᶜ) (g := g)
        (fun x hx hxK => (hWO x (hKO hxK)).not_gt hx) fun x hx hx' => hg x ⟨hx, hx'⟩
      exact ⟨g', h1, fun x hx => h2 x ((hWO x hx.2).trans zero_le_one)⟩)
    h₁.isConnection h₂.isConnection hv (fun x hx => h₁.isCalmAt (hO₁ hx.1))
    (fun x hx => h₂.isCalmAt (hO₂ hx)) (fun x hx => exists_eLpNorm_le h₁ (hO₁ hx.1))
    fun x hx => exists_eLpNorm_le h₂ (hO₂ hx)
  obtain ⟨m, hm, hms⟩ := (hv.and hs).exists
  choose! g g' hg hg' hgg using hn m hms
  refine ⟨_, fun x hx => (hm x hx).1, fun n x => (g n x)⁻¹, fun n x => (g' n x)⁻¹, ?_⟩
  filter_upwards [hs, hv] with n hns hn
  have h1 (x) (hx : x ∈ Kᶜ) : F.IsSmoothAt (fun x => (g n x)⁻¹) x ∧ ‖(g n x)⁻¹‖ = 1 :=
    have h := hg n hns x hx
    ⟨isSmoothAt_inv h.1 (h0 h.2), by simp [h.2]⟩
  have h2 (x) (hx : x ∈ O) : F.IsSmoothAt (fun x => (g' n x)⁻¹) x ∧ ‖(g' n x)⁻¹‖ = 1 :=
    have h := hg' n hns x hx
    ⟨isSmoothAt_inv h.1 (h0 h.2), by simp [h.2]⟩
  refine ⟨h1, h2, fun x hx => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ := hn x hx
  rw [gaugeTransform_apply_congr _ h5, ← gaugeTransform_mul_apply h3.isDiffAt
    (h2 x hx.2).1.isDiffAt (h0 h4), ← gaugeTransform_mul_apply (h1 x hx.1).1.isDiffAt
      (hm x hx).1.1.isDiffAt (h0 (h1 x hx.1).2)]
  refine gaugeTransform_congr ?_
  filter_upwards [(hK.isOpen_compl.inter hO).mem_nhds hx] with y hy
  refine (mul_inv_eq_iff_eq_mul₀ (h0 (hg' n hns y hy.2).2)).2 (Eq.symm ?_)
  exact (mul_assoc _ _ _).trans ((congrArg (_ * ·) (hgg n hns y hy).symm).trans
    (inv_mul_cancel_left₀ (h0 (hg n hns y hy.1).2) _))

end FurtherProofs.Orbifold
