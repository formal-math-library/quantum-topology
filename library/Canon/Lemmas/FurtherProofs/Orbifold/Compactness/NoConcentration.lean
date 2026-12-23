/-
Small energy of connections over an orbifold does not concentrate.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.NoConcentration
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.Energy
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Volume
import Canon.Lemmas.FurtherProofs.Orbifold.Order

/-!
# Small energy over orbifolds

The energy of a family of connections on a four-orbifold does not concentrate at a point near which
it is small, if the self-dual curvature is bounded there, up to a small multiple of the curvature:
this is so on the manifold over the orbifold.  The energy there is at most eight times the one on
the orbifold, since the local groups have order at most eight.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.exists_forall_energy_le`
-/

open scoped Manifold Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M]

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- Integrals over uniformised sets. -/
theorem MetricFrame.lintegral_comp_proj {n : ℕ} (T : MetricFrame I M n) {W : Set (Cover I M)}
    {s : Finset (Move I M)} (hW : IsUniformized W s) {f : M → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ y in W, f (proj y) ∂T.cover.volume = s.card * ∫⁻ x in proj '' W, f x ∂T.volume := by
  rw [← lintegral_map hf continuous_proj.measurable, T.map_restrict_of_isUniformized hW,
    lintegral_smul_measure, smul_eq_mul]

/-- **Small energy does not concentrate** where the self-dual curvature is bounded, up to a small
multiple of the curvature. -/
theorem QuaternionBundle.exists_forall_energy_le {T : MetricFrame I M 4} (F : QuaternionBundle T)
    {ν : ℕ} (hM : HasIndexStep ν I M) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {ι : Type*} {l : Filter ι} {A : ι → M → PropertyP.FormSpace} {x : M},
        (∀ n, F.IsConnection (A n)) →
        (∃ V ∈ 𝓝 x, ∀ᶠ n in l,
          ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε₀) →
        (∃ Λ : ℝ, ∃ V ∈ 𝓝 x, ∀ᶠ n in l, ∀ y ∈ V, ∀ i,
          ‖F.selfDualCurvature (A n) i y‖ ≤ Λ + ε₀ * √(F.energyDensity (A n) y)) →
        ∀ ε > 0, ∃ V ∈ 𝓝 x, ∀ᶠ n in l,
          ∫⁻ y in V, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume ≤ ENNReal.ofReal ε := by
  obtain ⟨ε₀, hε₀, h⟩ := InstantonKnot.QuaternionBundle.exists_forall_energy_le F.onCover
  refine ⟨ε₀ / 8, by positivity, fun {ι l A x} hA ⟨V₁, hV₁, hE⟩ ⟨Λ, V₂, hV₂, hΛ⟩ ε hε => ?_⟩
  have hy {V : Set M} (hV : V ∈ 𝓝 x) : proj ⁻¹' interior V ∈ 𝓝 (lift x : Cover I M) :=
    continuous_proj.continuousAt.preimage_mem_nhds (by
      rw [proj_lift]
      exact interior_mem_nhds.2 hV)
  have hm (n : ι) : Measurable fun y => ENNReal.ofReal (F.energyDensity (A n) y) :=
    (continuous_energyDensity (hA n)).measurable.ennreal_ofReal
  have hl (n : ι) {W : Set (Cover I M)} {s : Finset (Move I M)} (hW : IsUniformized W s) :
      ∫⁻ y in W, ENNReal.ofReal (F.onCover.energyDensity (A n ∘ proj) y) ∂T.cover.volume =
        s.card * ∫⁻ y in proj '' W, ENNReal.ofReal (F.energyDensity (A n) y) ∂T.volume := by
    rw [← T.lintegral_comp_proj hW (hm n)]
    exact lintegral_congr fun y => by rw [energyDensity_proj ((hA n).1.isDiffAt _)]
  obtain ⟨W, s, hxW, hWV, hW, hs⟩ := hM.exists_isUniformized (hy hV₁)
  have h1 : ∀ᶠ n in l, ∫⁻ y in W, ENNReal.ofReal (F.onCover.energyDensity (A n ∘ proj) y)
      ∂T.cover.volume ≤ ENNReal.ofReal ε₀ := hE.mono fun n hn => by
    rw [hl n hW]
    have h3 : proj '' W ⊆ V₁ := (image_subset_iff.2 hWV).trans interior_subset
    calc _ ≤ 8 * ENNReal.ofReal (ε₀ / 8) :=
          mul_le_mul' (by exact_mod_cast Nat.le_of_dvd (by norm_num) (dvd_of_mul_left_dvd hs))
            ((lintegral_mono_set h3).trans hn)
      _ = ENNReal.ofReal ε₀ := by
        rw [← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  have h2 : ∀ᶠ n in l, ∀ y ∈ (proj ⁻¹' interior V₂ : Set (Cover I M)), ∀ i,
      ‖F.onCover.selfDualCurvature (A n ∘ proj) i y‖ ≤
        Λ + ε₀ * √(F.onCover.energyDensity (A n ∘ proj) y) := hΛ.mono fun n hn y hy i => by
    rw [selfDualCurvature_proj ((hA n).1.isDiffAt _), energyDensity_proj ((hA n).1.isDiffAt _)]
    refine (hn _ (interior_subset hy) i).trans ?_
    gcongr
    exact div_le_self hε₀.le (by norm_num)
  obtain ⟨V, hV, hVn⟩ := h (fun n => isConnection_comp_proj_iff.2 (hA n))
    ⟨W, hW.isOpen.mem_nhds hxW, h1⟩ ⟨Λ, _, hy hV₂, h2⟩ ε hε
  obtain ⟨W', s', hxW', hWV', hW', hs'⟩ := hM.exists_isUniformized hV
  refine ⟨proj '' W', (isOpenMap_proj W' hW'.isOpen).mem_nhds ⟨_, hxW', proj_lift x⟩,
    hVn.mono fun n hn => (le_mul_of_one_le_left zero_le ?_).trans
      ((hl n hW').symm.trans_le ((lintegral_mono_set hWV').trans hn))⟩
  exact_mod_cast Nat.pos_of_dvd_of_pos (dvd_of_mul_left_dvd hs') (by norm_num)

end FurtherProofs.Orbifold
