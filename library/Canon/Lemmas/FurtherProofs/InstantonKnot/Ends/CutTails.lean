/-
Families which are cut at quiet times lose nothing on the ends.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.QuietTails
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.RegularEnds

/-!
# The tails of families which are cut

The members of a family of connections on a four-manifold with ends are solutions from some time on,
with little energy, and they are replaced by constant connections at later times.  Then the new
family loses nothing on the ends.

## Main results

* `FurtherProofs.InstantonKnot.IsQuietCut.hasQuietTails`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {τ : M → ℝ}
  {Φ : κ → F.End J} {ι : Type*} {l : Filter ι} {A A' : ι → M → FormSpace} {t : ι → ℝ} {R : ℝ}

/-- **Families which are cut at quiet times lose nothing on the ends**, if before they are solutions
with little energy from some time on. -/
theorem IsQuietCut.hasQuietTails {P : Perturbation F} {u : ∀ k, (Φ k).term.CriticalClass}
    {𝓑 : Set (M → FormSpace)} (hP : ∀ k, (Φ k).IsSliceTermAfter P.toFun R)
    (h𝓑 : HasEndModels Φ 𝓑) (h : IsQuietCut Φ τ P.toFun l A t u A')
    (hΦ : IsEndSystem τ fun k => (Φ k).toEnd) (hA : ∀ n, F.IsConnection (A n))
    (ht : Tendsto t l atTop) (h0 : ∀ r, ∀ᶠ n in l, ∀ x, R < τ x → τ x < t n + r →
      selfDualForm (F.selfDualCurvature (A n)) x + P.toFun (A n) x = 0)
    (hE : ∀ δ : ℝ≥0, 0 < δ → ∃ R, ∀ r, ∀ᶠ n in l,
      ∫⁻ x in {x | R < τ x ∧ τ x < t n + r}, F.endDensity τ (A n) x ∂T.volume ≤ δ) :
    P.HasQuietTails τ 𝓑 l A' := by
  have hτ := hΦ.contMDiff.continuous
  refine ⟨fun δ hδ => ?_, ?_, ?_⟩
  · obtain ⟨ε, hε, hq⟩ := h.exists_isQuiet
    obtain ⟨r, hr⟩ := hq δ hδ
    obtain ⟨S, hS⟩ := hE ε hε
    obtain ⟨B, hB𝓑, hB⟩ := h𝓑.exists_mem u
    set a := max r (max R S)
    have haR : R ≤ a := (le_max_left R S).trans (le_max_right _ _)
    have haS : S ≤ a := (le_max_right R S).trans (le_max_right _ _)
    refine ⟨a + r, ?_⟩
    filter_upwards [hr, h0 1, hS 1] with n hn hn0 hnE
    obtain ⟨_, rfl, h1⟩ := hn a B (le_max_left _ _)
      (fun x hx hx' => hn0 x (haR.trans_lt hx) (by linarith)) (by
        refine (lintegral_mono_set fun x hx => ?_).trans hnE
        exact ⟨haS.trans_lt hx.1, by linarith [hx.2]⟩) hB
    exact ⟨_, hB𝓑, h1⟩
  · exact (h.equation_eq_zero hΦ hP ht).mono fun n hn => ⟨t n + 1, hn⟩
  · obtain ⟨S, hS⟩ := P.exists_toFun_eq_of_le hΦ hP
    refine ⟨R, fun p _ => tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (h.tendsto_eLpNorm hΦ hP ht p) (.of_forall fun _ => zero_le) ?_⟩
    filter_upwards [h0 1, ht.eventually_ge_atTop S] with n hn hnS
    have h1 (x : M) (hx : R < τ x) (hxt : τ x < t n) : P.equation (A' n) x = 0 := by
      have h2 : A' n =ᶠ[𝓝 x] A n := by
        filter_upwards [(isOpen_lt hτ continuous_const).mem_nhds hxt] with y hy
        exact h.apply_eq (le_of_lt hy)
      refine Eq.trans (congrArg₂ (· + ·) ?_ (hS (A n) (A' n) (t n) (hA n) (h.isConnection n) hnS
        (fun y hy => h.apply_eq hy.le) x hxt)) (hn x hx (by linarith))
      simp only [selfDualForm, selfDualCurvature, curvature_congr h2]
    have hO : MeasurableSet {x | R < τ x} := (isOpen_lt continuous_const hτ).measurableSet
    refine (eLpNorm_congr_ae (g := {x | t n ≤ τ x}.indicator (P.equation (A' n)))
      ((ae_restrict_mem hO).mono fun x hx => ?_)).trans_le ((eLpNorm_mono_measure _
        Measure.restrict_le_self).trans_eq (eLpNorm_indicator_eq_eLpNorm_restrict (isClosed_le
          continuous_const hτ).measurableSet))
    rcases lt_or_ge (τ x) (t n) with hxt | hxt
    · rw [h1 x hx hxt, indicator_of_notMem (show x ∉ {x | t n ≤ τ x} from not_le.2 hxt)]
    · exact (indicator_of_mem (s := {x | t n ≤ τ x}) hxt _).symm

end FurtherProofs.InstantonKnot
