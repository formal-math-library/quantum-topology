/-
Solutions near a solution at which the linearised problem is onto.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Count.Constant
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Convergence
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.Equivariance
import Canon.Lemmas.FurtherProofs.Orbifold.Invariance.FamilySlices
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.SurjectiveChange

/-!
# Solutions near a solution at which the linearised problem is onto

The linearised problem of a family of equations over a four-orbifold with cylindrical ends is onto
at all solutions which come close, after gauge transformations, to one at which it is onto.

## Main result

* `FurtherProofs.Orbifold.Family.eventually_surjective_linearization`
-/

open scoped Topology ENNReal
open Set Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*}
  [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  {P : Family F Λ} {x : ∀ k, (N k).CriticalClass}

/-- **Solutions near a solution at which the linearised problem is onto**: it is onto there, too. -/
theorem Family.eventually_surjective_linearization (W : F.Ends N ε)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hx : ∀ k B, (⟦B⟧ : (N k).CriticalClass) = x k → (N k).bundle.IsIrreducible B.1)
    {z' : Λ × (M → FormSpace)} (hz' : (P.problem fun _ _ => ()).IsSolution z')
    (hzx : z'.2 ∈ W.withLimits x) (h : Surjective ((P.problem fun _ _ => ()).linearization z'))
    {ι : Type*} {l : Filter ι} {z : ι → Λ × (M → FormSpace)}
    (hz : ∀ i, (P.problem fun _ _ => ()).IsSolution (z i))
    (hl : Tendsto (fun i => (z i).1) l (𝓝 z'.1))
    (hc : ∀ δ : ℝ≥0∞, 0 < δ → ∀ᶠ i in l, ∃ g ∈ F.gaugeGroup,
      T.IsClose ∅ (F.gaugeTransform g (z i).2) z'.2 δ) :
    ∀ᶠ i in l, Surjective ((P.problem fun _ _ => ()).linearization (z i)) := by
  have hC : F.theory.IsCondition fun (_ : Λ) (_ : M → FormSpace) => () :=
    F.theory.isCondition_of_subsingleton _
  have hP := P.isGaugeInvariant_problem hC
  set Q := P.problem fun _ _ => ()
  have : Q.IsInvariant univ := hP.isInvariant fun _ _ _ _ => trivial
  have : CompleteSpace Λ := FiniteDimensional.complete ℝ Λ
  obtain ⟨B, hB⟩ := W.isEndSystem.exists_isSobolevPiece_univ
  have hB' := F.imaginaryForms.isEmbedded hB
  -- being onto is gauge invariant
  have hg (y : Q.SolutionSpace univ) (g : F.boundedGaugeGroup)
      (hs : Surjective (Q.linearization (y.parameter, y.field))) :
      Surjective (Q.linearization ((g • y).parameter, (g • y).field)) := by
    have h1 := (isLinearization_linearization hC hB' y.isSolution).gaugeTransform hP
      y.isSolution.isField g
    rw [show Q.linearization ((g • y).parameter, (g • y).field) = _ from h1.linearization_eq]
    exact (Problem.conjugateValue Unit g.1).surjective.comp
      (hs.comp (Problem.conjugateVariation Λ g).symm.surjective)
  -- solutions near the given one in the space of solutions
  let z₀ : Q.SolutionSpace univ := ⟨z', hz', trivial⟩
  obtain ⟨C, hgap⟩ := W.exists_hasGap hM hx hz'.isField.1 hzx
  obtain ⟨Ψ, hΨ, hΨ'⟩ := P.exists_isSliceMap hC hz'.isField (by
    rw [hz'.equation_eq_zero]
    exact .zero) hB'
  obtain ⟨U, hU⟩ := exists_isSlice hC W z₀ hgap (.of_forall fun _ _ _ _ => trivial) hΨ'
    (hΨ.of_le one_le_two)
  have h1 : ∀ᶠ y in 𝓝 z₀, Surjective (Q.linearization (y.parameter, y.field)) := by
    filter_upwards [hU.eventually_exists _ (hU.eventually_linearization_mem _
      (ScaledHalfPlane.eventually_surjective h))] with y ⟨v, hv, h0, g, hvg⟩
    have h2 := hg (g • y) g⁻¹ (hv h0 _ hvg)
    rwa [inv_smul_smul] at h2
  -- gauge transforms which are close converge
  obtain ⟨δ, hδ, h2⟩ : ∃ δ > 0, ∀ y : Q.SolutionSpace univ, edist y.parameter z'.1 < δ →
      (∃ g ∈ F.gaugeGroup, T.IsClose ∅ (F.gaugeTransform g y.field) z'.2 δ) →
        Surjective (Q.linearization (y.parameter, y.field)) := by
    by_contra! h2
    choose y hy hyg hys using fun n : ℕ => h2 (n + 1 : ℝ≥0∞)⁻¹ (by simp)
    have h3 : Tendsto (fun n : ℕ => (n + 1 : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
      exact_mod_cast ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
    obtain ⟨g, hgy⟩ := Problem.SolutionSpace.exists_tendsto_smul (y := y) (z := z₀)
      (tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le
        tendsto_const_nhds h3 (fun n => zero_le) fun n => (hy n).le)) fun δ hδ => by
      filter_upwards [h3.eventually (gt_mem_nhds hδ)] with n hn
      obtain ⟨u, hu, hyu⟩ := hyg n
      exact ⟨u, hu, hyu.mono subset_rfl hn.le⟩
    obtain ⟨n, hn⟩ := (hgy.eventually h1).exists
    have h4 := hg (g n • y n) (g n)⁻¹ hn
    rw [inv_smul_smul] at h4
    exact hys n h4
  filter_upwards [EMetric.tendsto_nhds.1 hl δ hδ, hc δ hδ] with i h3 h4
  exact h2 ⟨z i, hz i, trivial⟩ h3 h4

end FurtherProofs.Orbifold
