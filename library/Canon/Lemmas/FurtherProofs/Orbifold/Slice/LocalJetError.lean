/-
Smooth sections near a section of local class `L²_1`.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.LocalJet

/-!
# Smooth sections near a section of local class `L²_1`

## Main result

* `FurtherProofs.Orbifold.MetricBundle.IsLocalJet.exists_error`: the distances.
-/

open scoped Topology
open Filter MeasureTheory FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

/-- **The distances** of a section of local class `L²_1` from smooth ones, together with those of
the covariant derivatives, tend to zero on compact sets. -/
theorem IsLocalJet.exists_error {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] [T2Space X] [MeasurableSpace X] [BorelSpace X] {n : ℕ}
    {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : MetricBundle T V} {f : X → V} {g : X → PiLp 2 fun _ : Fin n => V}
    (h : F.IsLocalJet f g) : ∃ (w : ℕ → X → V) (e : ℕ → X → ℝ), (∀ k, F.IsSmooth (w k)) ∧
      ConvergesLocally 2 T.volume w f ∧ (∀ k, AEStronglyMeasurable (e k) T.volume) ∧
        (∀ K, IsCompact K → Tendsto (fun k => eLpNorm (e k) 2 (T.volume.restrict K)) atTop (𝓝 0)) ∧
          ∀ k x, ‖w k x - f x‖ + ∑ j, ‖F.deriv j (w k) x - g x j‖ = e k x := by
  have : SigmaCompactSpace X := sigmaCompactSpace_quotient I X
  obtain ⟨w, hw, h0, h1⟩ := h
  have he1 {K : Set X} (hK : IsCompact K) (k : ℕ) := (((h0 K hK).1 k).1.sub (h0 K hK).2.1.1).norm
  have he2 {K : Set X} (hK : IsCompact K) (k : ℕ) (j : Fin n) :=
    (((h1 j K hK).1 k).1.sub (h1 j K hK).2.1.1).norm
  refine ⟨w, fun k x => ‖w k x - f x‖ + ∑ j, ‖F.deriv j (w k) x - g x j‖, hw, h0, fun k =>
    aestronglyMeasurable_of_restrict fun K hK => (he1 hK k).add
      (Finset.aestronglyMeasurable_fun_sum _ fun j _ => he2 hK k j), fun K hK => ?_,
        fun _ _ => rfl⟩
  have h2 := (h0 K hK).2.2.add (tendsto_finsetSum Finset.univ fun j _ => (h1 j K hK).2.2)
  rw [Finset.sum_const_zero, add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ => zero_le)
    fun k => ?_
  refine (eLpNorm_add_le (he1 hK k) (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
    he2 hK k j) one_le_two).trans (add_le_add (eLpNorm_norm _).le ?_)
  have h3 := eLpNorm_sum_le (s := Finset.univ) (fun j _ => he2 hK k j) one_le_two
  rw [Finset.sum_fn] at h3
  exact h3.trans (Finset.sum_le_sum fun j _ => (eLpNorm_norm _).le)

end FurtherProofs.Orbifold.MetricBundle
