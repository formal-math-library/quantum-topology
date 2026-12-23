/-
Sections on the manifold over an orbifold which are constant on the fibres over a dense set.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SmoothAt

/-!
# Sections which are constant on the fibres over a dense set

A smooth section on the manifold over an orbifold which takes equal values at all points over each
point of a dense set is a section over the orbifold.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsSmooth.eq_of_dense`: smooth sections which agree on
  a dense set are equal.
* `FurtherProofs.Orbifold.MetricBundle.exists_isSmooth_of_dense`: sections over the orbifold.
* `FurtherProofs.Orbifold.MetricBundle.exists_isSmoothAt_of_dense`: sections which extend to the
  manifold near each point.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs

/-- Smooth sections which agree on a dense set are equal. -/
theorem InstantonKnot.MetricBundle.IsSmooth.eq_of_dense {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    {T : InstantonKnot.MetricFrame I M n} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {F : InstantonKnot.MetricBundle T V} {s t : M → V} (hs : F.IsSmooth s) (ht : F.IsSmooth t)
    {D : Set M} (hD : Dense D) (h : EqOn s t D) : s = t := funext fun y => by
  have h1 : EqOn (F.read (T.index y) s) (F.read (T.index y) t) (T.source (T.index y)) :=
    EqOn.of_subset_closure (fun z hz => congrArg (F.turn (T.index y) z) (h hz.2))
      (hs _).continuousOn (ht _).continuousOn inter_subset_left
      (hD.open_subset_closure_inter (T.isOpen_source _))
  exact (F.turn (T.index y) y).injective (h1 (T.mem_source_index y))

open Orbifold Orbifold.OrbifoldSpace

/-- **Sections which are constant on the fibres over a dense set** are sections over the
orbifold. -/
theorem Orbifold.MetricBundle.exists_isSmooth_of_dense {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] {F : MetricBundle T W} {D : Set (Cover I X)} (hD : Dense D)
    {s : Cover I X → W} (hs : F.cover.IsSmooth s)
    (h : ∀ w ∈ D, ∀ z, proj w = proj z → s w = s z) : ∃ f, F.IsSmooth f ∧ f ∘ proj = s := by
  have h1 (m : Move I X) {y : Cover I X} (hy : IsMatched m y) : s (move m y) = s y := by
    set k := T.cover.index y
    have hU := (move m).open_source.inter (T.cover.isOpen_source k)
    have h2 : EqOn (F.cover.read (T.carry m k) s ∘ move m) (F.cover.read k s)
        ((move m).source ∩ T.cover.source k) := by
      refine EqOn.of_subset_closure (s := (move m).source ∩ T.cover.source k ∩ (D ∩ regular))
        (fun z hz => ?_) ?_ ((hs k).continuousOn.mono inter_subset_right) inter_subset_left
        ((hD.inter_of_isOpen_right dense_regular isOpen_regular).open_subset_closure_inter hU)
      · rw [Function.comp_apply, InstantonKnot.MetricBundle.read, InstantonKnot.MetricBundle.read,
          F.turn_carry ⟨hz.1.1, .inl hz.2.2⟩ hz.1.2, h z hz.2.1 _ (proj_move m hz.1.1).symm]
      · exact (hs (T.carry m k)).continuousOn.comp ((move m).continuousOn.mono inter_subset_left)
          fun z hz => T.mem_source_carry hz.1 hz.2
    have hk := T.cover.mem_source_index y
    refine (F.cover.turn k y).injective ?_
    rw [← F.turn_carry hy hk]
    refine (h2 ⟨hy.1, hk⟩).trans ?_
    rw [F.turn_carry hy hk]
    rfl
  have h2 : s ∘ lift ∘ proj = s := funext fun y => by
    have h3 := h1 _ (isMatched_base y)
    rw [move_base] at h3
    exact h3.symm
  exact ⟨s ∘ lift, (congrArg F.cover.IsSmooth h2).mpr hs, h2⟩

/-- **Sections which extend to the manifold** near each point of an open set, from a dense set, are
given there by a section over the orbifold. -/
theorem Orbifold.MetricBundle.exists_isSmoothAt_of_dense {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T W} {D A : Set X}
    (hD : Dense (proj ⁻¹' D : Set (Cover I X))) (hA : IsOpen A) {s : X → W}
    (h : ∀ x ∈ A, ∃ σ : Cover I X → W, F.cover.IsSmoothAt σ (lift x) ∧
      ∀ᶠ u in 𝓝 (lift x), proj u ∈ D → σ u = s (proj u)) :
    ∃ f : X → W, ∀ x ∈ A, F.IsSmoothAt f x ∧ (x ∈ D → f x = s x) := by
  choose! σ hσ hσs using h
  refine ⟨fun x => σ x (lift x), fun x hx => ⟨
    InstantonKnot.MetricBundle.IsSmoothAt.congr_of_eventuallyEq (hσ x hx) ?_, fun hxD =>
      ((hσs x hx).self_of_nhds (by rwa [proj_lift])).trans (congrArg s (proj_lift x))⟩⟩
  set l := T.cover.index (lift x)
  have hc : ∀ᶠ z in 𝓝 (lift x), ContinuousAt (F.cover.read l (σ x)) z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 0) (by simp)).1
      (ContMDiffAt.of_le (hσ x hx) zero_le)).mono fun _ h => h.continuousAt
  filter_upwards [hc, (T.cover.isOpen_source l).mem_nhds (T.cover.mem_source_index _),
    (hσs x hx).eventually_nhds, continuous_proj.continuousAt.eventually
      (hA.mem_nhds (by rwa [proj_lift]))] with z hz hzl hzs hzA
  -- the chosen point over the image of `z`, and the move from there to `z`
  set y := lift (I := I) (proj z)
  set m := base z
  set k := T.cover.index y
  have hk : y ∈ T.cover.source k := T.cover.mem_source_index _
  have hm : y ∈ (move m).source := lift_mem_source z
  have hmy : move m y = z := move_base z
  have h1 : Tendsto (move m) (𝓝 y) (𝓝 z) := by
    simpa only [hmy] using ((move m).continuousAt hm).tendsto
  have h2 : ContinuousAt (F.cover.read (T.carry m k) (σ x)) z := by
    simpa only [InstantonKnot.MetricBundle.change_read] using (F.cover.contMDiffAt_change
      (hmy ▸ T.mem_source_carry hm hk) hzl).continuousAt.clm_apply hz
  have h3 := tendsto_nhds_unique_of_frequently_eq (h2.tendsto.comp h1)
    (ContMDiffAt.continuousAt (hσ (proj z) hzA)).tendsto (by
      refine (mem_closure_iff_frequently.1 ((hD.inter_of_isOpen_right dense_regular
        isOpen_regular) y)).mp ?_
      filter_upwards [h1.eventually hzs, hσs _ hzA, (move m).open_source.mem_nhds hm,
        (T.cover.isOpen_source k).mem_nhds hk] with u h3 h4 h5 h6 ⟨huD, hur⟩
      show F.cover.turn (T.carry m k) (move m u) (σ x (move m u)) =
        F.cover.turn k u (σ (proj z) u)
      rw [F.turn_carry ⟨h5, .inl hur⟩ h6, h4 huD, h3 (by rwa [proj_move m h5]), proj_move m h5])
  have h4 := F.turn_carry (isMatched_base z) hk
  rw [move_base] at h4
  exact (F.cover.turn k y).injective
    (h3.symm.trans (congrArg (fun e : W ≃ₗᵢ[ℝ] W => e (σ x z)) h4))

end FurtherProofs
