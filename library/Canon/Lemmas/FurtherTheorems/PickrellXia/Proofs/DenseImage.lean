/-
Almost every representation of a surface group in a compact connected Lie group has dense image
modulo the centre.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.DensePair
import Canon.Goldman.Ergodicity.Proofs.Compact.NullPullback
import Mathlib.Probability.Independence.Basic

/-!
# Representations with dense image modulo the centre

In a smooth family of representations of a surface group of genus at least two, the parameters at
which the velocities and the coboundaries span the cocycles, while the values of the
representation and the centre generate a subgroup that is not dense, form a null set: almost every
pair of elements of a compact connected Lie group is dense modulo the centre.

## Main results

* `FurtherTheorems.PickrellXia.measure_pi_setOf_not_dense_eq_zero`: two entries of a tuple.
* `FurtherTheorems.PickrellXia.measure_setOf_not_dense_eq_zero`: families of representations.
-/

open Set MeasureTheory Function LieGroup.ChartCalculus Goldman Goldman.CompactErgodicity
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheorems.PickrellXia

/-- In almost every tuple two given entries generate, together with the centre, a dense
subgroup. -/
theorem measure_pi_setOf_not_dense_eq_zero (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [CompactSpace G] [T2Space G] [PreconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] {ι : Type*} [Fintype ι] {i j : ι} (hij : i ≠ j) :
    Measure.pi (fun _ : ι => μ) {f | ∃ H : Subgroup G, IsClosed (H : Set G) ∧
      Subgroup.center G ≤ H ∧ f i ∈ H ∧ f j ∈ H ∧ H ≠ ⊤} = 0 := by
  have hmap : (Measure.pi fun _ : ι => μ).map (fun f => (f i, f j)) = μ.prod μ := by
    have hf : ProbabilityTheory.IndepFun (eval i) (eval j) (Measure.pi fun _ : ι => μ) :=
      (ProbabilityTheory.iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id).indepFun hij
    have h := (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
      (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable).1 hf
    rwa [(measurePreserving_eval (fun _ : ι => μ) i).map_eq,
      (measurePreserving_eval (fun _ : ι => μ) j).map_eq] at h
  have h := ae_iff.1 (ae_pair_dense_mod_center_lieGroup E μ)
  rw [← hmap] at h
  refine measure_mono_null (fun f hf => ?_)
    (nonpos_iff_eq_zero.1 ((Measure.le_map_apply (by fun_prop) _).trans h.le))
  obtain ⟨H, hH, hZ, hi, hj, hne⟩ := hf
  exact fun hd => hne (hd H hH hZ hi hj)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] {π : Type} [Group π] {g : ℕ}
  (e : π ≃* SurfaceGroup g) {B : E →L[ℝ] E →L[ℝ] ℝ}
  (hB : ∀ (k : G) (a b : E), B (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = B a b)
  (hsym : ∀ a b : E, B a b = B b a) (hpos : ∀ a : E, a ≠ 0 → 0 < B a a) (hg : 2 ≤ g)
  {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure] {V : Set X}
  (hV : IsOpen V) {τ : X → (π →* G)}
  (hτ : ∀ y ∈ V, ∀ γ, ContMDiffAt 𝓘(ℝ, X) 𝓘(ℝ, E) ∞ (fun w => τ w γ) y)

include e hB hsym hpos hg hV hτ in
/-- **Almost every representation has dense image modulo the centre**, in a smooth family, where
the velocities and the coboundaries span the cocycles. -/
theorem measure_setOf_not_dense_eq_zero :
    μ {y ∈ V | (∀ u : π → E, (∀ a b, u (a * b) = u a + chartAd 𝓘(ℝ, E) (τ y a) (u b)) →
        ∃ v z, ∀ γ, u γ = rightLogDeriv 𝓘(ℝ, E) (fun w => τ w γ) y v +
          (z - chartAd 𝓘(ℝ, E) (τ y γ) z)) ∧
      ∃ H : Subgroup G, IsClosed (H : Set G) ∧ Subgroup.center G ≤ H ∧ (∀ γ, τ y γ ∈ H) ∧
        H ≠ ⊤} = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  borelize G
  let μG : Measure G := Measure.haarMeasure ⊤
  have : IsProbabilityMeasure μG := ⟨Measure.haarMeasure_self⟩
  have : μG.IsMulRightInvariant := ContinuousMap.isMulRightInvariant_of_isHaarMeasure μG
  have : Nontrivial (Fin g) := Fin.nontrivial_iff_two_le.2 hg
  obtain ⟨j, hji⟩ := exists_ne (⟨0, by omega⟩ : Fin g)
  let pa : OffHandle j := ⟨.inl ⟨0, by omega⟩, hji.symm⟩
  let pb : OffHandle j := ⟨.inr ⟨0, by omega⟩, hji.symm⟩
  have h1 := measure_setOf_handle_fixed_eq_zero e hB hsym hpos hg μ hV hτ j
  have h2 := measure_setOf_genValues_mem_eq_zero e hB hsym hpos μG μ hτ j
    (measure_pi_setOf_not_dense_eq_zero E μG (i := pa) (j := pb)
      fun h => by cases congrArg Subtype.val h)
    fun k f ⟨H, hH, hZ, ha, hb, hne⟩ => by
      refine ⟨H.comap (MulAut.conj k⁻¹).toMonoidHom, ?_, fun z hz => ?_, ?_, ?_, fun h => hne ?_⟩
      · exact hH.preimage (by
          show Continuous fun x => k⁻¹ * x * k⁻¹⁻¹
          fun_prop)
      · exact hZ (Subgroup.Normal.conj_mem inferInstance _ hz _)
      · simpa [mul_assoc] using ha
      · simpa [mul_assoc] using hb
      · refine eq_top_iff.2 fun x _ => ?_
        have hx : k * x * k⁻¹ ∈ H.comap (MulAut.conj k⁻¹).toMonoidHom := h ▸ Subgroup.mem_top _
        simpa [mul_assoc] using hx
  refine measure_mono_null (fun y hy => ?_) (measure_union_null h1 h2)
  by_cases hfix : ∀ η, chartAd 𝓘(ℝ, E) (τ y (e.symm (surfaceA g j))) η = η →
      chartAd 𝓘(ℝ, E) (τ y (e.symm (surfaceB g j))) η = η → η ∈ centerSubmodule 𝓘(ℝ, E) G
  · obtain ⟨hyV, hys, H, hH, hZ, hτH, hne⟩ := hy
    exact Or.inr ⟨hyV, hys, hfix, H, hH, hZ, hτH _, hτH _, hne⟩
  · push Not at hfix
    obtain ⟨η, ha, hb, hη⟩ := hfix
    exact Or.inl ⟨hy.1, hy.2.1, η, hη, ha, hb⟩

end FurtherTheorems.PickrellXia
