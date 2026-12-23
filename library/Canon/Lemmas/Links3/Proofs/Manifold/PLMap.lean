import Canon.Bridge.Proofs.PL.Basic

/-!
# Piecewise-linear maps into a piecewise-linear manifold

`Canon.IsPLMapOn` speaks of a map `f : V → M` and a subset `P` of the normed space `V`, reads `f`
near each point in the preferred chart at its image, and selects among continuous affine maps;
`PL.IsPLMap` speaks of a map on `P`, reads it in every chart of the maximal atlas, and selects
among affine maps.  For the polyhedra of the sources, which lie in a space of finite dimension,
the two notions agree; in every space of infinite dimension they differ.

## Main results

* `isPLMapOn_iff_isPLMap`: the two notions agree in finite dimension.
* `exists_isPLMap_not_isPLMapOn`: they differ in infinite dimension.
-/

open Set Filter Topology
open scoped Manifold

namespace Published3.Links.PLMap

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A map of a subset `P` of a finite-dimensional space into a piecewise-linear manifold is
piecewise linear on `P` in the sense of `Canon.IsPLMapOn` exactly when its restriction to `P` is
piecewise linear in the sense of `PL.IsPLMap`. -/
theorem isPLMapOn_iff_isPLMap [FiniteDimensional ℝ V] [HasGroupoid M (PL.plGroupoid I)]
    {f : V → M} {P : Set V} : Canon.IsPLMapOn I f P ↔ PL.IsPLMap I (P.domRestrict f) := by
  refine ⟨PL.isPLMap_domRestrict, fun h => ?_⟩
  have hc : ContinuousOn f P := continuousOn_iff_continuous_domRestrict.2 h.1
  refine ⟨hc, fun x hx => ⟨?_, fun y hy => ?_⟩⟩
  · exact (continuousOn_extChartAt (I := I) (f x)).comp (hc.mono inter_subset_left)
      fun z hz => by rw [extChartAt_source]; exact hz.2
  · obtain ⟨U, hU, A, hA, hUA⟩ := (PL.isAffineSelectionAt_val_iff
      (fun v => extChartAt I (f x) (f v)) (⟨y, hy.1⟩ : P)).1
        (h.2 _ (StructureGroupoid.chart_mem_maximalAtlas _ (f x)) ⟨y, hy.1⟩ hy.2)
    exact ⟨U, nhdsWithin_mono _ inter_subset_left hU, A, hA, hUA⟩

/-- A linear functional which is continuous on a subset `P` of a normed space is a piecewise-linear
map of `P` into the line in the sense of `PL.IsPLMap`, whether it is continuous or not. -/
theorem isPLMap_domRestrict_linearMap (φ : V →ₗ[ℝ] ℝ) {P : Set V} (h : ContinuousOn φ P) :
    PL.IsPLMap 𝓘(ℝ, ℝ) (P.domRestrict φ) := by
  have hc : Continuous (P.domRestrict φ) := continuousOn_iff_continuous_domRestrict.1 h
  refine ⟨hc, fun e he p hp => ?_⟩
  have hmem : (chartAt ℝ (φ p)).symm ≫ₕ e ∈ PL.plGroupoid 𝓘(ℝ, ℝ) :=
    StructureGroupoid.compatible_of_mem_maximalAtlas
      (StructureGroupoid.chart_mem_maximalAtlas _ (φ p)) he
  exact (hmem.1 (φ p) ⟨mem_univ _, hp⟩).comp (f' := P.domRestrict φ)
    (PL.isAffineSelectionAt_of_eventually_eq_affine φ.toAffineMap
      (Eventually.of_forall fun _ => rfl)) hc.continuousAt

/-- In a normed space of infinite dimension the two notions differ: some map of a subset into the
line is piecewise linear in the sense of `PL.IsPLMap` but not in that of `Canon.IsPLMapOn`. -/
theorem exists_isPLMap_not_isPLMapOn (hV : ¬ FiniteDimensional ℝ V) :
    ∃ (f : V → ℝ) (P : Set V), PL.IsPLMap 𝓘(ℝ, ℝ) (P.domRestrict f) ∧
      ¬ Canon.IsPLMapOn 𝓘(ℝ, ℝ) f P := by
  classical
  let b := Module.Basis.ofVectorSpace ℝ V
  have : Infinite (Module.Basis.ofVectorSpaceIndex ℝ V) := by
    by_contra hfin
    have : Finite (Module.Basis.ofVectorSpaceIndex ℝ V) := not_infinite_iff_finite.1 hfin
    exact hV (Module.Finite.of_basis b)
  let ι : ℕ ↪ Module.Basis.ofVectorSpaceIndex ℝ V := Infinite.natEmbedding _
  let φ : V →ₗ[ℝ] ℝ := b.constr ℝ (Function.extend ι (fun n => (n + 1) * ‖b (ι n)‖) 0)
  have hb : ∀ n, ‖b (ι n)‖ ≠ 0 := fun n => norm_ne_zero_iff.2 (b.ne_zero _)
  let x : ℕ → V := fun n => (((n : ℝ) + 1) ^ 2 * ‖b (ι n)‖)⁻¹ • b (ι n)
  have hn : ∀ n : ℕ, (n : ℝ) + 1 ≠ 0 := fun n => by positivity
  have hx : ∀ n, ‖x n‖ = (((n : ℝ) + 1) ^ 2)⁻¹ := fun n => by
    rw [norm_smul, norm_inv, norm_mul, norm_norm, norm_pow, Real.norm_of_nonneg (by positivity)]
    field_simp [hb n]
  have hφ : ∀ n, φ (x n) = ((n : ℝ) + 1)⁻¹ := fun n => by
    rw [map_smul, Module.Basis.constr_basis, ι.injective.extend_apply, smul_eq_mul]
    field_simp [hb n]
  have hφ' : EqOn φ (fun v => √‖v‖) (insert 0 (range x)) := by
    rintro v (rfl | ⟨n, rfl⟩)
    · simp
    · simp only [hφ, hx, Real.sqrt_inv]
      rw [Real.sqrt_sq (by positivity)]
  refine ⟨φ, insert 0 (range x), isPLMap_domRestrict_linearMap φ
    ((Real.continuous_sqrt.comp continuous_norm).continuousOn.congr hφ'), fun h => ?_⟩
  obtain ⟨U, hU, A, hA, hUA⟩ := (h.2 0 (mem_insert _ _)).2 0 ⟨mem_insert _ _, mem_univ _⟩
  have hx0 : Tendsto x atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hx]
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    simpa using this
  have hev : ∀ᶠ n in atTop, ∃ a ∈ A, φ (x n) = a (x n) := by
    have hP : Tendsto x atTop (𝓝[insert 0 (range x) ∩ φ ⁻¹' (chartAt ℝ (φ 0)).source] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨hx0, Eventually.of_forall fun n =>
        ⟨mem_insert_of_mem _ (mem_range_self n), mem_univ _⟩⟩
    filter_upwards [hP hU] with n hn
    exact hUA _ hn
  obtain ⟨a, -, ha⟩ : ∃ a ∈ A, ∃ᶠ n in atTop, φ (x n) = a (x n) := by
    by_contra hcon
    simp only [not_exists, not_and, not_frequently] at hcon
    obtain ⟨n, ⟨a, haA, hn⟩, hn'⟩ := (hev.and (hA.eventually_all.2 hcon)).exists
    exact hn' a haA hn
  have hφ0 : Tendsto (fun n => φ (x n)) atTop (𝓝 0) := by
    simpa [hφ] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have ha0 : (0 : ℝ) = a 0 :=
    tendsto_nhds_unique_of_frequently_eq hφ0 ((a.continuous.tendsto 0).comp hx0) ha
  have hL : ∀ n, a (x n) = a.contLinear (x n) := fun n => by
    have := congrFun a.decomp (x n)
    rw [Pi.add_apply, ← ha0] at this
    simpa using this
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * φ (x n)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr fun n => ?_
    rw [hφ, mul_inv_cancel₀ (hn n)]
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * a (x n)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n : ℕ => ‖a.contLinear‖ * (1 / ((n : ℝ) + 1))) (fun n => ?_)
      (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ‖a.contLinear‖)
    rw [hL, norm_mul, Real.norm_of_nonneg (by positivity)]
    calc ((n : ℝ) + 1) * ‖a.contLinear (x n)‖
        ≤ ((n : ℝ) + 1) * (‖a.contLinear‖ * ‖x n‖) := by
          gcongr; exact a.contLinear.le_opNorm _
      _ = ‖a.contLinear‖ * (1 / ((n : ℝ) + 1)) := by
          rw [hx]; field_simp
  exact one_ne_zero (tendsto_nhds_unique_of_frequently_eq h1 h2 (ha.mono fun n hn => by rw [hn]))

end

end Published3.Links.PLMap
