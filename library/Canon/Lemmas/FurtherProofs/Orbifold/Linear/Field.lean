/-
Sections over orbifolds with given values near regular points.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Field
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Push
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Space

/-!
# Sections with given values over orbifolds

Near a regular point every vector is, in a gauge, the value of a smooth section over the orbifold.
At the other points the values of smooth sections are fixed by the group of the point.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.exists_comp_proj_eventuallyEq`: near a regular point each
  smooth section over the manifold is one over the orbifold.
* `FurtherProofs.Orbifold.MetricBundle.exists_read_eventuallyEq`: sections with given values
  in a gauge.
* `FurtherProofs.Orbifold.MetricBundle.exists_isSmooth_ne_zero`: sections which do not vanish.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {X : Type*} [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] {n : ℕ} {T : MetricFrame I X n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **Near a regular point smooth sections over the manifold** are sections over the orbifold. -/
theorem exists_comp_proj_eventuallyEq {F : MetricBundle T V} {y : Cover I X} (hy : y ∈ regular)
    {v : Cover I X → V} (hv : F.cover.IsSmooth v) : ∃ u, F.IsSmooth u ∧ u ∘ proj =ᶠ[𝓝 y] v := by
  obtain ⟨W₁, hW₁, hy₁, -, hinj⟩ := exists_injOn_proj hy
  obtain ⟨W, a, hyW, hWW, hW⟩ := exists_isUniformized_subset (hW₁.mem_nhds hy₁)
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) y).mem_iff.1
    (hW.isOpen.mem_nhds hyW)
  obtain ⟨f, hf, -, hfW⟩ := F.exists_push hW (hv.smul χ.contMDiff) χ.hasCompactSupport.smul_right
    ((tsupport_smul_subset_left χ v).trans hχ)
  have ha : (a.card : ℝ) ≠ 0 := by
    obtain ⟨m, hm, -⟩ := hW.surjOn hyW ⟨hyW, rfl⟩
    exact Nat.cast_ne_zero.2 (Finset.card_ne_zero_of_mem hm)
  refine ⟨fun x => (a.card : ℝ)⁻¹ • f x, hf.const_smul _, ?_⟩
  filter_upwards [χ.eventuallyEq_one, hW.isOpen.mem_nhds hyW, isOpen_regular.mem_nhds hy]
    with z hzχ hzW hzr
  have h2 (m : Move I X) (hm : m ∈ a) : move m z = z :=
    hinj (hWW (hW.mapsTo hm hzW)) (hWW hzW) (proj_move m (hW.subset_source hm hzW))
  rw [Function.comp_apply, (hfW z hzW hzr).1, Finset.sum_congr rfl fun m hm => by rw [h2 m hm],
    Finset.sum_const, hzχ, Pi.one_apply, one_smul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ ha, one_smul]

/-- **Sections with a given value in a gauge** near a regular point. -/
theorem exists_read_eventuallyEq (F : MetricBundle T V) {y : Cover I X} (hy : y ∈ regular)
    {k : T.cover.Index} (hk : y ∈ T.cover.source k) (p : V) :
    ∃ u, F.IsSmooth u ∧ ∀ᶠ z in 𝓝 y, F.cover.read k (u ∘ proj) z = p := by
  obtain ⟨v, hv, h1⟩ := F.cover.exists_read_eventuallyEq hk p
  obtain ⟨u, hu, h2⟩ := exists_comp_proj_eventuallyEq hy hv
  exact ⟨u, hu, (h1.and h2).mono fun z hz => (congrArg (F.cover.turn k z) hz.2).trans hz.1⟩

/-- **There are smooth sections** which do not vanish. -/
theorem exists_isSmooth_ne_zero [Nonempty X] [Nontrivial V] (F : MetricBundle T V) :
    ∃ u, F.IsSmooth u ∧ ∃ x, u x ≠ 0 := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨y, hy⟩ := (dense_regular (I := I) (X := X)).nonempty_iff.2 ⟨lift x⟩
  obtain ⟨p, hp⟩ := exists_ne (0 : V)
  obtain ⟨u, hu, h⟩ := F.exists_read_eventuallyEq hy (T.cover.mem_source_index y) p
  refine ⟨u, hu, proj y, fun h0 => hp ?_⟩
  rw [← h.self_of_nhds, InstantonKnot.MetricBundle.read, Function.comp_apply, h0, map_zero]

end FurtherProofs.Orbifold.MetricBundle
