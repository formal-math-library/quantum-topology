/-
The singular points of a bifold.
-/
import Mathlib.Geometry.Manifold.Instances.Real
import Canon.Lemmas.GaugeAnalysis.WebAtlas.Signs
import Canon.Lemmas.FurtherProofs.Orbifold.Official.Moves
import Canon.Lemmas.FurtherProofs.Orbifold.Slight.Basic

/-!
# The singular points of a bifold

In a chart of a bifold two coordinates vanish at each singular point.

## Main results

* `FurtherProofs.Orbifold.Official.dimH_setOf_not_isFree_add_two_le`: such points of Euclidean
  space have codimension two.
* `FurtherProofs.Orbifold.Official.isSlight_compl_regular`: singular points have codimension two.
-/

open Set InstantonWeb Module
open scoped Manifold

namespace FurtherProofs.Orbifold.Official

open OrbifoldSpace

variable {n : ℕ}

/-- The points which even sign changes fix have codimension two. -/
theorem dimH_setOf_not_isFree_add_two_le (hn : 2 ≤ n) :
    dimH {x : Coord n | ∃ T, ¬IsFree T x} + 2 ≤ n := by
  have h1 {i j : Fin n} (hij : i ≠ j) : dimH {x : Coord n | x i = 0 ∧ x j = 0} ≤ (n - 2 : ℕ) := by
    let f : Coord n →ₗ[ℝ] ℝ × ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).toLinearMap.prod (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap
    have hf : Function.Surjective f := fun p =>
      ⟨EuclideanSpace.single i p.1 + EuclideanSpace.single j p.2, by simp [f, hij, hij.symm]⟩
    have h2 := f.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hf, finrank_top, finrank_prod, finrank_self,
      finrank_euclideanSpace_fin] at h2
    have h3 := (f.ker.subtypeL.contDiff (n := 1)).dimH_range_le
    rw [show finrank ℝ f.ker = n - 2 by omega] at h3
    exact (dimH_mono fun x hx => mem_range.2 ⟨⟨x, Prod.ext hx.1 hx.2⟩, rfl⟩).trans h3
  have h2 : {x : Coord n | ∃ T, ¬IsFree T x} ⊆
      ⋃ p : {p : Fin n × Fin n // p.1 ≠ p.2}, {x | x p.1.1 = 0 ∧ x p.1.2 = 0} := by
    rintro x ⟨T, h⟩
    simp only [GaugeAnalysis.WebAtlas.isFree_iff, not_forall] at h
    obtain ⟨i, -, j, -, hi, hj, hij⟩ := h
    exact mem_iUnion.2 ⟨⟨(i, j), hij⟩, hi, hj⟩
  refine (add_le_add_left ((dimH_mono h2).trans ((dimH_iUnion _).trans_le
    (iSup_le fun p => h1 p.2))) 2).trans ?_
  norm_cast
  omega

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {S : Set M}
  [LindelofSpace M] [T2Space M]

/-- **The singular points** of a bifold have codimension two. -/
theorem isSlight_compl_regular (A : BifoldAtlas n I M S) (hn : 2 ≤ n := by norm_num) :
    IsSlight (𝓡 n) (regular : Set (Over A))ᶜ := by
  refine ⟨isOpen_regular.isClosed_compl, fun y => ?_⟩
  let s (i : charts A) : Set (Coord n) :=
    {x | x ∈ A.domain i ∧ Over.mk i x ∈ (extChartAt (𝓡 n) y).source ∧ ¬IsFree (A.axes i) x}
  have h1 : extChartAt (𝓡 n) y '' ((extChartAt (𝓡 n) y).source ∩ regularᶜ) ⊆
      ⋃ i, (extChartAt (𝓡 n) y ∘ Over.mk i) '' s i := by
    rintro _ ⟨(z : Over A), ⟨hz, hzr⟩, rfl⟩
    refine mem_iUnion.2 ⟨z.index, z.coord, ⟨z.coord_mem, ?_, fun h => hzr ?_⟩, ?_⟩
    · rwa [Over.mk_coord]
    · exact mem_regular_iff.2 h
    · rw [Function.comp_apply, Over.mk_coord]
  have h2 (i : charts A) : dimH ((extChartAt (𝓡 n) y ∘ Over.mk i) '' s i) ≤
      dimH {x : Coord n | ∃ T, ¬IsFree T x} := by
    refine (dimH_image_le_of_locally_lipschitzOn fun x hx => ?_).trans
      (dimH_mono fun x hx => ⟨_, hx.2.2⟩)
    have h3 : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) 1 (extChartAt (𝓡 n) y ∘ Over.mk i) x := by
      refine ContMDiffAt.comp x (I' := 𝓘(ℝ, Coord n)) ?_
        (((Over.contMDiffOn_mk i).contMDiffAt ((A.isOpen_domain i).mem_nhds hx.1)).of_le (by simp))
      exact contMDiffAt_extChartAt' (by simpa using hx.2.1)
    obtain ⟨K, t, ht, hK⟩ := h3.contDiffAt.exists_lipschitzOnWith
    exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩
  refine (add_le_add_left ((dimH_mono h1).trans ((dimH_iUnion _).trans_le (iSup_le h2))) 2).trans ?_
  rw [finrank_euclideanSpace_fin]
  exact dimH_setOf_not_isFree_add_two_le hn

end FurtherProofs.Orbifold.Official
