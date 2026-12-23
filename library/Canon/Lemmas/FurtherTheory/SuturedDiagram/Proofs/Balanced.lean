/-
A sutured manifold has a balanced diagram exactly when it is balanced.
-/
import Canon.Bridge.Proofs.Sutured.AdmissibleDiagramExistence
import Canon.Lemmas.FurtherTheory.SuturedDiagram.Components

/-!
# Balanced diagrams and balanced sutured manifolds

A sutured manifold with a balanced diagram is balanced: the two sides have the same Euler
characteristic, since there are as many zeros of index one as of index two.  Conversely a balanced
sutured manifold has a balanced diagram.

## Main results

* `FurtherTheory.SuturedDiagram.isBalanced`
* `FurtherTheory.SuturedDiagram.isBalanced_iff`
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace FurtherTheory.SuturedDiagram

open Sutured

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The two sides of a manifold with a balanced diagram have the same Euler characteristic. -/
theorem eulerCharacteristic_eq (D : BalancedDiagram γ) :
    AlgebraicTopology.eulerCharacteristic γ.rPlus =
      AlgebraicTopology.eulerCharacteristic γ.rMinus := by
  classical
  obtain ⟨hw, hf, ⟨hia, hib, hab⟩, hzero, hlz, huz, ⟨hI, hm, hp, -⟩, hinc, hbv⟩ :=
    D.isGradientLike
  have hint : ∀ q ∈ (𝓡∂ 3).interior M, D.height q ∈ Ioo (-1 : ℝ) 1 := fun q hq => abs_lt.1
    (D.isGradientLike.abs_lt_one_of_interior
      (fun _ h0 => D.isGradientLike.abs_lt_one_of_zero h0) hq)
  have hfin : {q | D.field q = 0}.Finite :=
    ((finite_range D.lowerZero).union (finite_range D.upperZero)).subset fun q hq => (hzero q).1 hq
  obtain ⟨P, _, _, _, _, ι, hι⟩ := EndFlow.exists_interiorModel M
  obtain ⟨ρ, -, -, hρ, hρ1, hpair, hmiff, hpiff⟩ :=
    γ.exists_isEndPair_slowed D.tori_eq_empty hι hf hw hm hp hI hint hbv hfin (fun q hq => by
      rcases (hzero q).1 hq with ⟨i, rfl⟩ | ⟨j, rfl⟩
      exacts [⟨1, by norm_num, (hlz i).1⟩, ⟨2, by norm_num, (huz j).1⟩]) hinc
  set V : M → EuclideanSpace ℝ (Fin 3) := fun q =>
    ρ (D.height q) • (show EuclideanSpace ℝ (Fin 3) from D.field q)
  have hV : ∀ y, EndFlow.pullField ι V y = 0 ↔ ι y ∈ range D.lowerZero ∪ range D.upperZero :=
    fun y => by
      rw [hι.pullField_eq_zero_iff, ← hzero]
      exact smul_eq_zero_iff_right ((hρ _).2 (hpair.abs_lt y)).ne'
  have hVD : ∀ q, D.field q = 0 → ∀ᶠ r in 𝓝 q, V r = D.field r := fun q hq =>
    (hρ1 q hq).mono fun r hr => by simp only [V, hr]; exact one_smul ℝ _
  choose a ha using fun i => hι.range_eq.ge (hlz i).1.1
  choose b hb using fun j => hι.range_eq.ge (huz j).1.1
  let ind : P → ℕ := fun y => if ι y ∈ range D.lowerZero then 1 else 2
  have hχ := hpair.eulerCharacteristic_rPlus hmiff hpiff ind fun y hy => by
    have h0 := (hzero _).2 ((hV y).1 hy)
    by_cases hy1 : ι y ∈ range D.lowerZero
    · simp only [ind, hy1, if_true]
      obtain ⟨i, hi⟩ := hy1
      exact (hi ▸ (hlz i).1 : HasStandardZero D.field (ι y) 1).isLinearZero_pullField hι
        (by norm_num) (hVD _ h0)
    · simp only [ind, hy1, if_false]
      obtain ⟨j, hj⟩ := ((hV y).1 hy).resolve_left hy1
      exact (hj ▸ (huz j).1 : HasStandardZero D.field (ι y) 2).isLinearZero_pullField hι
        (by norm_num) (hVD _ h0)
  have hZ : hpair.finite_zero.toFinset = Finset.univ.image a ∪ Finset.univ.image b := by
    ext y
    simp only [Set.Finite.mem_toFinset, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
      true_and]
    refine (hV y).trans (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩)
    · exact fun ⟨i, hi⟩ => ⟨i, hι.isOpenEmbedding.injective ((ha i).trans hi)⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, (ha i).symm⟩
    · exact fun ⟨j, hj⟩ => ⟨j, hι.isOpenEmbedding.injective ((hb j).trans hj)⟩
    · rintro ⟨j, rfl⟩
      exact ⟨j, (hb j).symm⟩
  have hdisj : Disjoint (Finset.univ.image a) (Finset.univ.image b) := by
    refine Finset.disjoint_left.2 fun y hya hyb => ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hya
    obtain ⟨j, -, hj⟩ := Finset.mem_image.1 hyb
    exact disjoint_left.1 hab (mem_range_self i) ⟨j, by rw [← hb, hj, ha]⟩
  have hinda : ∀ i, ind (a i) = 1 := fun i => if_pos ⟨i, (ha i).symm⟩
  have hindb : ∀ j, ind (b j) = 2 := fun j =>
    if_neg fun hj => disjoint_left.1 hab hj ⟨j, (hb j).symm⟩
  rw [hZ, Finset.sum_union hdisj, Finset.sum_image fun i _ j _ he => hia (by rw [← ha, he, ha]),
    Finset.sum_image fun i _ j _ he => hib (by rw [← hb, he, hb])] at hχ
  simpa [hinda, hindb] using hχ

/-- **A sutured manifold with a balanced diagram is balanced.** -/
theorem isBalanced (D : BalancedDiagram γ) : γ.IsBalanced :=
  ⟨connectedComponent_inter_boundary_nonempty D, eulerCharacteristic_eq D,
    fun _ hx => connectedComponentIn_inter_annuli_nonempty D hx⟩

/-- **A sutured manifold is balanced exactly when it has a balanced diagram.** -/
theorem isBalanced_iff : γ.IsBalanced ↔ Nonempty (BalancedDiagram γ) :=
  ⟨fun h => ⟨h.exists_admissibleDiagram.choose⟩, fun ⟨D⟩ => isBalanced D⟩

end FurtherTheory.SuturedDiagram

end
