/-
Uniqueness of parallel local sections.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Calculus.SectionChange
import Canon.Lemmas.Gauge.PrincipalDivision

/-!
# Two parallel sections differ by a constant

Two parallel local sections of a bundle with a flat connection differ near every common point by
one element of the group, and on a preconnected set of common points by one element.

## Main results

* `Gauge.AxelrodSinger.exists_eventually_smul_eq`: the local statement.
* `Gauge.AxelrodSinger.exists_forall_smul_eq`: the statement on a preconnected set.
-/

open MulOpposite Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.AxelrodSinger

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {U U' : Set M} {s s' : M → P.E}

/-- **Parallel sections differ locally by a constant.** -/
theorem exists_eventually_smul_eq (hs : IsParallelSection Θ U s)
    (hs' : IsParallelSection Θ U' s') {x : M} (hx : x ∈ U) (hx' : x ∈ U') :
    ∃ g : G, ∀ᶠ y in 𝓝 x, s' y = op g • s y :=
  let ⟨g, hg⟩ := hs.eventually_eq_smul hs' hx hx'
  ⟨g, hg.mono fun _ hy => hy.2.2⟩

/-- **Parallel sections differ by one element on preconnected sets.** -/
theorem exists_forall_smul_eq (hs : IsParallelSection Θ U s) (hs' : IsParallelSection Θ U' s')
    {S : Set M} (hS : IsPreconnected S) (hSU : S ⊆ U) (hSU' : S ⊆ U') :
    ∃ g : G, ∀ y ∈ S, s' y = op g • s y := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨1, fun y hy => hy.elim⟩
  choose g hg using fun y : S => exists_eventually_smul_eq hs hs' (hSU y.2) (hSU' y.2)
  refine ⟨g ⟨x, hx⟩, fun y hy => ?_⟩
  have : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.1 hS
  have hloc : IsLocallyConstant g := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro z
    filter_upwards [(continuous_subtype_val.tendsto z).eventually (hg z)] with w hw
    exact P.smul_left_injective (s w.1) ((hg w).self_of_nhds.symm.trans hw)
  rw [← hloc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hx⟩]
  exact (hg ⟨y, hy⟩).self_of_nhds

end Gauge.AxelrodSinger

end
