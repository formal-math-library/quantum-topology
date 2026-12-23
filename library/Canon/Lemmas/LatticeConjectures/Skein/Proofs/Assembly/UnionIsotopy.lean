/-
Isotopies united with a graph, and isotopies that leave a neighbourhood of a point.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Loose.Union

/-!
# Isotopies united with a graph

A chain of loose moves in a set meets a compact part of it only, so it stays off a neighbourhood
of every point outside the set. An invariant therefore takes one value on the two ends of the
chain united with a graph near such a point, as a small meridian of a removed curve.

## Main results

* `LatticeConjectures.Skein.IsLooseMove.exists_isCompact`: the compact set of a move.
* `LatticeConjectures.Skein.IsRegionInvariant.exists_nhds_map_unionGraph`: graphs near a point
  outside the region are carried along a chain of moves.
* `LatticeConjectures.Skein.IsRegionInvariant.map_unionGraph_right`: the second graph of a union
  may be moved off the first.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonGraphB.Exists
open RibbonSkein RibbonSkein.EmbeddedRibbonGraph
open scoped ContDiff Manifold Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {U : Set M} {T T' K K' : InManifold C o}

omit [T2Space M] in
/-- The stages of a loose move fill a compact set. -/
theorem IsLooseMove.exists_isCompact (h : IsLooseMove U T T') :
    ∃ S : Set M, IsCompact S ∧ S ⊆ U ∧ IsLooseMove S T T' := by
  obtain ⟨ψ, N, F, hψ, hF, h0, h1⟩ := h
  refine ⟨ψ '' ⋃ t ∈ Icc (0 : ℝ) 1, shapePoints (F.shapeAt t),
    (isCompact_stages F).image_of_continuousOn
      (hψ.contMDiffOn.continuousOn.mono (iUnion₂_subset fun t ht => (hF t ht).1)), ?_,
    ψ, N, F, hψ, fun t ht => ⟨(hF t ht).1, image_mono
      (subset_biUnion_of_mem (u := fun t => shapePoints (F.shapeAt t)) ht)⟩, h0, h1⟩
  rw [image_iUnion₂]
  exact iUnion₂_subset fun t ht => (hF t ht).2

/-- The union does not depend on the order of the graphs. -/
theorem unionGraph_comm (h : Disjoint T.support K.support) :
    unionGraph T K = unionGraph K T :=
  InManifold.ext_figure (by rw [figure_unionGraph h, figure_unionGraph h.symm, sup_comm])

/-- An isotopy off a graph, united with it, is an isotopy. -/
theorem IsLooseIsotopic.unionGraph (h : IsLooseIsotopic U T T') (hK : Disjoint U K.support) :
    IsLooseIsotopic (U ∪ K.support) (Skein.unionGraph T K) (Skein.unionGraph T' K) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.unionGraph hK)
  | refl _ => exact .refl _
  | symm _ _ _ h => exact .symm _ _ h
  | trans _ _ _ _ _ h h' => exact .trans _ _ _ h h'

omit [T2Space M] in
/-- The ends of a chain of moves in a set lie in it together. -/
theorem IsLooseIsotopic.support_subset_iff (h : IsLooseIsotopic U T T') :
    T.support ⊆ U ↔ T'.support ⊆ U := by
  induction h with
  | rel _ _ h => exact iff_of_true h.support_subset.1 h.support_subset.2
  | refl _ => rfl
  | symm _ _ _ h => exact h.symm
  | trans _ _ _ _ _ h h' => exact h.trans h'

variable [BraidedCategory C] {k : Type*} [CommRing k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {X : Type*} [AddCommGroup X] [Module k X]
  {θ : 𝟭 C ≅ 𝟭 C} {g : InManifold C o → X} {V : Set M}

/-- **Graphs near a point outside the region** are carried along a chain of moves in it. -/
theorem IsRegionInvariant.exists_nhds_map_unionGraph (hg : IsRegionInvariant k θ U g)
    (h : IsLooseIsotopic U T T') {y : M} (hy : y ∉ U) :
    ∃ N ∈ 𝓝 y, ∀ K : InManifold C o, K.support ⊆ N → K.support ⊆ U →
      g (Skein.unionGraph T K) = g (Skein.unionGraph T' K) := by
  induction h with
  | rel _ _ h =>
    obtain ⟨S, hS, hSU, hmove⟩ := h.exists_isCompact
    refine ⟨Sᶜ, hS.isClosed.isOpen_compl.mem_nhds fun hyS => hy (hSU hyS), fun K hKN hKU => ?_⟩
    exact hg.map_move _ _ ((hmove.unionGraph (disjoint_right.2 fun x hx => hKN hx)).mono
      (union_subset hSU hKU))
  | refl _ => exact ⟨univ, univ_mem, fun _ _ _ => rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨N, hN, h⟩ := ih
    exact ⟨N, hN, fun K hKN hKU => (h K hKN hKU).symm⟩
  | trans _ _ _ _ _ ih ih' =>
    obtain ⟨N, hN, h⟩ := ih
    obtain ⟨N', hN', h'⟩ := ih'
    exact ⟨N ∩ N', inter_mem hN hN', fun K hKN hKU =>
      (h K (hKN.trans inter_subset_left) hKU).trans (h' K (hKN.trans inter_subset_right) hKU)⟩

/-- The second graph of a union may be moved off the first. -/
theorem IsRegionInvariant.map_unionGraph_right (hg : IsRegionInvariant k θ U g)
    (h : IsLooseIsotopic V K K') (hVU : V ⊆ U) (hT : T.support ⊆ U) (hd : Disjoint V T.support)
    (hK : K.support ⊆ V) : g (Skein.unionGraph T K) = g (Skein.unionGraph T K') := by
  rw [unionGraph_comm ((hd.mono_left hK).symm),
    unionGraph_comm ((hd.mono_left (h.support_subset_iff.1 hK)).symm)]
  exact hg.map_isotopic ((h.unionGraph hd).mono (union_subset hVU hT))

end LatticeConjectures.Skein
