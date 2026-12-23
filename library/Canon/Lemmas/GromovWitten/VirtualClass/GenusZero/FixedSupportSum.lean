/-
Equivariant classes with support at the fixed maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.FormChart
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Fibre

/-!
# Classes with support at the fixed maps

An equivariant class of the space of the stable maps that vanishes near all other maps is a sum of
classes with support at the fixed maps with one graph.

## Main results

* `GromovWitten.FixedMaps.exists_sum_graphs_of_map_eq_zero`.
-/

open Function Set StableMappingClass.Moduli StableMappingClass.Recon AlgebraicTopology

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d r : ℕ}

/-- **The fixed maps** are the disjoint union of those with the graphs in a finite list. -/
theorem exists_finset_fixedGraphs (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) :
    ∃ s : Finset (NumberedGraph g 0 0 d),
      (s : Set (NumberedGraph g 0 0 d)).PairwiseDisjoint (fun Γ => range (graphMap hd Γ.graph)) ∧
        ⋃ Γ ∈ s, range (graphMap hd Γ.graph) = branchMap hd hr ⁻¹' range FormSpace.point := by
  classical
  choose s _ hs hU using exists_finset_graphs (g := g) hd hr
  refine ⟨Finset.univ.biUnion s, fun Γ hΓ Γ' hΓ' h => ?_, ?_⟩
  · obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.1 hΓ
    obtain ⟨j', -, hj'⟩ := Finset.mem_biUnion.1 hΓ'
    obtain rfl | hjj := eq_or_ne j j'
    · exact hs j hj hj' h
    refine disjoint_left.2 fun x hx hx' => ?_
    have h1 : branchMap hd hr x = .point j := (hU j).subset (mem_iUnion₂.2 ⟨Γ, hj, hx⟩)
    have h2 : branchMap hd hr x = .point j' := (hU j').subset (mem_iUnion₂.2 ⟨Γ', hj', hx'⟩)
    exact one_ne_zero ((Pi.single_eq_same (M := fun _ => ℂ) j 1).symm.trans
      ((FormSpace.mk_eq_point_iff j').1 (h1.symm.trans h2) j hjj))
  · rw [← iUnion_singleton_eq_range, preimage_iUnion, Finset.set_biUnion_biUnion]
    simp only [Finset.mem_univ, iUnion_true, hU]

/-- **Classes with support at the fixed maps.**  A class that vanishes on an open set is a sum of
classes with support at the fixed maps with one graph, if all maps outside the set are fixed. -/
theorem exists_sum_graphs_of_map_eq_zero (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d)
    [ContinuousSMul (Unit → ℂˣ) (StableMap.SmallModuli g 0 d)]
    {V : SubMulAction (Unit → ℂˣ) (StableMap.SmallModuli g 0 d)}
    (hV : IsOpen (V : Set (StableMap.SmallModuli g 0 d)))
    (h : ∀ x ∉ V, ∃ j, branchMap hd hr x = FormSpace.point j) {k : ℕ}
    {x : singularCohomologyB ℂ (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d)) ℂ k}
    (hx : singularCohomologyB.map ℂ ℂ k (homotopyQuotientMap id (subInclusion V)
      (subInclusion_smul V)) x = 0) :
    ∃ (s : Finset (NumberedGraph g 0 0 d)) (y : NumberedGraph g 0 0 d → singularCocyclesB ℂ
        (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d)) ℂ k),
      (∀ Γ ∈ s, (y Γ).1 ∈ relativeCochains ℂ _ ℂ
        (toHomotopyQuotient '' {p | p.1 ∉ range (graphMap hd Γ.graph)}) k) ∧
      x = Submodule.Quotient.mk (∑ Γ ∈ s, y Γ) := by
  classical
  have hi := (isOpenEmbedding_subInclusion V hV).isEmbedding
  let i := homotopyQuotientMap id (subInclusion V) (subInclusion_smul V)
  have h0 : singularCohomologyB.map ℂ ℂ k ((ContinuousMap.id _).restrict (range i)) x = 0 := by
    have : (ContinuousMap.id _).restrict (range i) = i.comp (hi.toHomeomorph.symm : C(_, _)) :=
      ContinuousMap.ext fun z => congrArg Subtype.val (hi.toHomeomorph.apply_symm_apply z).symm
    rw [this, singularCohomologyB.map_comp, LinearMap.comp_apply, hx, map_zero]
  obtain ⟨φ, rfl, hφ⟩ := StableMappingClass.ComplexCohomology.exists_rep_isVanishingOn h0
  obtain ⟨s, hs, hU⟩ := exists_finset_fixedGraphs (g := g) hd hr
  obtain ⟨y, hy, hsum⟩ := exists_sum_graphs_eq_of_disjoint hs (U := range i) (fun p hp => by
    obtain ⟨j, hj⟩ := h p.1 fun hp' => hp ⟨toHomotopyQuotient (⟨p.1, hp'⟩, p.2), rfl⟩
    simpa only [mem_iUnion, exists_prop] using hU.superset ⟨j, hj.symm⟩)
    ⟨mem_relativeCochains_iff_isVanishingOn.2 hφ, φ.2⟩
  let Y (Γ : NumberedGraph g 0 0 d) : singularCocyclesB ℂ _ ℂ k :=
    if hΓ : Γ ∈ s then ⟨y Γ, mem_singularCocycles.2 (mem_relativeCocycles_iff.1 (hy Γ hΓ)).2⟩ else 0
  have hY (Γ) (hΓ : Γ ∈ s) : (Y Γ).1 = y Γ := congrArg Subtype.val (dif_pos hΓ)
  refine ⟨s, Y, fun Γ hΓ => hY Γ hΓ ▸ (mem_relativeCocycles_iff.1 (hy Γ hΓ)).1,
    congrArg _ (Subtype.ext ?_)⟩
  rw [← hsum, AddSubmonoidClass.coe_finsetSum]
  exact Finset.sum_congr rfl fun Γ hΓ => (hY Γ hΓ).symm

end GromovWitten.FixedMaps
