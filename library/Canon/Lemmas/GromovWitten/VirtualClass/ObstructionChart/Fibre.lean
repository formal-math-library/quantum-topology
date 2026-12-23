/-
The stable maps with a fixed branch divisor.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.FixedCriterion
import Canon.Lemmas.GromovWitten.VirtualClass.BranchPointLimit
import Canon.Lemmas.GromovWitten.VirtualClass.FixedEmbedding
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Degree
import Canon.Lemmas.GromovWitten.VirtualClass.PointThom
import Canon.Lemmas.GromovWitten.VirtualClass.Unramified
import Canon.Lemmas.RelativeCohomology.DisjointSupports

/-!
# The stable maps with a fixed branch divisor

A stable map to the sphere with all branch points at `0` and `∞` is fixed by the circle.  So the
maps with the branch divisor `j [0] + (r - j) [∞]` are those that are put together along the graphs
with `j` branch points at `0`.  They are the disjoint union of finitely many closed sets, one for
every isomorphism class of graphs.  An equivariant cocycle with support at these maps is a sum of
cocycles with support at the maps with one graph.

## Main results

* `GromovWitten.FixedMaps.exists_finset_graphs`: the maps with a fixed branch divisor.
* `GromovWitten.FixedMaps.exists_sum_graphs_eq`: the cocycles with support there.
-/

open Function Set OnePoint StableMappingClass.Moduli StableMappingClass.Recon Topology
open GromovWitten.TorusKnotBrane Canon.Models.RiemannSphereOnePoint AlgebraicTopology
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction compactSpace_moduli

variable {g d r : ℕ}

/-- **A stable map with all branch points at `0` and `∞` is fixed.** -/
theorem StableMap.toModuli_mem_fixedLocus_of_branchPoints {f : StableMap g 0 d}
    (h : ∀ q ∈ branchPoints f.curve f.toFun, coordinate q = 0) : f.toModuli ∈ fixedLocus g 0 d := by
  have key (x) (hx : coordinate (f.toFun x) ≠ 0) :=
    f.exists_injOn_of_notMem_branchPoints (x := x) fun h' => hx (h _ h')
  refine toModuli_mem_fixedLocus_of_coordinate (fun x hx => (key x hx).2) (fun x hx => ?_)
    fun x hx => by_contra fun h' => ?_
  · rw [NodalCurve.specialSet, range_eq_empty, union_empty] at hx
    exact by_contra fun h' => (key x h').1 hx
  · obtain ⟨U, hU, hi⟩ := (key x h').2
    have := ChartedSpace.locallyConnectedSpace ℂ f.curve.carrier
    have h1 : {x} ∈ 𝓝 x := by
      filter_upwards [hU, isOpen_connectedComponent.mem_nhds mem_connectedComponent] with y hy hyx
      exact hi hy (mem_of_mem_nhds hU) (hx y hyx)
    have h2 := (chartAt ℂ x).isOpen_image_of_subset_source (isOpen_singleton_iff_nhds_eq_pure x |>.2
      (le_antisymm (Filter.le_pure_iff.2 h1) (pure_le_nhds x)))
        (singleton_subset_iff.2 (mem_chart_source ℂ x))
    rw [image_singleton] at h2
    exact not_isOpen_singleton _ h2

/-- The maps with a given graph, as small maps. -/
theorem range_graphMap (hd : 0 < d) (Γ : NumberedGraph g 0 0 d) :
    range (graphMap hd Γ.graph) =
      (fun x : FixedSpace g 0 0 d => StableMap.toSmallModuli g 0 d x.1) '' range Γ.glue := by
  obtain ⟨Γ, m, hm⟩ := Γ
  obtain rfl : m = ![] := Subsingleton.elim _ _
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, ⟨fun v => (toSmallModuli _ _).symm (y v), rfl⟩, rfl⟩
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨fun v => toSmallModuli _ _ (y v), congrArg (fun y => StableMap.toSmallModuli g 0 d
      (glueMap hm y)) (funext fun v => (toSmallModuli _ _).symm_apply_apply (y v))⟩

/-- The maps with one graph are a component of the space of fixed maps. -/
theorem range_glue_eq (Γ : NumberedGraph g 0 0 d) {x : FixedSpace g 0 0 d} (hx : x ∈ range Γ.glue) :
    range Γ.glue = {y | ConnectedComponents.mk y = .mk x} := by
  refine subset_antisymm (fun y hy => ?_) fun y hy => ?_
  · exact ConnectedComponents.coe_eq_coe'.2 ((isPreconnected_range Γ.continuous_glue
      ).subset_connectedComponent hx hy)
  · exact IsClopen.connectedComponent_subset ⟨(isCompact_range Γ.continuous_glue).isClosed,
      Γ.isOpenMap_glue.isOpen_range⟩ hx (ConnectedComponents.coe_eq_coe'.1 hy)

/-- **The stable maps with the branch divisor** `j [0] + (r - j) [∞]` are the disjoint union of the
fixed maps with the graphs in a finite list, which can be taken from any list of graphs that belong
to all fixed maps. -/
theorem exists_finset_graphs_of_forall (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) (j : Fin (r + 1))
    {p : NumberedGraph g 0 0 d → Prop} (hp : ∀ x, ∃ Γ, p Γ ∧ x ∈ range Γ.glue) :
    ∃ s : Finset (NumberedGraph g 0 0 d),
      (∀ Γ ∈ s, p Γ ∧ ∑ v, branchNumber Γ.graph (.inl v) = j) ∧
      (s : Set (NumberedGraph g 0 0 d)).PairwiseDisjoint (fun Γ => range (graphMap hd Γ.graph)) ∧
        ⋃ Γ ∈ s, range (graphMap hd Γ.graph) = branchMap hd hr ⁻¹' {.point j} := by
  have h0 (c : ConnectedComponents (FixedSpace g 0 0 d)) :
      ∃ Γ : NumberedGraph g 0 0 d, p Γ ∧ range Γ.glue = {x | .mk x = c} := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨Γ, h, hx⟩ := hp x
    exact ⟨Γ, h, range_glue_eq Γ hx⟩
  choose G hGp hG using h0
  refine ⟨(toFinite {Γ | Γ ∈ range G ∧ ∑ v, branchNumber Γ.graph (.inl v) = j}).toFinset,
    fun Γ hΓ => ?_, ?_, ?_⟩
  · obtain ⟨⟨c, rfl⟩, h⟩ := Finite.mem_toFinset _ |>.1 hΓ
    exact ⟨hGp c, h⟩
  · rw [Finite.coe_toFinset]
    rintro _ ⟨⟨c, rfl⟩, -⟩ _ ⟨⟨c', rfl⟩, -⟩ h
    simp only [onFun, range_graphMap, hG]
    refine (disjoint_image_iff fun x y hxy => Subtype.ext (Subtype.ext
      ((StableMap.toSmallModuli g 0 d).injective hxy))).2 (disjoint_left.2 fun x hx hx' => h ?_)
    exact congrArg G (hx.symm.trans hx')
  · classical
    ext x
    obtain ⟨x, rfl⟩ := (StableMap.toSmallModuli g 0 d).surjective x
    obtain ⟨f, rfl⟩ := Quotient.exists_rep x
    simp only [mem_iUnion, Finite.mem_toFinset, exists_prop]
    constructor
    · rintro ⟨Γ, ⟨-, hΓ⟩, y, hy⟩
      rw [← hy]
      exact (branchMap_toSmallModuli hd hr _).trans (branchForm_glueMap hd hr _ _ hΓ)
    · intro hf
      have hb : branchPoints f.curve f.toFun = .replicate j ((0 : ℂ) : OnePoint ℂ) +
          .replicate (r - j) ∞ := by
        have h := FormSpace.ofPoints_eq_point (r := r) (j := j) (B := ⟨.replicate j
          ((0 : ℂ) : OnePoint ℂ) + .replicate (r - j) ∞, by simp; omega⟩) rfl
        exact congrArg Subtype.val (FormSpace.injective_ofPoints
          ((branchMap_toSmallModuli hd hr f.toModuli).symm.trans (Eq.trans hf h.symm)))
      have hfix := StableMap.toModuli_mem_fixedLocus_of_branchPoints (f := f) fun q hq => by
        rw [hb, Multiset.mem_add] at hq
        rcases hq with hq | hq <;> rw [Multiset.eq_of_mem_replicate hq]
        exacts [coordinate_coe _, coordinate_infty]
      let X : FixedSpace g 0 0 d := ⟨⟨f.toModuli, hfix⟩, f, rfl, fun i => i.elim0⟩
      have hX : StableMap.toSmallModuli g 0 d f.toModuli ∈ range (graphMap hd (G (.mk X)).graph) :=
        (range_graphMap hd _).superset ⟨X, (hG _).superset rfl, rfl⟩
      refine ⟨G (.mk X), ⟨mem_range_self _, ?_⟩, hX⟩
      obtain ⟨y, hy⟩ := hX
      have h := (branchPoints_glueMap hd (fun v _ => exists_slotVertex_eq_of_pos hd _ v) fun v =>
        (toSmallModuli _ _).symm (y v)).symm.trans ((congrArg StableMap.Moduli.branchPoints
          ((StableMap.toSmallModuli g 0 d).injective hy)).trans hb)
      simpa [Multiset.count_replicate] using congrArg (Multiset.count ((0 : ℂ) : OnePoint ℂ)) h

/-- **The stable maps with the branch divisor** `j [0] + (r - j) [∞]` are the disjoint union of the
fixed maps with the graphs in a finite list. -/
theorem exists_finset_graphs (hd : 0 < d) (hr : r + 2 = 2 * g + 2 * d) (j : Fin (r + 1)) :
    ∃ s : Finset (NumberedGraph g 0 0 d), (∀ Γ ∈ s, ∑ v, branchNumber Γ.graph (.inl v) = j) ∧
      (s : Set (NumberedGraph g 0 0 d)).PairwiseDisjoint (fun Γ => range (graphMap hd Γ.graph)) ∧
        ⋃ Γ ∈ s, range (graphMap hd Γ.graph) = branchMap hd hr ⁻¹' {.point j} := by
  obtain ⟨s, hs, h⟩ := exists_finset_graphs_of_forall hd hr j (p := fun _ => True) fun x =>
    (exists_glue_eq x).imp fun Γ h => ⟨trivial, h⟩
  exact ⟨s, fun Γ hΓ => (hs Γ hΓ).2, h⟩

/-- **Cocycles with support at fixed maps.**  An equivariant cocycle that vanishes off the fixed
maps with the graphs in a list is the sum of cocycles that vanish off the fixed maps with one graph
of the list. -/
theorem exists_sum_graphs_eq_of_disjoint {k : ℕ} {hd : 0 < d} {s : Finset (NumberedGraph g 0 0 d)}
    (hs : (s : Set (NumberedGraph g 0 0 d)).PairwiseDisjoint fun Γ => range (graphMap hd Γ.graph))
    {U : Set (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d))}
    (hU : ∀ p, toHomotopyQuotient p ∉ U → ∃ Γ ∈ s, p.1 ∈ range (graphMap hd Γ.graph))
    {z : singularCochain (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d)) ℂ k}
    (hz : z ∈ relativeCocycles ℂ _ ℂ U k) :
    ∃ y : NumberedGraph g 0 0 d → singularCochain
      (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d)) ℂ k,
      (∀ Γ ∈ s, y Γ ∈ relativeCocycles ℂ _ ℂ
        (toHomotopyQuotient '' {p | p.1 ∉ range (graphMap hd Γ.graph)}) k) ∧
          ∑ Γ ∈ s, y Γ = z := by
  let Z (Γ : NumberedGraph g 0 0 d) : Set (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d)) :=
    (toHomotopyQuotient '' {p | p.1 ∉ range (graphMap hd Γ.graph)})ᶜ
  have hZ (Γ) (p : StableMap.SmallModuli g 0 d × (Unit → NonzeroSeq)) :
      toHomotopyQuotient p ∈ Z Γ ↔ p.1 ∈ range (graphMap hd Γ.graph) :=
    (toHomotopyQuotient_mem_image_notMem fun t => by
      rintro _ ⟨x, rfl⟩
      exact smul_graphMap hd _ t x).not_left
  have hclosed (Γ) : IsClosed (Z Γ) := by
    have := StableMap.t2Space_stableMaps hd (g := g) (n := 0)
    have := StableMap.continuousSMul (g := g) (n := 0) hd
    have h := (isCompact_range (graphMap hd Γ.graph).continuous).isClosed.isOpen_compl
    exact isClosed_compl_iff.2 ((isOpenQuotientMap_toOrbitSpace ⊤).isOpenMap _
      (h.preimage continuous_fst))
  have hdisj : (s : Set (NumberedGraph g 0 0 d)).PairwiseDisjoint Z := fun Γ hΓ Γ' hΓ' h => by
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
    exact disjoint_left.1 (hs hΓ hΓ' h) ((hZ Γ p).1 hx) ((hZ Γ' p).1 hx')
  have hsub : (⋃ Γ ∈ s, Z Γ)ᶜ ⊆ U := fun x hx => by
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
    by_contra h
    obtain ⟨Γ, hΓ, hp⟩ := hU p h
    exact hx (mem_iUnion₂.2 ⟨Γ, hΓ, (hZ Γ p).2 hp⟩)
  obtain ⟨y, hy, h⟩ := exists_sum_eq_of_disjoint s (fun Γ _ => hclosed Γ) hdisj
    ⟨relativeCochains_le_of_subset hsub k hz.1, hz.2⟩
  exact ⟨y, fun Γ hΓ => (congrArg (y Γ ∈ relativeCocycles ℂ _ ℂ · k) (compl_compl _)).mp
    (hy Γ hΓ), h⟩

/-- **Cocycles with support at a fixed branch divisor.**  An equivariant cocycle that vanishes off
the stable maps with the branch divisor `j [0] + (r - j) [∞]` is the sum of cocycles that vanish off
the fixed maps with one graph of the list. -/
theorem exists_sum_graphs_eq {k : ℕ} {hd : 0 < d} {hr : r + 2 = 2 * g + 2 * d} {j : Fin (r + 1)}
    {s : Finset (NumberedGraph g 0 0 d)}
    (hs : (s : Set (NumberedGraph g 0 0 d)).PairwiseDisjoint fun Γ => range (graphMap hd Γ.graph))
    (hU : ⋃ Γ ∈ s, range (graphMap hd Γ.graph) = branchMap hd hr ⁻¹' {.point j})
    {z : singularCochain (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d)) ℂ k}
    (hz : z ∈ relativeCocycles ℂ _ ℂ (homotopyQuotientMap id (branchMap hd hr)
      (branchMap_smul hd hr) ⁻¹' FormSpace.offPoint j) k) :
    ∃ y : NumberedGraph g 0 0 d → singularCochain
      (HomotopyQuotient Unit (StableMap.SmallModuli g 0 d)) ℂ k,
      (∀ Γ ∈ s, y Γ ∈ relativeCocycles ℂ _ ℂ
        (toHomotopyQuotient '' {p | p.1 ∉ range (graphMap hd Γ.graph)}) k) ∧
          ∑ Γ ∈ s, y Γ = z :=
  exists_sum_graphs_eq_of_disjoint hs (fun p hp => by
    simpa only [mem_iUnion, exists_prop] using hU.superset (not_not.1 (mt
      (FormSpace.toHomotopyQuotient_mem_offPoint j (p := (branchMap hd hr p.1, p.2))).2 hp))) hz

end GromovWitten.FixedMaps
