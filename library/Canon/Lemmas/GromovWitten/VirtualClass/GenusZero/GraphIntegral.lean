/-
The virtual class of genus zero at the classes with support at one graph.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.ChartIntegral
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.GraphCount
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.GraphValue

/-!
# Classes with support at the fixed maps with one graph

The space of stable maps of genus zero to the sphere is a compact orbifold.  Let `x` be an
equivariant class of the top degree with support at the fixed maps with one graph.  The virtual
class takes `x` to a multiple of its integral over the orbifold, by a factor of norm at most one
that only depends on the graph.  The class of a fixed branch divisor is a sum of such classes whose
integrals are not negative, and its value is the sum of these integrals.  So all factors are one.

## Main results

* `GromovWitten.FixedMaps.IsVirtualClass.apply_eq_integral`
-/

open AlgebraicTopology GromovWitten.TorusKnotBrane Set StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon Topology
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d r : ℕ} {hd : 0 < d}

/-- Two graphs that have a fixed map in common have the same fixed maps. -/
theorem range_graphMap_eq {Γ Γ' : NumberedGraph g 0 0 d} {p : StableMap.SmallModuli g 0 d}
    (h : p ∈ range (graphMap hd Γ.graph)) (h' : p ∈ range (graphMap hd Γ'.graph)) :
    range (graphMap hd Γ.graph) = range (graphMap hd Γ'.graph) := by
  rw [range_graphMap] at h h' ⊢
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨x', hx', he⟩ := h'
  obtain rfl : x' = x := Subtype.ext (Subtype.ext ((StableMap.toSmallModuli g 0 d).injective he))
  rw [range_graphMap, range_glue_eq Γ hx, range_glue_eq Γ' hx']

/-- The fixed maps with a graph over a fixed branch divisor belong to one of the graphs of a list
for this divisor. -/
theorem exists_mem_range_graphMap_eq {hr : r + 2 = 2 * g + 2 * d} {j : Fin (r + 1)}
    {s : Finset (NumberedGraph g 0 0 d)}
    (hU : ⋃ Γ ∈ s, range (graphMap hd Γ.graph) = branchMap hd hr ⁻¹' {.point j})
    (Γ : NumberedGraph g 0 0 d) (hj : ∑ v, branchNumber Γ.graph (.inl v) = j) :
    ∃ Γ' ∈ s, range (graphMap hd Γ'.graph) = range (graphMap hd Γ.graph) := by
  obtain ⟨p, hp⟩ := range_nonempty (graphMap hd Γ.graph)
  have h : p ∈ branchMap hd hr ⁻¹' {.point j} := by
    obtain ⟨y, rfl⟩ := hp
    exact (branchMap_toSmallModuli hd hr _).trans (branchForm_glueMap hd hr _ _ hj)
  obtain ⟨Γ', h', hp'⟩ := mem_iUnion₂.1 (hU.superset h)
  exact ⟨Γ', h', range_graphMap_eq hp' hp⟩

/-- **The virtual class of genus zero at a class with support at one graph** is its integral over
the orbifold of stable maps. -/
theorem IsVirtualClass.apply_eq_integral {d r : ℕ} {hd : 0 < d}
    (hr : r + 2 = 2 * 0 + 2 * d) (hr0 : r ≠ 0) [CompactSpace (StableMap.SmallModuli 0 0 d)]
    [T2Space (StableMap.SmallModuli 0 0 d)]
    {chart : StableMap.Moduli 0 0 d → OrbifoldChart r (StableMap.Moduli 0 0 d)}
    (hM : IsOrbifoldAtlas StableMap.Moduli.cardAut chart)
    (hchart : StableMap.Moduli.HasBranchCoordinates chart)
    {c : MapCohomology 0 d →ₗ[ℂ] ℂ[T;T⁻¹]} (hc : IsVirtualClass hd c)
    (Γ : NumberedGraph 0 0 0 d) {x : singularCocyclesB ℂ
        (HomotopyQuotient Unit (StableMap.SmallModuli 0 0 d)) ℂ (2 * r)}
    (hx : x.1 ∈ relativeCochains ℂ _ ℂ
          (toHomotopyQuotient '' {p | p.1 ∉ range (graphMap hd Γ.graph)}) (2 * r)) :
    c (ComplexCohomology.of _ (Submodule.Quotient.mk x)) = LaurentPolynomial.C
      ((hM.mapHomeomorph (StableMap.toSmallModuli 0 0 d)).integral
        (ComplexCohomology.pullback (atBasic _)
          (ComplexCohomology.of _ (Submodule.Quotient.mk x)))) := by
  classical
  have hj := sum_branchNumber_add_two hd Γ.graph
  rw [Fintype.sum_sum_type] at hj
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
  let j : Fin (q + 1 + 1) := ⟨∑ v, branchNumber Γ.graph (.inl v), by omega⟩
  obtain ⟨s, hs, hdisj, hU⟩ := exists_finset_graphs hd hr j
  obtain ⟨G, hGs, hG⟩ := exists_mem_range_graphMap_eq hU Γ rfl
  choose l hl hcl using fun G : NumberedGraph 0 0 0 d => hc.exists_norm_le_one hr hr0 hM G.graph
  -- the class of the branch divisor as a sum over the graphs
  let f := homotopyQuotientMap id (branchMap hd hr) (branchMap_smul hd hr)
  let θ : singularCocyclesB ℂ (HomotopyQuotient Unit (FormSpace (q + 1))) ℂ (2 * (q + 1)) :=
    ⟨(FormSpace.thomClass j).out.1, (FormSpace.thomClass j).out.2.2⟩
  have hθ : ComplexCohomology.of _ (Submodule.Quotient.mk θ) = (pointClass j).1 :=
    (congrArg (fun τ => ComplexCohomology.of _ (relativeCohomology.forget ℂ _ ℂ _ _ τ))
      (Quotient.out_eq (FormSpace.thomClass j))).trans (FormSpace.of_forget_thomClass j)
  obtain ⟨y₀, hy₀, hyz⟩ := exists_sum_graphs_eq hdisj hU (z := (singularCocycleMap ℂ ℂ _ f θ).1)
    (map_mem_relativeCocycles (mapsTo_preimage _ _) (FormSpace.thomClass j).out.2)
  obtain ⟨y, hy⟩ : ∃ y : NumberedGraph 0 0 0 d → singularCocyclesB ℂ
      (HomotopyQuotient Unit (StableMap.SmallModuli 0 0 d)) ℂ (2 * (q + 1)),
      ∀ Γ ∈ s, (y Γ).1 = y₀ Γ :=
    ⟨fun Γ => if h : Γ ∈ s then ⟨y₀ Γ, (hy₀ Γ h).2⟩ else 0, fun Γ h =>
      congrArg Subtype.val (dif_pos h)⟩
  have hyr (Γ) (h : Γ ∈ s) : (y Γ).1 ∈ relativeCochains ℂ _ ℂ
      (toHomotopyQuotient '' {p | p.1 ∉ range (graphMap hd Γ.graph)}) (2 * (q + 1)) :=
    hy Γ h ▸ (hy₀ Γ h).1
  have hyθ : ∑ Γ ∈ s, y Γ = singularCocycleMap ℂ ℂ _ f θ := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_congr rfl hy, hyz])
  let L : singularCocyclesB ℂ (HomotopyQuotient Unit (StableMap.SmallModuli 0 0 d)) ℂ
      (2 * (q + 1)) →ₗ[ℂ] MapCohomology 0 d := ComplexCohomology.of _ ∘ₗ Submodule.mkQ _
  have hp : ∑ Γ ∈ s, L (y Γ) = ComplexCohomology.pullback f (pointClass j) := by
    rw [← map_sum, hyθ, ← hθ]
    exact (singularCohomologyRingMap_of ℂ f _ (Submodule.Quotient.mk θ)).symm
  obtain ⟨n, hn, hnc⟩ := exists_nonneg_integral_eq hd hr hr0 hM hchart hdisj hU
    (FormSpace.thomClass j).out.2.1 hθ hyr hyθ
  -- the factors of the graphs are one where the integral is not zero
  have hcy (Γ) (h : Γ ∈ s) : c (L (y Γ)) = LaurentPolynomial.C (l Γ * n Γ) :=
    (hcl Γ (y Γ) (hyr Γ h)).trans (congrArg (fun z => LaurentPolynomial.C (l Γ * z)) (hn Γ h).2)
  have h1 : ∑ Γ ∈ s, l Γ * n Γ = ∑ Γ ∈ s, (n Γ : ℂ) := by
    refine (LaurentPolynomial.C (R := ℂ)).injective ((hnc c hc).symm.trans ?_).symm
    rw [← hp, map_sum, map_sum, Finset.sum_congr rfl hcy]
  have h2 : ∑ Γ ∈ s, (1 - (l Γ).re) * n Γ = 0 := by
    have h := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.re_mul_ofReal, Complex.ofReal_re] at h
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, h, sub_self]
  have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun Γ h => mul_nonneg
    (sub_nonneg.2 ((Complex.re_le_norm _).trans (hl Γ))) (hn Γ h).1).1 h2 G hGs
  -- the value at the given graph is not zero
  have hy0 {a b e : ℕ} (Γ' : FixedGraph 0 d 0 a b e) (Γ) (h : Γ ∈ s)
      (h' : ∀ z z', graphMap hd Γ' z' ≠ graphMap hd Γ.graph z) :
      graphPullback hd Γ' (L (y Γ)) = 0 :=
    graphPullback_eq_zero Γ' (hyr Γ h) fun z u => ⟨(_, u), fun ⟨z', hz⟩ => h' z' z hz.symm, rfl⟩
  have h4 : c (L (y G)) ≠ 0 := by
    refine ((isVirtualClass_iff_hasLocalForms hd hr).1 hc).apply_ne_zero G.graph (hs G hGs)
      (fun Γ' => hy0 Γ' G hGs) ?_
    rw [← hp, map_sum]
    refine (Finset.sum_eq_single_of_mem G hGs fun Γ' h' hne => hy0 _ Γ' h' fun z z' hz => ?_).symm
    exact disjoint_left.1 (hdisj h' hGs hne) ⟨z, rfl⟩ ⟨z', hz⟩
  have h5 : (l G).re = 1 := by
    refine (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right fun h => h4 ?_)).symm
    rw [hcy G hGs, h, Complex.ofReal_zero, mul_zero, map_zero]
  have h6 : l G = 1 := Complex.ext h5 (Complex.abs_re_eq_norm.1 (by
    rw [h5, abs_one]
    exact (h5.symm.trans_le (Complex.re_le_norm _)).antisymm (hl G)))
  refine (hcl G x (hG ▸ hx)).trans ?_
  rw [h6, one_mul]

end GromovWitten.FixedMaps
