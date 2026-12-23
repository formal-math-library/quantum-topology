/-
The virtual class of the maps of genus zero is the fundamental class.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.CompactSpace
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.DegreeOne
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.FixedComplement
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.GraphIntegral
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.Reduction

/-!
# The virtual class in genus zero

The stable maps of genus zero and degree `d > 0` to the sphere have no obstructions, and their space
is a compact complex orbifold of dimension `2 d - 2`.  Its virtual class is the fundamental class.

## Main results

* `GromovWitten.FixedMaps.isVirtualClass_iff_apply_eq_integral`
-/

open AlgebraicTopology Function Set StableMappingClass.Moduli StableMappingClass.Recon Topology
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {d r : ℕ}

/-- The virtual class of the maps of genus zero is the integral, up to the dimension. -/
theorem IsVirtualClass.apply_eq_integral_of_le {hd : 0 < d} (hr : r + 2 = 2 * 0 + 2 * d)
    [CompactSpace (StableMap.SmallModuli 0 0 d)] [T2Space (StableMap.SmallModuli 0 0 d)]
    {chart : StableMap.Moduli 0 0 d → OrbifoldChart r (StableMap.Moduli 0 0 d)}
    (hM : IsOrbifoldAtlas StableMap.Moduli.cardAut chart)
    (hchart : StableMap.Moduli.HasBranchCoordinates chart)
    {c : MapCohomology 0 d →ₗ[ℂ] ℂ[T;T⁻¹]} (hc : IsVirtualClass hd c) {k : ℕ} (hk : k ≤ 2 * r)
    (x : singularCohomologyB ℂ (HomotopyQuotient Unit (StableMap.SmallModuli 0 0 d)) ℂ k) :
    c (ComplexCohomology.of k x) = LaurentPolynomial.C
      ((hM.mapHomeomorph (StableMap.toSmallModuli 0 0 d)).integral
        (ComplexCohomology.pullback (atBasic _) (ComplexCohomology.of k x))) := by
  have := StableMap.continuousSMul (g := 0) (n := 0) hd
  obtain ⟨V, hV, ⟨N, hN⟩, h⟩ := exists_subMulAction hd hr
  let hM' := hM.mapHomeomorph (StableMap.toSmallModuli 0 0 d)
  refine GromovWitten.apply_eq_integral_of_le hc.1 hM' hV hN (fun {k} a hk ha => ?_) hk x
  -- the class is a sum of classes with support at the fixed maps with one graph
  obtain ⟨s, y, hy, rfl⟩ := h a ha
  let L : singularCocyclesB ℂ (HomotopyQuotient Unit (StableMap.SmallModuli 0 0 d)) ℂ k →ₗ[ℂ]
      ℂ[T;T⁻¹] := c ∘ₗ ComplexCohomology.of k ∘ₗ Submodule.mkQ _
  let I : singularCocyclesB ℂ (HomotopyQuotient Unit (StableMap.SmallModuli 0 0 d)) ℂ k →ₗ[ℂ] ℂ :=
    hM'.integral ∘ₗ (ComplexCohomology.pullback (atBasic _)).toLinearMap ∘ₗ
      ComplexCohomology.of k ∘ₗ Submodule.mkQ _
  change L (∑ Γ ∈ s, y Γ) = LaurentPolynomial.C (I (∑ Γ ∈ s, y Γ))
  rw [map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  rcases hk with rfl | rfl
  · rcases eq_or_ne r 0 with rfl | hr0
    · obtain rfl : d = 1 := by omega
      obtain ⟨p, -⟩ := range_nonempty (graphMap hd Γ.graph)
      exact hc.apply_eq_integral_of_degree_one hM ((StableMap.toSmallModuli 0 0 1).symm p) _
    · exact hc.apply_eq_integral hr hr0 hM hchart Γ (hy Γ hΓ)
  · refine (hc.apply_eq_zero_of_odd ⟨r, rfl⟩ Γ.graph (hy Γ hΓ)).trans ?_
    rw [show I (y Γ) = 0 from (congrArg hM'.integral (singularCohomologyRingMap_of ℂ (atBasic _)
      (2 * r + 1) (Submodule.Quotient.mk (y Γ)))).trans (hM'.integral_of_ne (by omega) _), map_zero]

instance {g n : ℕ} [NeZero d] : CompactSpace (StableMap.Moduli g n d) :=
  StableMap.compactSpace_stableMaps (NeZero.pos d)

instance {g n : ℕ} [NeZero d] : T2Space (StableMap.Moduli g n d) :=
  StableMap.t2Space_stableMaps (NeZero.pos d)

/-- **The virtual class of the maps of genus zero is the fundamental class**
(`GromovWitten.FixedMaps.IsVirtualClass`).  The space `M` of stable maps of genus zero and degree
`d > 0` to the sphere has an orbifold atlas with the branch points as coordinates
(`StableMap.Moduli.exists_isOrbifoldAtlas`).  For every such atlas the virtual class is the linear
form over the polynomials in the parameter that takes the equivariant classes up to the dimension of
`M` to the integrals of their restrictions to `M`.  A class of higher degree is a multiple of the
parameter, which gives the other values. -/
theorem isVirtualClass_iff_apply_eq_integral [NeZero d] (hr : r + 2 = 2 * d)
    {chart : StableMap.Moduli 0 0 d → OrbifoldChart r (StableMap.Moduli 0 0 d)}
    (hM : IsOrbifoldAtlas StableMap.Moduli.cardAut chart)
    (hchart : StableMap.Moduli.HasBranchCoordinates chart)
    {c : MapCohomology 0 d →ₗ[ℂ] ℂ[T;T⁻¹]} : IsVirtualClass (NeZero.pos d) c ↔
      (∀ x, c (x * mapParameter (NeZero.pos d)) = LaurentPolynomial.T 1 * c x) ∧ ∀ k ≤ 2 * r,
        ∀ x : singularCohomologyB ℂ (HomotopyQuotient Unit (StableMap.SmallModuli 0 0 d)) ℂ k,
          c (ComplexCohomology.of k x) = LaurentPolynomial.C
            ((hM.mapHomeomorph (StableMap.toSmallModuli 0 0 d)).integral
              (ComplexCohomology.pullback (atBasic _) (ComplexCohomology.of k x))) := by
  have hd := NeZero.pos d
  have := StableMap.continuousSMul (g := 0) (n := 0) hd
  have h {c : MapCohomology 0 d →ₗ[ℂ] ℂ[T;T⁻¹]} (hc : IsVirtualClass hd c) {k : ℕ} :=
    hc.apply_eq_integral_of_le (k := k) (by omega) hM hchart
  refine ⟨fun hc => ⟨hc.1, fun k hk => h hc hk⟩, fun hc => ?_⟩
  obtain ⟨c', hc', -⟩ := existsUnique_isVirtualClass (g := 0) hd
  rwa [eq_of_apply_eq_of_le hc.1 (hM.mapHomeomorph (StableMap.toSmallModuli 0 0 d)) hc'.1
    fun k hk x => (hc.2 k hk x).trans (h hc' hk x).symm]

end GromovWitten.FixedMaps
