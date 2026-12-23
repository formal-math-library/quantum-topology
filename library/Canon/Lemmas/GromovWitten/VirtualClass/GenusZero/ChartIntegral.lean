/-
The virtual class of the maps of genus zero near the fixed maps with one graph.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.Basic
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.Derivative
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.LocalIntegral
import Canon.Lemmas.GromovWitten.VirtualClass.ObstructionChart.WithoutObstructions
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Connected

/-!
# The virtual class in genus zero near the fixed maps

Maps of genus zero have no obstructions.  So at a class of top degree with support at the fixed maps
with one graph the virtual class is a multiple of the integral over the compact orbifold of stable
maps, and at such a class of odd degree it is zero.

## Main results

* `GromovWitten.FixedMaps.IsVirtualClass.exists_norm_le_one`
* `GromovWitten.FixedMaps.IsVirtualClass.apply_eq_zero_of_odd`
-/

open AlgebraicTopology GromovWitten.TorusKnotBrane GromovWitten.VertexChart Set
open StableMappingClass StableMappingClass.Moduli StableMappingClass.Recon
open scoped LaurentPolynomial

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {d r k a b e : ℕ} {hd : 0 < d} {c : MapCohomology 0 d →ₗ[ℂ] ℂ[T;T⁻¹]}

/-- Maps of genus zero have no obstructions. -/
theorem obstructionRank_residueObstructionChart (Γ : FixedGraph 0 d 0 a b e) :
    (residueObstructionChart hd Γ).obstructionRank = 0 := by
  have h v : (Γ.genus v : ℕ) = 0 := by omega
  refine Eq.trans (congrArg₂ (· + ·) (Finset.sum_eq_zero fun i _ => ?_)
    (Finset.sum_eq_zero fun i _ => ?_)) (add_zero 0)
  · exact (Fintype.card_fin _).trans (h (.inl i))
  · exact (Fintype.card_fin _).trans (h (.inr i))

/-- Maps of genus zero with branch points have deformations that are not fixed. -/
theorem rank_residueObstructionChart_ne_zero (hr : r + 2 = 2 * 0 + 2 * d) (hr0 : r ≠ 0)
    (Γ : FixedGraph 0 d 0 a b e) : (residueObstructionChart hd Γ).rank ≠ 0 := by
  have h : (residueObstructionChart hd Γ).rank = ∑ v, Fintype.card (graphVertex hd Γ v).coord :=
    (Fintype.sum_sum_type fun v => Fintype.card (graphVertex hd Γ v).coord).symm
  obtain ⟨v, hv⟩ : ∃ v, branchNumber Γ v ≠ 0 := by
    by_contra! h1
    have h2 := sum_branchNumber_add_two hd Γ
    simp_rw [h1] at h2
    rw [Finset.sum_const_zero] at h2
    omega
  have h1 : Fintype.card (graphVertex hd Γ v).coord ≠ 0 := by
    have h2 := (graphVertex hd Γ v).card_coord
    have h3 := branchNumber_add_two (Γ := Γ) (v := v) hd
    have h4 := two_lt_numPoints Γ ![] v
    have h5 : (Γ.genus v : ℕ) = 0 := by omega
    by_cases h6 : IsPoint Γ ![] v
    · have h7 : numPoints Γ ![] v = 3 := if_pos h6
      omega
    · have h7 : numPoints Γ ![] v = (slots Γ ![] v).length := if_neg h6
      omega
  rw [h]
  exact fun h2 => h1 (Finset.sum_eq_zero_iff.1 h2 v (Finset.mem_univ v))

/-- **Near the fixed maps with one graph** the virtual class of the maps of genus zero is a multiple
of the integral over the compact orbifold of stable maps. -/
theorem IsVirtualClass.exists_norm_le_one (hr : r + 2 = 2 * 0 + 2 * d) (hr0 : r ≠ 0)
    [CompactSpace (StableMap.SmallModuli 0 0 d)] [T2Space (StableMap.SmallModuli 0 0 d)]
    {chart : StableMap.Moduli 0 0 d → OrbifoldChart r (StableMap.Moduli 0 0 d)}
    (hM : IsOrbifoldAtlas StableMap.Moduli.cardAut chart) (hc : IsVirtualClass hd c)
    (Γ : FixedGraph 0 d 0 a b e) :
    ∃ l : ℂ, ‖l‖ ≤ 1 ∧ ∀ x : singularCocyclesB ℂ
        (HomotopyQuotient Unit (StableMap.SmallModuli 0 0 d)) ℂ (2 * r),
      x.1 ∈ relativeCochains ℂ _ ℂ
          (toHomotopyQuotient '' {p | p.1 ∉ range (graphMap hd Γ)}) (2 * r) →
        c (ComplexCohomology.of _ (Submodule.Quotient.mk x)) = LaurentPolynomial.C
          (l * (hM.mapHomeomorph (StableMap.toSmallModuli 0 0 d)).integral
            (ComplexCohomology.pullback (atBasic _)
              (ComplexCohomology.of _ (Submodule.Quotient.mk x)))) := by
  have := StableMap.continuousSMul (g := 0) (n := 0) hd
  have hK : (residueObstructionChart hd Γ).HasClass (isOrbifoldAtlas_graphAtlas Γ) c :=
    ((isVirtualClass_iff_hasClass hd).1 hc).2 Γ _ (isOfMaps_residueObstructionChart hd Γ)
  rw [← range_smallGraphMap]
  have (v : Fin a ⊕ Fin b) : ConnectedSpace (SmallModuli (Γ.genus v) (numPoints Γ ![] v)) := by
    have := connectedSpace_moduli (two_lt_numPoints Γ ![] v)
    exact (toSmallModuli _ _).surjective.connectedSpace (toSmallModuli _ _).continuous
  refine hK.exists_norm_le_one (hM.mapHomeomorph (StableMap.toSmallModuli 0 0 d))
    (obstructionRank_residueObstructionChart Γ) ?_ (rank_residueObstructionChart_ne_zero hr hr0 Γ)
  have h := rank_residueObstructionChart_add (hd := hd) Γ
  rw [obstructionRank_residueObstructionChart,
    Fintype.sum_sum_type fun v => 3 * (Γ.genus v : ℕ) + numPoints Γ ![] v - 3] at h
  omega

/-- **Near the fixed maps with one graph** the virtual class of the maps of genus zero is zero at
classes of odd degree. -/
theorem IsVirtualClass.apply_eq_zero_of_odd (hk : Odd k) (hc : IsVirtualClass hd c)
    (Γ : FixedGraph 0 d 0 a b e) {x : singularCocyclesB ℂ
        (HomotopyQuotient Unit (StableMap.SmallModuli 0 0 d)) ℂ k}
    (hx : x.1 ∈ relativeCochains ℂ _ ℂ
      (toHomotopyQuotient '' {p | p.1 ∉ range (graphMap hd Γ)}) k) :
    c (ComplexCohomology.of _ (Submodule.Quotient.mk x)) = 0 := by
  have := StableMap.continuousSMul (g := 0) (n := 0) hd
  have := StableMap.t2Space_stableMaps (g := 0) (n := 0) hd
  have hK : (residueObstructionChart hd Γ).HasClass (isOrbifoldAtlas_graphAtlas Γ) c :=
    ((isVirtualClass_iff_hasClass hd).1 hc).2 Γ _ (isOfMaps_residueObstructionChart hd Γ)
  rw [← range_smallGraphMap] at hx
  exact hK.apply_eq_zero_of_odd (obstructionRank_residueObstructionChart Γ) hc.1 hk hx

end GromovWitten.FixedMaps
