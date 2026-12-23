/-
The virtual fundamental class in genus zero.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.VirtualClass
import Canon.Lemmas.GromovWitten.VirtualClass.GenusZero.FundamentalClass

/-!
# The virtual fundamental class in genus zero

The stable maps of genus zero to the line have no obstructions, and their virtual fundamental class
is the fundamental class of a compact complex orbifold.

## Main results

* `GromovWitten.FixedMaps.exists_isOrbifoldAtlas_isVirtualFundamentalClass_iff`
-/

open AlgebraicTopology StableMappingClass.Moduli StableMappingClass.Recon

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {d r : ℕ}

/-- **In genus zero the virtual fundamental class is the fundamental class**
(`GromovWitten.FixedMaps.IsVirtualFundamentalClass`).  The space `M` of stable maps of genus zero
and degree `d > 0` to the line is a compact complex orbifold of dimension `r = 2 d - 2`.  The weight
of a map is the number of its automorphisms, and near a map with `r` different branch points in `ℂ`
these are holomorphic coordinates.

For every such atlas a class of the equivariant homology is the virtual fundamental class if and
only if it takes the equivariant classes up to degree `2 r` to the integrals of their restrictions
to `M`.  A class of higher degree is a multiple of the parameter, which gives the other values. -/
theorem exists_isOrbifoldAtlas_isVirtualFundamentalClass_iff [NeZero d] (hr : r + 2 = 2 * d) :
    (∃ chart : StableMap.Moduli 0 0 d → OrbifoldChart r (StableMap.Moduli 0 0 d),
      IsOrbifoldAtlas StableMap.Moduli.cardAut chart ∧
        StableMap.Moduli.HasBranchCoordinates chart) ∧
    ∀ (chart : StableMap.Moduli 0 0 d → OrbifoldChart r (StableMap.Moduli 0 0 d))
      (hM : IsOrbifoldAtlas StableMap.Moduli.cardAut chart),
      StableMap.Moduli.HasBranchCoordinates chart →
        ∀ v : EquivariantHomology (StableMap.SmallModuli 0 0 d),
          IsVirtualFundamentalClass (NeZero.pos d) v ↔ ∀ k ≤ 2 * r,
            ∀ x : singularCohomologyB ℂ (HomotopyQuotient Unit (StableMap.SmallModuli 0 0 d)) ℂ k,
              v (ComplexCohomology.of k x) = LaurentPolynomial.C
                ((hM.mapHomeomorph (StableMap.toSmallModuli 0 0 d)).integral
                  (ComplexCohomology.pullback (atBasic _) (ComplexCohomology.of k x))) := by
  refine ⟨StableMap.Moduli.exists_isOrbifoldAtlas (NeZero.pos d) hr, fun chart hM hchart v =>
    (isVirtualFundamentalClass_iff _).trans ((isVirtualClass_iff_apply_eq_integral hr hM
      hchart).trans (and_iff_right fun x => ?_))⟩
  have := StableMap.continuousSMul (g := 0) (n := 0) (NeZero.pos d)
  exact (congrArg (fun y => v.1 (x * y)) (parameterClass_eq _)).symm.trans (v.2 x)

end GromovWitten.FixedMaps
