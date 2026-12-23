/-
The virtual fundamental class of the space of stable maps to the line.
-/
import Canon.Lemmas.GromovWitten.BehrendFantechi.ConeClass
import Canon.Lemmas.GromovWitten.BehrendFantechi.ResidueTangentSequence
import Canon.Lemmas.GromovWitten.BehrendFantechi.SequenceEuler
import Canon.Lemmas.GromovWitten.VirtualClass.Basic

/-!
# The virtual fundamental class of Behrend and Fantechi

Let `M` be the space of stable maps of genus `g` and degree `d > 0` to the line.  Behrend and
Fantechi construct its virtual fundamental class from the perfect obstruction theory of the maps.
Locally `M` is the set of zeros of a section of a bundle of obstructions, and the class is the image
of the cycle of the normal cone of the zeros under the Thom isomorphism of this bundle.

## Main definitions

* `GromovWitten.FixedMaps.IsVirtualFundamentalClass`: the virtual fundamental class.

## Main results

* `GromovWitten.FixedMaps.existsUnique_isVirtualFundamentalClass`: there is exactly one.
-/

open GromovWitten.TorusKnotBrane StableMappingClass.Recon

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] nonzeroSeqAction

variable {g d : ℕ}

/-- The **virtual fundamental class** of Behrend and Fantechi of the space `M` of all stable maps of
genus `g` and degree `d > 0` to the line, without marked points.  The multiplicative group acts on
the line and on `M`, and the class `v` lies in the equivariant homology of `M`, after localisation.

A chart `K` describes an open part of `M` as the zeros of a section `s` of a bundle `O` over an
orbifold `V`.  It carries the perfect obstruction theory of the maps if the derivative `T V → O` of
`s` has the deformations of the maps as its kernel and their obstructions as its cokernel
(`GraphObstructionChart.TangentSequence`).  The normal cone `C` of the zeros lies in `O`.  In every
such chart `v` is the image of the cycle `[C]` under the Thom isomorphism of `O`
(`ObstructionChart.HasConeClass`).

Every stable map lies in such a chart (`exists_forall_mem_range_toSpace`), and there is exactly one
class `v` (`existsUnique_isVirtualFundamentalClass`).  The derivative is taken at the maps that the
group fixes, with the weights of the group, which determine the multiplicities.  At the other maps
the section is the obstruction theory relative to the domains (`exists_obstructionSequence`).  In
algebraic geometry the sections with these zeros are locally the same as the perfect obstruction
theories (`isObstructionTheory_iff`). -/
def IsVirtualFundamentalClass (hd : 0 < d)
    (v : EquivariantHomology (StableMap.SmallModuli g 0 d)) : Prop :=
  ∀ {a b e : ℕ} (Γ : FixedGraph g d 0 a b e) (K : GraphObstructionChart hd Γ),
    Nonempty K.TangentSequence → K.HasConeClass (isOrbifoldAtlas_graphAtlas Γ) v

/-- In every chart the virtual fundamental class is the localised Euler class of the section. -/
theorem isVirtualFundamentalClass_iff (hd : 0 < d)
    {v : EquivariantHomology (StableMap.SmallModuli g 0 d)} :
    IsVirtualFundamentalClass hd v ↔ IsVirtualClass hd v.1 := by
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  have := StableMap.t2Space_stableMaps (g := g) (n := 0) hd
  have h1 (x) : v.1 (x * mapParameter hd) = LaurentPolynomial.T 1 * v.1 x :=
    (congrArg (fun y => v.1 (x * y)) (parameterClass_eq _)).symm.trans (v.2 x)
  refine ⟨fun h => ⟨h1, fun f => ?_⟩, fun h _ _ _ Γ K ⟨S⟩ => ?_⟩
  · obtain ⟨a, b, e, Γ, hf⟩ := exists_forall_mem_range_toSpace hd f
    exact ⟨a, b, e, Γ, hf _, (ObstructionChart.hasConeClass_iff_hasClass (v := v)).1
      (h Γ _ (nonempty_tangentSequence_residueObstructionChart hd Γ))⟩
  · exact ObstructionChart.hasConeClass_iff_hasClass.2
      (((isVirtualClass_iff_hasClass hd).1 h).2 Γ K S.isOfMaps)

/-- **There is exactly one virtual fundamental class.** -/
theorem existsUnique_isVirtualFundamentalClass (hd : 0 < d) :
    ∃! v : EquivariantHomology (StableMap.SmallModuli g 0 d), IsVirtualFundamentalClass hd v := by
  have := StableMap.continuousSMul (g := g) (n := 0) hd
  obtain ⟨c, hc, h⟩ := existsUnique_isVirtualClass (g := g) hd
  have h1 (x) : c (x * parameterClass _) = LaurentPolynomial.T 1 * c x :=
    (congrArg (fun y => c (x * y)) (parameterClass_eq _)).trans (hc.1 x)
  exact ⟨⟨c, h1⟩, (isVirtualFundamentalClass_iff hd).2 hc, fun v hv =>
    Subtype.ext (h _ ((isVirtualFundamentalClass_iff hd).1 hv))⟩

end GromovWitten.FixedMaps
