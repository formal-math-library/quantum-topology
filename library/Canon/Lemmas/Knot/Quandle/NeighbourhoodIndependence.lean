/-
The fundamental quandle does not depend on the neighbourhood or the base point.
-/
import Canon.Lemmas.FundamentalGroup.TorusFibredMap
import Canon.Lemmas.Knot.OpenTubeTransition
import Canon.Lemmas.Knot.PeripheralHomology
import Canon.Lemmas.Knot.Quandle.PeripheralAugmentation
import Canon.Lemmas.Quandle.AugmentedQuandle

/-!
# Independence of the neighbourhood and the base point

Two oriented neighbourhoods of one oriented knot give, after a change of base point, one meridian
and one peripheral subgroup of the knot group; so, by the augmentation of the fundamental quandle,
their quandles are isomorphic whatever the base points. A homeomorphism of the sphere that carries
a neighbourhood to a neighbourhood gives an isomorphism as well.

## Main results

* `Knot.IsOrientedNeighbourhood.exists_path_peripheral_of_same_knot`
* `Knot.IsOrientedNeighbourhood.exists_mulEquiv_peripheral_of_same_knot`
* `Knot.IsOrientedNeighbourhood.isIsomorphic_of_same_knot`
* `Knot.IsOrientedNeighbourhood.isIsomorphic_of_homeomorph`
-/

open Metric Set Topology
open scoped Quandles

noncomputable section

namespace Knot.IsOrientedNeighbourhood

variable {k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {ν ν' : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- An isomorphism of the knot groups that carries meridian to meridian and peripheral subgroup
onto peripheral subgroup gives an isomorphism of the fundamental quandles. -/
theorem isIsomorphic_of_peripheralEquiv (h : IsOrientedNeighbourhood k ν)
    (h' : IsOrientedNeighbourhood k' ν') (p : neighbourhoodExterior ν)
    (p' : neighbourhoodExterior ν')
    (φ : FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1)) ≃*
      FundamentalGroup ↥(range k')ᶜ (h'.isTube.boundaryTorus (1, 1)))
    (hμ : φ (h.isTube.meridian (1, 1)) = h'.isTube.meridian (1, 1))
    (hP : (FundamentalGroup.map h.isTube.boundaryTorus (1, 1)).range.map φ.toMonoidHom =
      (FundamentalGroup.map h'.isTube.boundaryTorus (1, 1)).range) :
    Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p') := by
  obtain ⟨act, c, x, _, hact, heq, hc, hstab⟩ := h.exists_augmentation p
  obtain ⟨act', c', x', _, hact', heq', hc', hstab'⟩ := h'.exists_augmentation p'
  obtain ⟨f, hf⟩ := Quandle.exists_equiv_of_mulEquiv hact heq hact' heq' φ
    (q₀ := x) (q₁ := x') (by rw [hc, hμ, hc']) fun g => by
      rw [hstab, hstab', ← hP]
      exact (Subgroup.mem_map_iff_mem (f := φ.toMonoidHom) φ.injective).symm
  exact ⟨⟨f, fun {a b} => hf a b⟩⟩

/-- Two oriented neighbourhoods of one oriented knot have, carried along a path of the complement,
the same meridian and the same peripheral subgroup. -/
theorem exists_path_peripheral_of_same_knot (h : IsOrientedNeighbourhood k ν)
    (h' : IsOrientedNeighbourhood k ν') :
    ∃ δ : Path (h.isTube.boundaryTorus (1, 1)) (h'.isTube.boundaryTorus (1, 1)),
      FundamentalGroup.fundamentalGroupMulEquivOfPath δ (h.isTube.meridian (1, 1)) =
        h'.isTube.meridian (1, 1) ∧
      (FundamentalGroup.map h.isTube.boundaryTorus (1, 1)).range.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).toMonoidHom =
        (FundamentalGroup.map h'.isTube.boundaryTorus (1, 1)).range := by
  have hK : ∀ {μ : Circle × ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1},
      IsOrientedNeighbourhood k μ → μ '' {q | q.2 = 0} = range k := fun {μ} hμ => by
    ext x
    constructor
    · rintro ⟨⟨z, w⟩, hw, rfl⟩
      obtain rfl : w = 0 := hw
      exact ⟨z, (hμ.core z).symm⟩
    · rintro ⟨z, rfl⟩
      exact ⟨(z, 0), rfl, hμ.core z⟩
  have hν := h.isOpenEmbedding
  have hν' := h'.isOpenEmbedding
  obtain ⟨G, ε, hε, hGc, hG, hG0, hGne⟩ :=
    OpenTube.exists_transition hν hν' fun z => (h.core z).trans (h'.core z).symm
  obtain ⟨D, hD, Φ, hΦ, hfst, hdeg, hhom⟩ := OpenTube.exists_fibred_homotopic hν hν' (hK h) (hK h')
    (half_pos hε) (half_lt_self hε) hGc hG hG0 hGne h.isTube.boundaryTorus h'.isTube.boundaryTorus
    (fun _ => rfl) (fun _ => rfl)
  have hsign := OpenTube.degree_transition_ne_neg_one hν hν' h.preservesOrientation
    h'.preservesOrientation (half_pos hε) (half_lt_self hε) hGc hG hG0 hGne D hD
  have hy : (h.isTube.boundaryTorus.comp Φ) (1, 1) = h.isTube.boundaryTorus (1, 1) :=
    congrArg h.isTube.boundaryTorus hΦ
  obtain ⟨δ, hδ⟩ := FundamentalGroup.exists_map_eq_of_homotopic hhom hy
  let φ := FundamentalGroup.fundamentalGroupMulEquivOfPath δ
  have key : ∀ x, FundamentalGroup.map h'.isTube.boundaryTorus (1, 1) x =
      φ (FundamentalGroup.map h.isTube.boundaryTorus (1, 1)
        (FundamentalGroup.mapOfEq Φ hΦ x)) := fun x => by
    rw [hδ, ← FundamentalGroup.mapOfEq_comp Φ h.isTube.boundaryTorus hΦ rfl hy,
      MonoidHom.comp_apply, FundamentalGroup.mapOfEq_rfl_apply]
  have hm : FundamentalGroup.mapOfEq Φ hΦ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop (1, 1)))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (torusMeridianLoop (1, 1))) ^
        Circle.degree D :=
    FundamentalGroup.mapOfEq_fibred_meridian hΦ hfst hdeg _ fun t => by
      simp [torusMeridianLoop]
  have hμn : h'.isTube.meridian (1, 1) = φ (h.isTube.meridian (1, 1)) ^ Circle.degree D := by
    rw [IsTube.meridian, key, hm, map_zpow, map_zpow]
    rfl
  -- both meridians generate the infinite cyclic first homology of the complement
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hunit : Circle.degree D = 1 ∨ Circle.degree D = -1 := by
    obtain ⟨j, hj⟩ : Abelianization.of (φ (h.isTube.meridian (1, 1))) ∈
        Subgroup.zpowers (Abelianization.of (h'.isTube.meridian (1, 1))) := by
      rw [h'.isTube.zpowers_abelianization_meridian (1, 1)]
      exact Subgroup.mem_top _
    change Abelianization.of (h'.isTube.meridian (1, 1)) ^ j = _ at hj
    have hn := congrArg Abelianization.of hμn
    rw [map_zpow, ← hj, ← zpow_mul] at hn
    exact Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ j).trans
      (h'.isTube.zpow_abelianization_meridian_injective (1, 1)
        (hn.symm.trans (zpow_one _).symm)))
  have hone : Circle.degree D = 1 := hunit.resolve_right hsign
  refine ⟨δ, by rw [hμn, hone, zpow_one], le_antisymm ?_ ?_⟩
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    obtain ⟨y, rfl⟩ := FundamentalGroup.surjective_mapOfEq_fibred hΦ hfst hdeg hunit x
    exact ⟨y, key y⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨FundamentalGroup.mapOfEq Φ hΦ x, rfl⟩, (key x).symm⟩

/-- Two oriented neighbourhoods of one oriented knot have, after a change of base point, the same
meridian and the same peripheral subgroup. -/
theorem exists_mulEquiv_peripheral_of_same_knot (h : IsOrientedNeighbourhood k ν)
    (h' : IsOrientedNeighbourhood k ν') :
    ∃ φ : FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1)) ≃*
        FundamentalGroup ↥(range k)ᶜ (h'.isTube.boundaryTorus (1, 1)),
      φ (h.isTube.meridian (1, 1)) = h'.isTube.meridian (1, 1) ∧
      (FundamentalGroup.map h.isTube.boundaryTorus (1, 1)).range.map φ.toMonoidHom =
        (FundamentalGroup.map h'.isTube.boundaryTorus (1, 1)).range :=
  let ⟨_, h1, h2⟩ := h.exists_path_peripheral_of_same_knot h'
  ⟨_, h1, h2⟩

/-- The fundamental quandles of any two oriented neighbourhoods of one oriented knot, at any base
points, are isomorphic. -/
theorem isIsomorphic_of_same_knot (h : IsOrientedNeighbourhood k ν)
    (h' : IsOrientedNeighbourhood k ν') (p : neighbourhoodExterior ν)
    (p' : neighbourhoodExterior ν') :
    Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p') := by
  obtain ⟨φ, hμ, hP⟩ := h.exists_mulEquiv_peripheral_of_same_knot h'
  exact h.isIsomorphic_of_peripheralEquiv h' p p' φ hμ hP

/-- A homeomorphism of the sphere that carries an oriented neighbourhood to an oriented
neighbourhood gives an isomorphism of the fundamental quandles. -/
theorem isIsomorphic_of_homeomorph
    (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (h : IsOrientedNeighbourhood k ν) (h' : IsOrientedNeighbourhood k' (g ∘ ν))
    (p : neighbourhoodExterior ν) (p' : neighbourhoodExterior (g ∘ ν)) :
    Quandle.IsIsomorphic (FundamentalQuandle h p) (FundamentalQuandle h' p') := by
  have hk : ∀ z, k' z = g (k z) := fun z => by rw [← h.core z]; exact (h'.core z).symm
  have hmem : ∀ x, x ∈ (range k)ᶜ ↔ g x ∈ (range k')ᶜ := fun x => by
    simp [hk, g.injective.eq_iff]
  let E : ↥(range k)ᶜ ≃ₜ ↥(range k')ᶜ := g.subtype hmem
  let φ : FundamentalGroup ↥(range k)ᶜ (h.isTube.boundaryTorus (1, 1)) ≃*
      FundamentalGroup ↥(range k')ᶜ (h'.isTube.boundaryTorus (1, 1)) :=
    MulEquiv.ofBijective (FundamentalGroup.map (E : C(↥(range k)ᶜ, ↥(range k')ᶜ))
      (h.isTube.boundaryTorus (1, 1)))
      (FundamentalGroup.map_homeomorph_bijective E _)
  have key : ∀ x, φ (FundamentalGroup.map h.isTube.boundaryTorus (1, 1) x) =
      FundamentalGroup.map h'.isTube.boundaryTorus (1, 1) x := fun x => by
    obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath x)
    rfl
  refine h.isIsomorphic_of_peripheralEquiv h' p p' φ (key _) (le_antisymm ?_ ?_)
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨x, (key x).symm⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨_, ⟨x, rfl⟩, key x⟩

end Knot.IsOrientedNeighbourhood

end
