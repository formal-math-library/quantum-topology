import Canon.Lemmas.HigherFusion.Ribbon.Bun.TotalBundle
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.TotalIsomorphisms

/-!
# Isomorphisms of the total spaces of resolved bundles

The isomorphisms of a chain of resolved bundles give smooth maps of the total spaces.

## Main definitions

* `HigherFusion.WalledBundle.Chain.placeMap`: the maps of the total spaces.

## Main results

* `HigherFusion.WalledBundle.Chain.isSmoothMap_placeMap`
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace HigherFusion.WalledBundle.Chain

variable {P : ParameterSpace} {n q : ℕ} (c : Chain P q n) (a b d : Fin (q + 1))

open Classical in
/-- The maps of the total spaces given by the isomorphisms of a chain of resolved bundles. -/
def placeMap (x : P.Places n) : Place :=
  if h : ∃ z : (c.bundle a).TotalSpace, toPlaces z = x then
    ⟨((c.bundle b).unzip h.choose.1).dim, c.iso a b h.choose.1 h.choose.2.1⟩ else default

/-- The place of the image of a point of the total space. -/
theorem placeMap_toPlaces (z : (c.bundle a).TotalSpace) :
    ((toPlaces z).1, c.placeMap a b (toPlaces z)) = toPlaces (totalMap (c.isSmoothMap a b) z) := by
  have h : ∃ z', toPlaces z' = toPlaces z := ⟨z, rfl⟩
  refine Prod.ext rfl ((dif_pos h).trans ?_)
  exact congrArg (fun z => (⟨((c.bundle b).unzip z.1).dim, c.iso a b z.1 z.2.1⟩ : Place))
    (toPlaces_injective h.choose_spec)

/-- The isomorphisms of resolved bundles give smooth maps of the total spaces. -/
theorem isSmoothMap_placeMap :
    (c.bundle a).smoothSpace.IsSmoothMap (c.bundle b).smoothSpace (c.placeMap a b) where
  eq_default _ h := dif_neg h
  mapsTo := by
    rintro _ ⟨z, rfl⟩
    exact ⟨_, (c.placeMap_toPlaces a b z).symm⟩
  mapsTo_wall := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, (c.isSmoothMap a b z.1).mapsTo_wall _ hz (mem_overCube z.2.2.1),
      (c.placeMap_toPlaces a b z).symm⟩
  map_mem j k e he v hv := by
    obtain ⟨F, U, hU, hF, h⟩ := he v hv
    refine ⟨fun w => c.iso a b j (F w, e.base w), U ∩ e.domain,
      inter_mem hU self_mem_nhdsWithin, ?_, fun w hw => ?_⟩
    · exact ParameterSpace.contDiffOn_of_contDiffOn (c.isSmoothMap a b j).contDiffOn
        (hF.mono inter_subset_left) (e.contDiffOn.mono inter_subset_right) fun w hw =>
          ⟨(h w hw.1).1, (e.base w).2⟩
    · obtain ⟨h₁, h₂⟩ := h w hw.1
      refine ⟨(c.isSmoothMap a b j).mapsTo _ h₁ (e.base w).2, ?_⟩
      have h₃ := totalMap_toTotal (c.isSmoothMap a b) (c.link a b) ⟨_, h₁⟩
      refine (congrArg toPlaces h₃.symm).trans ((c.placeMap_toPlaces a b _).symm.trans ?_)
      exact congrArg (fun x => (x.1, c.placeMap a b x)) h₂

/-- The map of the total spaces given by the isomorphism of a resolved bundle with itself. -/
theorem placeMap_refl {x : P.Places n} (hx : x ∈ (c.bundle a).smoothSpace.space) :
    c.placeMap a a x = x.2 := by
  obtain ⟨z, rfl⟩ := hx
  refine (Prod.mk.inj (c.placeMap_toPlaces a a z)).2.trans ?_
  exact congrArg (Sigma.mk _) (c.refl a z.1 z.2 z.2.2.1)

/-- The maps of the total spaces given by the isomorphisms of a chain compose. -/
theorem placeMap_trans {x : P.Places n} (hx : x ∈ (c.bundle a).smoothSpace.space) :
    c.placeMap b d (x.1, c.placeMap a b x) = c.placeMap a d x := by
  obtain ⟨z, rfl⟩ := hx
  rw [placeMap_toPlaces]
  refine (Prod.mk.inj (c.placeMap_toPlaces b d _)).2.trans (Eq.trans ?_
    (Prod.mk.inj (c.placeMap_toPlaces a d z)).2.symm)
  exact congrArg (Sigma.mk _) (c.trans a b d z.1 z.2 z.2.2.1)

end HigherFusion.WalledBundle.Chain

end
