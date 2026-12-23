/-
The Thom isomorphism of the trivial line bundle in every degree.
-/
import Canon.Lemmas.RelativeCohomology.LineCrossProduct
import Canon.Lemmas.RelativeCohomology.ThomMap

/-!
# The Thom isomorphism of the trivial line bundle in every degree

In the chart `E ≅ B × ℝ` of the trivial line bundle the map `x ↦ π^* x ∪ u`, for the step class
`u` of the fibre coordinate, is the cross product with the step class of the line.  That cross
product is bijective, so the map is bijective in every degree and over every base.

## Main results

* `FoundationalLemmas.Thom.modTwoCupMap_trivialLineClass_eq`
* `FoundationalLemmas.Thom.bijective_modTwoCupMap_trivialLineClass`
* `FoundationalLemmas.Thom.bijective_of_isModTwoThomMap_trivialLine`
-/

open AlgebraicTopology AlgebraicTopology.relativeCohomology Bundle

namespace FoundationalLemmas.Thom

variable (B : Type) [TopologicalSpace B]

/-- The chart maps the deleted space into the union of the preimage of `∅` and the points off the
height `0`. -/
theorem mapsTo_trivialLineChart_union :
    Set.MapsTo (trivialLineChart B) (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)))
      (Prod.fst ⁻¹' (∅ : Set B) ∪ Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) :=
  fun _ hp => Or.inr (mapsTo_trivialLineChart B hp)

/-- In the chart `x ↦ π^* x ∪ u` is the cross product with the step class of the line. -/
theorem modTwoCupMap_trivialLineClass_eq (k : ℕ)
    (x : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k) :
    modTwoCupMap (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) (trivialLineClass B (ZMod 2)) k x =
      map (ZMod 2) (ZMod 2) (k + 1) (trivialLineChart B) (mapsTo_trivialLineChart_union B)
        (crossProduct (ZMod 2) (isOpen_preimage_fst_of_isOpen isOpen_empty ({0}ᶜ : Set ℝ))
          (isOpen_preimage_snd_of_isOpen (∅ : Set B) (B := ({0}ᶜ : Set ℝ)) isOpen_compl_singleton)
          x (stepClass (ZMod 2) continuous_id id_ne_zero_of_mem_compl_zero)) := by
  have hS : Set.MapsTo (trivialLineChart B)
      (∅ : Set (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)))) (Prod.fst ⁻¹' (∅ : Set B)) :=
    Set.mapsTo_empty _ _
  have hT : Set.MapsTo (trivialLineChart B) (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)))
      (Prod.snd ⁻¹' ({0}ᶜ : Set ℝ)) := mapsTo_trivialLineChart B
  have hA := isOpen_preimage_fst_of_isOpen (X := B) (Y := ℝ) isOpen_empty ({0}ᶜ : Set ℝ)
  have hB := isOpen_preimage_snd_of_isOpen (Y := ℝ) (∅ : Set B) (B := ({0}ᶜ : Set ℝ))
    isOpen_compl_singleton
  set E := TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
  set D := deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
  have hx : map (ZMod 2) (ZMod 2) k (trivialLineChart B) hS
      (map (ZMod 2) (ZMod 2) k ⟨Prod.fst, continuous_fst⟩ (Set.mapsTo_preimage Prod.fst ∅) x) =
      map (ZMod 2) (ZMod 2) k (projection (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)))
        (Set.mapsTo_empty _ _) x :=
    map_map (ZMod 2) (ZMod 2) k _ _ _ _ x (Set.mapsTo_empty _ _)
  have hu : map (ZMod 2) (ZMod 2) 1 (trivialLineChart B) hT
      (map (ZMod 2) (ZMod 2) 1 ⟨Prod.snd, continuous_snd⟩
        (Set.mapsTo_preimage Prod.snd ({0}ᶜ : Set ℝ))
        (stepClass (ZMod 2) continuous_id id_ne_zero_of_mem_compl_zero)) =
      trivialLineClass B (ZMod 2) :=
    (congrArg (map (ZMod 2) (ZMod 2) 1 (trivialLineChart B) hT)
      (map_stepClass (ZMod 2) ⟨Prod.snd, continuous_snd⟩
        (Set.mapsTo_preimage Prod.snd ({0}ᶜ : Set ℝ)) continuous_id id_ne_zero_of_mem_compl_zero
        continuous_snd (fun _ hp => hp))).trans (map_trivialLineChart_stepClass B (ZMod 2))
  rw [crossProduct_apply]
  change map (ZMod 2) (ZMod 2) (k + 1) (ContinuousMap.id E) (mapsTo_id_union_right ∅ D)
    (triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) (isOpen_preimage_val_empty_union_left _)
      (isOpen_preimage_val_empty_union_right _)
      (map (ZMod 2) (ZMod 2) k (projection (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)))
        (Set.mapsTo_empty _ _) x) (trivialLineClass B (ZMod 2))) = _
  rw [← hx, ← hu, ← map_triadCupProduct (LinearMap.mul (ZMod 2) (ZMod 2)) hA hB
    (isOpen_preimage_val_empty_union_left _) (isOpen_preimage_val_empty_union_right _)
    (trivialLineChart B) hS hT,
    map_map (ZMod 2) (ZMod 2) (k + 1) _ (ContinuousMap.id E) _ (mapsTo_id_union_right ∅ D) _
      (fun _ hp => mapsTo_trivialLineChart_union B hp)]
  rfl

/-- **The map `x ↦ π^* x ∪ u` of the trivial line bundle is bijective**, in every degree and over
every base, for the step class `u` of the fibre coordinate. -/
theorem bijective_modTwoCupMap_trivialLineClass (k : ℕ) :
    Function.Bijective (modTwoCupMap (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
      (trivialLineClass B (ZMod 2)) k) := by
  have h : ⇑(modTwoCupMap (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))
      (trivialLineClass B (ZMod 2)) k) =
      map (ZMod 2) (ZMod 2) (k + 1) (trivialLineChart B) (mapsTo_trivialLineChart_union B) ∘
        fun x => crossProduct (ZMod 2) (isOpen_preimage_fst_of_isOpen isOpen_empty ({0}ᶜ : Set ℝ))
          (isOpen_preimage_snd_of_isOpen (∅ : Set B) (B := ({0}ᶜ : Set ℝ)) isOpen_compl_singleton)
          x (stepClass (ZMod 2) continuous_id id_ne_zero_of_mem_compl_zero) :=
    funext (modTwoCupMap_trivialLineClass_eq B k)
  rw [h]
  refine Function.Bijective.comp ?_
    (bijective_crossProduct_stepClass (ZMod 2) isOpen_empty k)
  exact bijective_map_of_inverse (ZMod 2) (ZMod 2) (k + 1) (trivialLineChart B)
    (trivialLineChartSymm B) _
    (fun q hq => mapsTo_trivialLineChartSymm B (hq.resolve_left fun h => h.elim))
    (trivialLineChartSymm_comp B) (trivialLineChart_comp B)

/-- **The Thom isomorphism of the trivial line bundle is bijective** in every degree, over every
base with exactly one fundamental cohomology class. -/
theorem bijective_of_isModTwoThomMap_trivialLine {k : ℕ}
    {φ : relativeCohomology (ZMod 2) B (ZMod 2) ∅ k →ₗ[ZMod 2]
      relativeCohomology (ZMod 2) (TotalSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (ZMod 2)
        (deletedSpace (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ))) (k + 1)}
    (h : IsModTwoThomMap 1 (Fin 1 → ℝ) (Trivial B (Fin 1 → ℝ)) k φ) : Function.Bijective φ := by
  obtain ⟨-, -, u, -, huniq, rfl⟩ := h
  rw [← huniq _ (isModTwoFundamentalClass_trivialLineClass B)]
  exact bijective_modTwoCupMap_trivialLineClass B k

end FoundationalLemmas.Thom
