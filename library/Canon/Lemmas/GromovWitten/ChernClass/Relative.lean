/-
Relative cohomology along a map that is bijective on the spaces and on the subsets.
-/
import Canon.Lemmas.RelativeCohomology.Triple
import Canon.Lemmas.SingularCohomology.Basic

/-!
# Classes relative to a subset along a map

Let a map be bijective in the cohomology of the spaces and in that of a subset and its preimage.
Then every relative class of the source comes from the target.

## Main results

* `AlgebraicTopology.exists_relative_map_eq`.
-/

open Set

namespace AlgebraicTopology

variable {R : Type} [CommRing R] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Relative classes of the source come from the target** of a map that is bijective in the
cohomology of the spaces and of the subsets. -/
theorem exists_relative_map_eq (f : C(X, Y)) (S : Set Y) {n : ℕ}
    (h₁ : Function.Surjective (singularCohomologyB.map R R (n + 2) f))
    (h₂ : Function.Injective (singularCohomologyB.map R R (n + 2) (f.restrictPreimage S)))
    (h₃ : Function.Surjective (singularCohomologyB.map R R (n + 1) (f.restrictPreimage S)))
    (c : relativeCohomology R X R (f ⁻¹' S) (n + 2)) :
    ∃ c', relativeCohomology.map R R (n + 2) f (mapsTo_preimage f S) c' = c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  let i : C(↥S, Y) := (ContinuousMap.id Y).restrict S
  let j : C(↥(f ⁻¹' S), X) := (ContinuousMap.id X).restrict (f ⁻¹' S)
  have hi : Function.Injective i := restrict_id_injective S
  have hj : Function.Injective j := restrict_id_injective _
  have hij : ∀ {m : ℕ} (a : singularCochain Y R m),
      singularCochainMap R R m (f.restrictPreimage S) (singularCochainMap R R m i a) =
        singularCochainMap R R m j (singularCochainMap R R m f a) := fun a => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, ← singularCochainMap_comp,
      ← singularCochainMap_comp]
    rfl
  have hφj : singularCochainMap R R (n + 2) j φ.1 = 0 := φ.2.1
  -- a cocycle of the target
  obtain ⟨b, hb⟩ := h₁ (Submodule.Quotient.mk ⟨φ.1, φ.2.2⟩)
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_mk_iff, coe_singularCocycleMap] at hb
  obtain ⟨η, hη⟩ := mem_singularCoboundaries_succ_iff.1 hb
  -- it is a coboundary on the subset
  obtain ⟨θ, hθ⟩ : ∃ θ, singularCoboundary R _ R (n + 1) θ =
      singularCochainMap R R (n + 2) i u.1 := by
    have h0 : singularCohomologyB.map R R (n + 2) i (Submodule.Quotient.mk u) = 0 := by
      refine h₂ ?_
      rw [map_zero, singularCohomologyB.map_mk, singularCohomologyB.map_mk,
        singularCohomologyB.mk_eq_zero_iff, coe_singularCocycleMap, coe_singularCocycleMap, hij]
      refine mem_singularCoboundaries_succ_iff.2 ⟨singularCochainMap R R (n + 1) j η, ?_⟩
      rw [← singularCochainMap_singularCoboundary, hη, map_sub, hφj, sub_zero]
    rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
      coe_singularCocycleMap] at h0
    exact mem_singularCoboundaries_succ_iff.1 h0
  -- the difference of the two primitives comes from the subset
  have hκ : singularCochainMap R R (n + 1) j η - singularCochainMap R R (n + 1)
      (f.restrictPreimage S) θ ∈ singularCocyclesB R _ R (n + 1) := by
    change singularCoboundary R _ R (n + 1) _ = 0
    rw [map_sub, ← singularCochainMap_singularCoboundary, ← singularCochainMap_singularCoboundary,
      hη, hθ, hij, map_sub, hφj, sub_zero, sub_self]
  obtain ⟨b, hb'⟩ := h₃ (Submodule.Quotient.mk ⟨_, hκ⟩)
  obtain ⟨l, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_mk_iff, coe_singularCocycleMap] at hb'
  obtain ⟨μ, hμ⟩ := mem_singularCoboundaries_succ_iff.1 hb'
  have hl : singularCoboundary R _ R (n + 1) l.1 = 0 := l.2
  refine ⟨Submodule.Quotient.mk ⟨u.1 - singularCoboundary R Y R (n + 1)
    (singularCochainExtend R R (n + 1) i (θ + l.1)), ?_, ?_⟩, ?_⟩
  · change singularCochainMap R R (n + 2) i _ = 0
    rw [map_sub, singularCochainMap_singularCoboundary,
      singularCochainMap_singularCochainExtend _ _ hi, map_add, hθ, hl, add_zero, sub_self]
  · change singularCoboundary R Y R (n + 2) _ = 0
    rw [map_sub, singularCoboundary_sq_apply, sub_zero]
    exact u.2
  · rw [relativeCohomology.map_mk, relativeCohomology.mk_eq_mk_iff]
    refine mem_relativeCoboundaries_succ_iff.2 ⟨η - singularCochainMap R R (n + 1) f
      (singularCochainExtend R R (n + 1) i (θ + l.1)) +
        singularCoboundary R X R n (singularCochainExtend R R n j μ), ?_, ?_⟩
    · change singularCochainMap R R (n + 1) j _ = 0
      rw [map_add, map_sub, ← hij, singularCochainMap_singularCochainExtend _ _ hi,
        singularCochainMap_singularCoboundary, singularCochainMap_singularCochainExtend _ _ hj, hμ,
        map_add]
      dsimp only
      abel
    · rw [map_add, map_sub, hη, singularCoboundary_sq_apply, add_zero,
        ← singularCochainMap_singularCoboundary]
      change _ = singularCochainMap R R (n + 2) f (u.1 - _) - φ.1
      rw [map_sub]
      abel

end AlgebraicTopology
