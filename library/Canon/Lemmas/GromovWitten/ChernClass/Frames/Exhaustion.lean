/-
The compact subsets of the base of a complex vector bundle over an orbifold.
-/
import Canon.Lemmas.GromovWitten.ChernClass.Frames.Completion
import Canon.Lemmas.OpenCochains.CompactParts
import Canon.Lemmas.SingularCohomology.SphereTorusStep

/-!
# The compact subsets of the base of a vector bundle

Elements of the cohomology ring with complex coefficients on subspaces that contain every compact
set are the restrictions of one element, when they are compatible.  The compact subsets of the base
of a complex vector bundle are such subspaces, and so are the parts of the projective completion
over them.

## Main results

* `OpenCochains.IsExhaustion.ext_pullback`, `OpenCochains.IsExhaustion.exists_pullback_eq`:
  uniqueness and existence.
* `GromovWitten.isExhaustion_compacts`, `GromovWitten.isExhaustion_completion`: the subspaces.
-/

open Set Function Topology AlgebraicTopology ProjectiveCompletion TopologicalSpace

noncomputable section

namespace OpenCochains.IsExhaustion

variable {X : Type} [TopologicalSpace X] {I : Type*} {Y : I → Type} [∀ i, TopologicalSpace (Y i)]
  {e : ∀ i, C(Y i, X)} (h : IsExhaustion e)

include h

/-- An element of the cohomology ring is determined by its restrictions. -/
theorem ext_pullback {x y : ComplexCohomology X}
    (hxy : ∀ i, ComplexCohomology.pullback (e i) x = ComplexCohomology.pullback (e i) y) : x = y :=
  DFinsupp.ext fun n => h.ext_map_absolute (Module.Baer.of_divisible ℂ) fun i => by
    rw [← singularCohomologyRingMap_apply, ← singularCohomologyRingMap_apply]
    exact congrArg (· n) (hxy i)

/-- Compatible elements of one degree are the restrictions of one. -/
theorem exists_pullback_eq {n : ℕ} (a : ∀ i, ComplexCohomology (Y i))
    (ha : ∀ i, ∃ b, a i = ComplexCohomology.of n b)
    (hk : ∀ i j (k : C(Y i, Y j)), (e j).comp k = e i → ComplexCohomology.pullback k (a j) = a i) :
    ∃ b, ∀ i, ComplexCohomology.pullback (e i) (ComplexCohomology.of n b) = a i := by
  choose b hb using ha
  obtain ⟨x, hx⟩ := h.exists_map_eq_absolute (Module.Baer.of_divisible ℂ) b fun i j k hkj => by
    have h1 := hk i j k hkj
    rw [hb, hb] at h1
    exact DirectSum.of_injective n ((singularCohomologyRingMap_of ..).symm.trans h1)
  exact ⟨x, fun i => (singularCohomologyRingMap_of ..).trans (by rw [hx, hb]; rfl)⟩

end OpenCochains.IsExhaustion

namespace GromovWitten

variable {V B : Type} [TopologicalSpace V] [TopologicalSpace B] [MulAction ℂ V] {p : C(V, B)}

/-- The inclusion of a compact subset. -/
def compactsMap (K : Compacts B) : C(K, B) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- The compact subsets of a space contain every compact set. -/
theorem isExhaustion_compacts [T2Space B] :
    OpenCochains.IsExhaustion (compactsMap : ∀ K : Compacts B, C(K, B)) where
  isEmbedding _ := .subtypeVal
  directed K L := ⟨K ⊔ L, range_subset_iff.2 fun x => ⟨⟨x, Or.inl x.2⟩, rfl⟩,
    range_subset_iff.2 fun x => ⟨⟨x, Or.inr x.2⟩, rfl⟩⟩
  exists_subset C hC := ⟨⟨C, hC⟩, Subtype.range_coe.symm.subset⟩

variable (hp : ∀ (a : ℂ) x, p (a • x) = p x)

/-- The projective completions over the compact subsets contain every compact set. -/
theorem isExhaustion_completion [T2Space B] [ContinuousSMul ℂ V] : OpenCochains.IsExhaustion
    fun K : Compacts B => (Pullback.isBundleMap_map hp (compactsMap K)).completionMap where
  isEmbedding K := Pullback.isEmbedding_completionMap hp .subtypeVal
  directed K L := by
    have h (K : Compacts B) {L : Compacts B} (hKL : (K : Set B) ⊆ L) :
        range (Pullback.isBundleMap_map hp (compactsMap K)).completionMap ⊆
          range (Pullback.isBundleMap_map hp (compactsMap L)).completionMap := by
      rintro ⟨q⟩ hq
      obtain ⟨b, hb⟩ := (Pullback.mem_range_completionMap hp).1 hq
      exact (Pullback.mem_range_completionMap hp).2 ⟨⟨b, hKL b.2⟩, hb⟩
    exact ⟨K ⊔ L, h K subset_union_left, h L subset_union_right⟩
  exists_subset C hC := by
    obtain ⟨π, hπ⟩ := FurtherNotions.ChernClass.exists_completionProj hp
    refine ⟨⟨π '' C, hC.image π.continuous⟩, ?_⟩
    rintro ⟨q⟩ hq
    exact (Pullback.mem_range_completionMap hp).2 ⟨⟨p q.1.1, _, hq, hπ _ _ _⟩, rfl⟩

end GromovWitten
