/-
The number of zeros of a map on a chain of a larger space is well defined.
-/
import Canon.Lemmas.Links2.SingularHomology.ChainExcision
import Canon.Lemmas.Links2.SingularHomology.LocalDegree

/-!
# The number of zeros on a chain

Let `f` be a map to `ℝⁿ` on an open subset `U` of `X` whose set `F` of zeros is closed in `X`.

## Main results

* `Published2.SingularHomology.existsUnique_localDegree_map`: all relative cycles of `(U, U ∖ F)`
  homologous to a given relative cycle of `(X, X ∖ F)` have images under `f` of the same local
  degree at zero, and there are such cycles.
-/

open CategoryTheory AlgebraicTopology Set TopologicalSpace

noncomputable section

namespace Published2.SingularHomology

variable {X : Type} [TopologicalSpace X] {U : Opens X} {n : ℕ}

/-- The set of zeros of a map on an open subset `U` of `X`, as a subset of `X`. -/
def zeros (f : C(U, EuclideanSpace ℝ (Fin n))) : Set X :=
  (↑) '' (f ⁻¹' {0})

/-- A point of `U` is a zero of `f` when it lies in the set of zeros. -/
theorem coe_mem_zeros_iff {f : C(U, EuclideanSpace ℝ (Fin n))} {x : U} :
    (x : X) ∈ zeros f ↔ f x = 0 :=
  Subtype.val_injective.mem_set_image

/-- The inclusion of `U` in `X`. -/
abbrev inclusion (U : Opens X) : C(U, X) :=
  ⟨(↑), continuous_subtype_val⟩

/-- The inclusion of `U` sends the complement of the zeros to the complement of the zeros. -/
theorem mapsTo_inclusion (f : C(U, EuclideanSpace ℝ (Fin n))) :
    MapsTo (inclusion U) (f ⁻¹' {0})ᶜ (zeros f)ᶜ :=
  fun _ hx h => hx (coe_mem_zeros_iff.1 h)

/-- The map sends the complement of its zeros to the complement of zero. -/
theorem mapsTo_compl_zero (f : C(U, EuclideanSpace ℝ (Fin n))) :
    MapsTo f (f ⁻¹' {0})ᶜ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin n))) :=
  fun _ hx => hx

/-- The local degree is the same for relative cycles which differ by a relative boundary. -/
theorem localDegree_eq_of_sub_mem {a : EuclideanSpace ℝ (Fin n)}
    {z w : relativeCycles ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n}
    (h : z.1 - w.1 ∈ relativeBoundaries ℤ ({a}ᶜ : Set (EuclideanSpace ℝ (Fin n))) n) :
    localDegree a z = localDegree a w := by
  refine localDegree_eq_iff.2 ?_
  have hw := localDegree_eq_iff.1 (Eq.refl (localDegree a w))
  have := Submodule.add_mem _ h hw
  rwa [sub_add_sub_cancel] at this

/-- There is exactly one integer which is the local degree at zero of the image of a relative cycle
of `(U, U ∖ F)` that is homologous to a given relative cycle of `(X, X ∖ F)`, where `F` is the set
of zeros. -/
theorem existsUnique_localDegree_map (f : C(U, EuclideanSpace ℝ (Fin n)))
    (hf : IsClosed (zeros f)) (z : relativeCycles ℤ (zeros f)ᶜ n) :
    ∃! d : ℤ, ∃ w : relativeCycles ℤ (f ⁻¹' {0})ᶜ n,
      z.1 - (mapRelativeCycles ℤ (inclusion U) (mapsTo_inclusion f) n w).1 ∈
        relativeBoundaries ℤ (zeros f)ᶜ n ∧
      localDegree 0 (mapRelativeCycles ℤ f (mapsTo_compl_zero f) n w) = d := by
  have hi : Topology.IsOpenEmbedding (inclusion U) := U.isOpen.isOpenEmbedding_subtypeVal
  have hFi : zeros f ⊆ range (inclusion U) := by
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  have hB : (f ⁻¹' {0})ᶜ = (inclusion U ⁻¹' zeros f)ᶜ :=
    congrArg compl (preimage_image_eq _ Subtype.val_injective).symm
  obtain ⟨w, hw⟩ :=
    exists_sub_map_mem_relativeBoundaries hi hf hFi hB (mapsTo_inclusion f) z
  refine ⟨_, ⟨w, hw, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  refine localDegree_eq_of_sub_mem ?_
  have h : (mapRelativeCycles ℤ (inclusion U) (mapsTo_inclusion f) n (v - w)).1 ∈
      relativeBoundaries ℤ (zeros f)ᶜ n := by
    rw [map_sub, Submodule.coe_sub, ← sub_sub_sub_cancel_left _ _ z.1]
    exact Submodule.sub_mem _ hw hv
  rw [← Submodule.coe_sub, ← map_sub]
  exact map_mem_relativeBoundaries f (mapsTo_compl_zero f)
    (mem_relativeBoundaries_of_map_mem hi hf hFi hB (mapsTo_inclusion f) h)

end Published2.SingularHomology

end
