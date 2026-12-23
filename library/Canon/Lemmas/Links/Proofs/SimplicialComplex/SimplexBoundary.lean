import Canon.Lemmas.SimplicialComplex.Flip
import Canon.Topology.PiecewiseLinear.CombinatorialManifold.Basic

/-!
# The boundary of a simplex, abstract and geometric

The boundary of a simplex occurs in two forms. `PreAbstractSimplicialComplex.simplexBoundaryB u` is
the abstract complex of the nonempty proper subsets of a finite set `u`.
`Geometry.SimplicialComplex.stdSimplexBoundary n` is the geometric complex of the proper faces of
the standard `n`-simplex in `Fin (n + 1) →₀ ℝ`. The second is the first for the set of the `n + 1`
basis vectors, and for every set `u` with `n + 1` elements a bijection of `u` with the basis vectors
is an isomorphism of the two complexes.

## Main results

* `Published.Links.SimplexBoundary.toPreAbstractSimplicialComplex_stdSimplexBoundary`: the abstract
  complex underlying the boundary of the standard simplex is the boundary of the simplex on the
  basis vectors.
* `Published.Links.SimplexBoundary.simplexBoundaryB_map_eq`: a bijection of `u` with the basis
  vectors carries the one complex to the other.
* `Published.Links.SimplexBoundary.faceEquiv`: the resulting isomorphism of the ordered sets of
  faces.
* `Published.Links.SimplexBoundary.simplexBoundaryB_empty`: the only case left out, that of the
  empty set of vertices, has no faces.
-/

noncomputable section

open Finset PreAbstractSimplicialComplex
open Geometry.SimplicialComplex (stdSimplexBoundary)

namespace Published.Links.SimplexBoundary

variable {V W : Type*} {n : ℕ}

/-- The vertices of the standard `n`-simplex: the `n + 1` basis vectors. -/
def basisVectors (n : ℕ) : Finset (Fin (n + 1) →₀ ℝ) :=
  univ.image fun i => Finsupp.single i 1

/-- There are `n + 1` basis vectors. -/
theorem card_basisVectors (n : ℕ) : (basisVectors n).card = n + 1 := by
  rw [basisVectors, card_image_of_injective _ (Finsupp.single_left_injective one_ne_zero),
    card_univ, Fintype.card_fin]

/-- A relabelling of the vertices that is injective on `u` carries the boundary of the simplex on
`u` to the boundary of the simplex on the image of `u`. -/
theorem simplexBoundaryB_map [DecidableEq W] (u : Finset V) {f : V → W} (hf : Set.InjOn f u) :
    (simplexBoundaryB u).map f = simplexBoundaryB (u.image f) := by
  ext t
  constructor
  · rintro ⟨s, ⟨hs, hsu⟩, rfl⟩
    refine ⟨hs.image f, (image_subset_image hsu.1).ssubset_of_ne fun h => hsu.ne ?_⟩
    refine eq_of_subset_of_card_le hsu.1 (le_of_eq ?_)
    rw [← card_image_of_injOn hf, ← h, card_image_of_injOn (hf.mono hsu.1)]
  · rintro ⟨ht, htu⟩
    obtain ⟨s, hs, rfl⟩ := subset_image_iff.1 htu.1
    exact ⟨s, ⟨image_nonempty.1 ht, (coe_subset.1 hs).ssubset_of_ne fun h => htu.ne (h ▸ rfl)⟩, rfl⟩

/-- **The boundary of the standard simplex.** The abstract complex that underlies
`Geometry.SimplicialComplex.stdSimplexBoundary n` is the complex
`PreAbstractSimplicialComplex.simplexBoundaryB` of the nonempty proper subsets of the set of the
`n + 1` basis vectors. -/
theorem toPreAbstractSimplicialComplex_stdSimplexBoundary (n : ℕ) :
    (stdSimplexBoundary n).toPreAbstractSimplicialComplex = simplexBoundaryB (basisVectors n) := by
  rw [basisVectors, ← simplexBoundaryB_map univ (Finsupp.single_left_injective one_ne_zero).injOn]
  ext t
  exact exists_congr fun s => and_congr_left fun _ => and_congr_right fun _ => ssubset_univ_iff.symm

/-- **The boundary of a simplex, abstract and geometric.** Let `f` map the set `u` bijectively to
the `n + 1` basis vectors. Then `f` carries the abstract complex
`PreAbstractSimplicialComplex.simplexBoundaryB u` to the geometric complex
`Geometry.SimplicialComplex.stdSimplexBoundary n`. -/
theorem simplexBoundaryB_map_eq (u : Finset V) {f : V → Fin (n + 1) →₀ ℝ}
    (hf : Set.BijOn f u (basisVectors n)) :
    (simplexBoundaryB u).map f = (stdSimplexBoundary n).toPreAbstractSimplicialComplex := by
  rw [toPreAbstractSimplicialComplex_stdSimplexBoundary, simplexBoundaryB_map u hf.injOn]
  congr 1
  exact coe_injective (by rw [coe_image, hf.image_eq])

/-- Every set with `n + 1` elements has a bijection to the `n + 1` basis vectors. -/
theorem exists_bijOn_basisVectors (u : Finset V) (hu : u.card = n + 1) :
    ∃ f : V → Fin (n + 1) →₀ ℝ, Set.BijOn f u (basisVectors n) :=
  u.finite_toSet.exists_bijOn_of_encard_eq (by simp [hu, card_basisVectors])

/-- A bijection of `u` with the basis vectors gives an isomorphism of the ordered set of faces of
`PreAbstractSimplicialComplex.simplexBoundaryB u` with that of
`Geometry.SimplicialComplex.stdSimplexBoundary n`, which sends a face to its image. -/
def faceEquiv (u : Finset V) {f : V → Fin (n + 1) →₀ ℝ} (hf : Set.BijOn f u (basisVectors n)) :
    {s // s ∈ simplexBoundaryB u} ≃o {t // t ∈ (stdSimplexBoundary n).faces} :=
  RelIso.ofSurjective
    (OrderEmbedding.ofMapLEIff
      (fun s => ⟨s.1.image f, simplexBoundaryB_map_eq u hf ▸ Set.mem_image_of_mem _ s.2⟩)
      fun s t => by
        simpa [← coe_subset] using hf.injOn.image_subset_image_iff
          (coe_subset.2 s.2.2.1) (coe_subset.2 t.2.2.1))
    fun t => by
      obtain ⟨s, hs, hst⟩ : t.1 ∈ ((simplexBoundaryB u).map f).faces :=
        (simplexBoundaryB_map_eq u hf).symm ▸ t.2
      exact ⟨⟨s, hs⟩, Subtype.ext hst⟩

/-- The isomorphism `faceEquiv` sends a face to its image. -/
theorem coe_faceEquiv (u : Finset V) {f : V → Fin (n + 1) →₀ ℝ}
    (hf : Set.BijOn f u (basisVectors n)) (s : {s // s ∈ simplexBoundaryB u}) :
    (faceEquiv u hf s : Finset (Fin (n + 1) →₀ ℝ)) = s.1.image f := rfl

/-- The simplex without vertices, which is not a standard simplex, has a boundary without faces. -/
theorem simplexBoundaryB_empty : simplexBoundaryB (∅ : Finset V) = ⊥ := by
  ext s
  exact ⟨fun h => not_ssubset_empty s h.2, False.elim⟩

end Published.Links.SimplexBoundary
