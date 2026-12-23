/-
The maps of local homology on all singular chains and on normalized singular chains agree.
-/
import Canon.AlgebraicTopology.Manifold.Orientation
import Canon.Lemmas.SingularHomology.PairIsoNaturality
import Canon.Models.LocalHomologyTransport

/-!
# Maps of local homology: all singular chains and normalized singular chains

`LocalHomologyTransport.lhMap R f h k` is the map `H_k(M, M ∖ K; R) → H_k(N, N ∖ L; R)` of a
continuous `f : M → N` with `f ⁻¹' L ⊆ K`, on the homology of all singular chains.  The official
relative homology `TopCat.relativeSingularHomologyFunctor` is taken from the normalized singular
chains, and `TopCat.localHomologyRestrict` is its map `H_k(M, M ∖ L; R) → H_k(M, M ∖ K; R)` for
`K ⊆ L`.

## Main results

* `Published2.Links.LocalHomology.lhIso`: the two local homology modules are isomorphic.
* `Published2.Links.LocalHomology.lhIso_lhMap`: the isomorphism carries `lhMap` of every `f` to the
  map that `f` induces on the official relative homology.
* `Published2.Links.LocalHomology.lhIso_lhMap_id`: for the identity and `K ⊆ L`, it carries `lhMap`
  to `TopCat.localHomologyRestrict`.
-/

universe u

open CategoryTheory TopCat LocalHomologyPairs LocalHomologyTransport

namespace Published2.Links.LocalHomology

/-- Two squares of isomorphisms over one map, put together. -/
theorem paste_squares {C : Type*} [Category* C] {A A' B B' D D' : C} {g : A ⟶ A'} {m : B ⟶ B'}
    {F : D ⟶ D'} {a : A ≅ B} {a' : A' ≅ B'} {b : D ≅ B} {b' : D' ≅ B'}
    (h₁ : g ≫ a'.hom = a.hom ≫ m) (h₂ : F ≫ b'.hom = b.hom ≫ m) :
    g ≫ (b' ≪≫ a'.symm).symm.hom = (b ≪≫ a.symm).symm.hom ≫ F := by
  have h₃ : m ≫ b'.inv = b.inv ≫ F := by
    rw [Iso.comp_inv_eq, Category.assoc, h₂, Iso.inv_hom_id_assoc]
  simp [reassoc_of% h₁, h₃]

variable (R : Type u) [CommRing R] {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The local homology `H_k(M, M ∖ K; R)` of all singular chains is that of the normalized singular
chains, for every subset `K` of a space `M`. -/
noncomputable def lhIso (K : Set M) (k : ℕ) :
    LH R M K k ≅ (relativeSingularHomologyFunctor R (k : ℤ)).obj (pair (of M) Kᶜ) :=
  (relativeSingularHomologyIso R (pair (of M) Kᶜ).hom k).symm

/-- The map of pairs `(M, M ∖ K) → (N, N ∖ L)` of a continuous `f : M → N` with `f ⁻¹' L ⊆ K`. -/
def complPairMap (f : C(M, N)) {K : Set M} {L : Set N} (h : f ⁻¹' L ⊆ K) :
    pair (of M) Kᶜ ⟶ pair (of N) Lᶜ :=
  Arrow.homMk (ofHom ⟨fun x => ⟨f x.1, fun hx => x.2 (h hx)⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩) (ofHom f) rfl

/-- The comparison `lhIso` is natural for the maps of pairs `(M, M ∖ K) → (N, N ∖ L)`. -/
theorem singularHomologyMap_comp_lhIso_hom (f : C(M, N)) {K : Set M} {L : Set N}
    (h : f ⁻¹' L ⊆ K) (k : ℕ) :
    TopPair.singularHomologyMap R (pairMap f h) k ≫ (lhIso R L k).hom =
      (lhIso R K k).hom ≫ (relativeSingularHomologyFunctor R (k : ℤ)).map (complPairMap f h) :=
  paste_squares
    (homologyCokernelSingularIsoNormalized_hom_naturality R (pair (of M) Kᶜ).hom
      (pair (of N) Lᶜ).hom (complPairMap f h).left (complPairMap f h).right rfl k)
    (relativeSingularHomologyIsoNormalizedNat_hom_naturality R (pair (of M) Kᶜ).hom
      (pair (of N) Lᶜ).hom (complPairMap f h).left (complPairMap f h).right rfl k)

/-- **The maps of local homology agree**: for every continuous `f : M → N` with `f ⁻¹' L ⊆ K`, the
map `lhMap` of `f` is the map that `f` induces on the official relative singular homology. -/
theorem lhIso_lhMap (f : C(M, N)) {K : Set M} {L : Set N} (h : f ⁻¹' L ⊆ K) (k : ℕ)
    (a : LH R M K k) :
    (lhIso R L k).hom (lhMap R f h k a) =
      (relativeSingularHomologyFunctor R (k : ℤ)).map (complPairMap f h) ((lhIso R K k).hom a) :=
  ConcreteCategory.congr_hom (singularHomologyMap_comp_lhIso_hom R f h k) a

/-- **Restriction of local homology agrees**: for `K ⊆ L`, the map `lhMap` of the identity of `M`
is the official restriction `TopCat.localHomologyRestrict`, from `H_k(M, M ∖ L; R)` to
`H_k(M, M ∖ K; R)`. -/
theorem lhIso_lhMap_id {K L : Set M} (h : K ⊆ L) (k : ℕ) (a : LH R M L k) :
    (lhIso R K k).hom (lhMap R (ContinuousMap.id M) h k a) =
      localHomologyRestrict R (of M) h k ((lhIso R L k).hom a) :=
  lhIso_lhMap R (ContinuousMap.id M) h k a

end Published2.Links.LocalHomology
