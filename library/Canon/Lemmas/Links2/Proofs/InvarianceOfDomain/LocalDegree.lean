/-
Isomorphisms of local homology at a point, in the proofs and in the library.
-/
import Canon.Lemmas.SingularHomology.PairIsoNaturality
import Canon.Models.InvarianceOfDomain.Header
import Canon.Published2.InvarianceOfDomain.LocalHomology

/-!
# Isomorphisms of local homology at a point

The proofs read the map of local homology that a continuous map `f : M → N` induces at a point `x`,
alone over its image, as `LocalHomologyTransport.lhMap`.  The official
`Published2.InvarianceOfDomain.IsLocalHomologyIso f x` reads it on an open neighbourhood of `x`, as
the map of `AlgebraicTopology.relativeHomology`.

## Main results

* `Published2.Links.InvarianceOfDomain.isLocalHomologyIso_iff`: for a continuous map that takes its
  value at `x` only there, the official condition says that the maps of the proofs are bijective in
  all degrees.
* `Published2.Links.InvarianceOfDomain.localDegree_iff`: the statement `LocalDegree n` of the proofs
  says that the injective continuous maps of open subsets of an `n`-dimensional vector space to an
  `n`-dimensional vector space are isomorphisms of local homology at every point.
-/

universe u

open CategoryTheory AlgebraicTopology LocalHomologyPairs LocalHomologyTransport

noncomputable section

namespace Published2.Links.InvarianceOfDomain

section Relative

variable (R : Type u) [CommRing R] {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- The singular chains of a space, and those of the whole space as a subset of itself. -/
def univChainsIso (M : Type u) [TopologicalSpace M] : singularChainComplexB R (Set.univ : Set M) ≅
    (TopCat.singularChainFunctor R).obj (TopCat.of M) :=
  (TopCat.singularChainFunctorULiftIso R).app (TopCat.of (Set.univ : Set M)) ≪≫
    (TopCat.singularChainFunctor R).mapIso (TopCat.isoOfHomeo (Homeomorph.Set.univ M))

/-- The comparison of the singular chains commutes with the maps induced by a continuous map. -/
theorem univChainsIso_naturality (f : C(M, N)) :
    singularChainMap R (restrictPair f (Set.mapsTo_univ f Set.univ)) ≫ (univChainsIso R N).hom =
      (univChainsIso R M).hom ≫ (TopCat.singularChainFunctor R).map (TopCat.ofHom f) := by
  have e := (TopCat.singularChainFunctorULiftIso R).hom.naturality
    (TopCat.ofHom (restrictPair f (Set.mapsTo_univ f Set.univ)))
  simp only [univChainsIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp]
  exact (reassoc_of% e) _ |>.trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _).symm)

/-- The official relative homology `H_k(M, M ∖ K; R)` is the local homology of the proofs. -/
def relativeHomologyIso (K : Set M) (k : ℕ) :
    relativeHomology R Set.univ Kᶜ (Set.subset_univ _) k ≅ LH R M K k :=
  (HomologicalComplex.homologyFunctor _ _ k).mapIso
    (TopCat.relativeChainComplexUnivIso R (TopCat.of M) Kᶜ)

/-- The isomorphism `relativeHomologyIso` commutes with the maps induced by a continuous map of
pairs `(M, M ∖ K) → (N, N ∖ L)`. -/
theorem map_comp_relativeHomologyIso (f : C(M, N)) {K : Set M} {L : Set N} (h : f ⁻¹' L ⊆ K)
    (k : ℕ) :
    relativeHomology.map R f (Set.subset_univ Kᶜ) (Set.subset_univ Lᶜ) (Set.mapsTo_univ _ _)
        (fun _ hx hy => hx (h hy)) k ≫ (relativeHomologyIso R L k).hom =
      (relativeHomologyIso R K k).hom ≫ TopPair.singularHomologyMap R (pairMap f h) k := by
  refine (HomologicalComplex.homologyMap_comp _ _ k).symm.trans
    (Eq.trans (congrArg (HomologicalComplex.homologyMap · k) ?_)
      (HomologicalComplex.homologyMap_comp _ _ k))
  exact Limits.cokernel.comp_eq_comp_of_π_comp
    (f₁ := inclusionChainMap R Set.univ Kᶜ (Set.subset_univ _))
    (f₂ := inclusionChainMap R Set.univ Lᶜ (Set.subset_univ _))
    (f₃ := (TopCat.singularChainFunctor R).map (TopCat.pair (TopCat.of M) Kᶜ).hom)
    (f₄ := (TopCat.singularChainFunctor R).map (TopCat.pair (TopCat.of N) Lᶜ).hom)
    (Limits.cokernel.π_desc _ _ _) (Limits.cokernel.π_desc _ _ _) (Limits.cokernel.π_desc _ _ _)
    (Limits.cokernel.π_desc _ _ _) (univChainsIso_naturality R f)

/-- The map of relative homology is bijective exactly when the map of local homology is. -/
theorem bijective_map_iff (f : C(M, N)) {K : Set M} {L : Set N} (h : f ⁻¹' L ⊆ K) (k : ℕ) :
    Function.Bijective (relativeHomology.map R f (Set.subset_univ Kᶜ) (Set.subset_univ Lᶜ)
        (Set.mapsTo_univ _ _) (fun _ hx hy => hx (h hy)) k).hom ↔
      Function.Bijective (lhMap R f h k) := by
  refine (ConcreteCategory.isIso_iff_bijective _).symm.trans (Iff.trans ?_
    (ConcreteCategory.isIso_iff_bijective (TopPair.singularHomologyMap R (pairMap f h) k)))
  rw [← isIso_comp_right_iff _ (relativeHomologyIso R L k).hom,
    map_comp_relativeHomologyIso R f h k, isIso_comp_left_iff]

end Relative

section Local

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] (f : C(X, Y)) (x : X)
  (hf : f ⁻¹' {f x} ⊆ {x})

/-- The map of local homology at `x` can be read on every open neighbourhood `U` of `x`. -/
theorem bijective_map_iff_of_isOpen {U : Set X} (hU : IsOpen U) (hx : x ∈ U) (g : C(U, Y))
    (hg : ∀ y, g y = f y) (hm : Set.MapsTo g {(⟨x, hx⟩ : U)}ᶜ {f x}ᶜ) (i : ℕ) :
    Function.Bijective (relativeHomology.map ℤ g (Set.subset_univ {(⟨x, hx⟩ : U)}ᶜ)
        (Set.subset_univ {f x}ᶜ) (Set.mapsTo_univ _ _) hm i).hom ↔
      Function.Bijective (lhMap ℤ f hf i) := by
  have hgx : g ⁻¹' {f x} ⊆ {(⟨x, hx⟩ : U)} := fun y hy => not_not.1 fun h => hm h hy
  have hv : valMap U ⁻¹' {x} = {(⟨x, hx⟩ : U)} := by
    ext y
    exact (Subtype.ext_iff (a1 := y) (a2 := ⟨x, hx⟩)).symm
  have hb := bijective_lhMap_val ℤ hU
    (by rw [closure_singleton]; exact Set.singleton_subset_iff.2 hx) hv hv.subset i
  refine (bijective_map_iff ℤ g hgx i).trans ?_
  rw [← hb.of_comp_iff]
  exact iff_of_eq (congrArg _ (funext fun a =>
    (lhMap_lhMap ℤ (valMap U) f g (fun y => (hg y).symm) hv.subset hf hgx i a).symm))

/-- **Isomorphisms of local homology**: let `f : X → Y` be a continuous map that takes its value at
the point `x` only there, with the points of `X` closed.  The official condition that `f` is an
isomorphism of local homology at `x`, read on some open neighbourhood of `x`, holds exactly when the
maps `H_i(X, X ∖ {x}; ℤ) → H_i(Y, Y ∖ {f x}; ℤ)` of the proofs are bijective in all degrees. -/
theorem isLocalHomologyIso_iff : Published2.InvarianceOfDomain.IsLocalHomologyIso f x ↔
    ∀ i, Function.Bijective (lhMap ℤ f hf i) := by
  constructor
  · rintro ⟨U, hU, hx, hc, hne, h⟩ i
    exact (bijective_map_iff_of_isOpen f x hf hU hx _ (fun _ => rfl) _ i).1 (h i)
  · intro h
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ x, f.continuous.continuousOn,
      fun y _ hy => hf hy, fun i => ?_⟩
    exact (bijective_map_iff_of_isOpen f x hf isOpen_univ _ _ (fun _ => rfl) _ i).2 (h i)

end Local

/-- **The local degree of injective maps**: the statement `LocalDegree n` of the proofs says that
every injective continuous map of an open subset of an `n`-dimensional vector space to an
`n`-dimensional vector space is, at every point, an isomorphism of local homology in the official
sense. -/
theorem localDegree_iff (n : ℕ) : _root_.InvarianceOfDomain.LocalDegree n ↔
    ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F],
      Module.finrank ℝ E = n → Module.finrank ℝ F = n → ∀ (U : Set E) (f : C(U, F)), IsOpen U →
        Function.Injective f → ∀ x : U, Published2.InvarianceOfDomain.IsLocalHomologyIso f x :=
  ⟨fun h E F _ _ _ _ _ _ hE hF U f hU hf x =>
    (isLocalHomologyIso_iff f x fun _ hy => hf hy).2 (h E F hE hF U f hU hf x),
  fun h E F _ _ _ _ _ _ hE hF U f hU hf x =>
    (isLocalHomologyIso_iff f x fun _ hy => hf hy).1 (h E F hE hF U f hU hf x)⟩

end Published2.Links.InvarianceOfDomain

end
