/-
Lemmas on relative cohomology modulo the complements of compact sets.
-/
import Canon.AlgebraicTopology.CompactSupportCohomology
import Canon.Lemmas.RelativeCohomology.Excision
import Canon.Topology.ProperMap

/-!
# Cohomology modulo the complements of compact sets

For a compact subset `K` of a space `U` and an open embedding `i : U → X` into a Hausdorff space the
restriction `H^q(X, X - i(K); A) → H^q(U, U - K; A)` is bijective.  A proper map induces
homomorphisms `H^q(Y, Y - L; A) → H^q(X, X - f⁻¹(L); A)`.  Both commute with the homomorphisms for
larger compact subsets, and a family of linear maps with this property gives a linear map on the
cohomology with compact supports.

## Main definitions

* `AlgebraicTopology.compactExcision`: the inverse `H^q(U, U - K; A) → H^q(X, X - i(K); A)`.
* `AlgebraicTopology.properPreimage`, `AlgebraicTopology.inducedPreimage`: preimages of compact
  subsets under proper maps and embeddings.
* `AlgebraicTopology.compactSupportCohomology.lift`: the linear map of a compatible family.
-/

universe u v w

open TopologicalSpace Topology

namespace AlgebraicTopology

variable (R : Type w) [CommRing R] {U X : Type u} [TopologicalSpace U] [TopologicalSpace X]
  (A : Type v) [AddCommGroup A] [Module R A]

/-- An injective map sends the complement of a compact subset `K` into the complement of the image
of `K`. -/
theorem mapsTo_compl_map {i : C(U, X)} (hi : Function.Injective i) (K : Compacts U) :
    Set.MapsTo i (K : Set U)ᶜ (K.map i i.continuous : Set X)ᶜ := by
  rintro x hx ⟨y, hy, h⟩
  exact hx (hi h ▸ hy)

/-- **Excision.**  For a compact subset `K` of a space `U` and an open embedding `i` of `U` into a
Hausdorff space `X`, the restriction `H^q(X, X - i(K); A) → H^q(U, U - K; A)` is bijective. -/
theorem bijective_map_compl_map [T2Space X] (i : C(U, X)) (hi : IsOpenEmbedding i) (q : ℕ)
    (K : Compacts U) :
    Function.Bijective (relativeCohomology.map R A q i (mapsTo_compl_map hi.injective K)) := by
  have key : ∀ (S : Set U) (hm : Set.MapsTo i S (K.map i i.continuous : Set X)ᶜ),
      S = i ⁻¹' (K.map i i.continuous : Set X)ᶜ →
        Function.Bijective (relativeCohomology.map R A q i hm) := by
    rintro S hm rfl
    refine relativeCohomology.bijective_map_excision R A i hi.isEmbedding _ ?_ q hm
    rw [hi.isOpen_range.interior_eq,
      (K.map i i.continuous).isCompact.isClosed.isOpen_compl.interior_eq]
    exact Set.eq_univ_of_forall fun x =>
      (em (x ∈ (K.map i i.continuous : Set X))).imp (fun h => Set.image_subset_range _ _ h) id
  exact key _ _ (by rw [Set.preimage_compl, Compacts.coe_map, Set.preimage_image_eq _ hi.injective])

/-- The inverse `H^q(U, U - K; A) → H^q(X, X - i(K); A)` of the restriction, for a compact subset
`K` of `U` and an open embedding `i` of `U` into a Hausdorff space `X`. -/
noncomputable def compactExcision [T2Space X] (i : C(U, X)) (hi : IsOpenEmbedding i) (q : ℕ)
    (K : Compacts U) :
    relativeCohomology R U A (K : Set U)ᶜ q →ₗ[R]
      relativeCohomology R X A (K.map i i.continuous : Set X)ᶜ q :=
  (LinearEquiv.ofBijective _ (bijective_map_compl_map R A i hi q K)).symm

/-- The restriction of the class that excision assigns to `c` is `c`. -/
theorem map_compactExcision [T2Space X] (i : C(U, X)) (hi : IsOpenEmbedding i) (q : ℕ)
    (K : Compacts U) (c : relativeCohomology R U A (K : Set U)ᶜ q) :
    relativeCohomology.map R A q i (mapsTo_compl_map hi.injective K)
      (compactExcision R A i hi q K c) = c :=
  (LinearEquiv.ofBijective _ (bijective_map_compl_map R A i hi q K)).apply_symm_apply c

/-- The image of a larger compact subset is larger. -/
theorem coe_map_subset_coe_map (i : C(U, X)) {K L : Compacts U} (h : (K : Set U) ⊆ L) :
    (K.map i i.continuous : Set X) ⊆ L.map i i.continuous :=
  Set.image_mono h

/-- Excision commutes with the homomorphisms for compact subsets `K ⊆ L` of `U`. -/
theorem compactExcision_complRestrict [T2Space X] (i : C(U, X)) (hi : IsOpenEmbedding i) (q : ℕ)
    {K L : Compacts U} (h : (K : Set U) ⊆ L) (c : relativeCohomology R U A (K : Set U)ᶜ q) :
    compactExcision R A i hi q L (relativeCohomology.complRestrict R A q h c) =
      relativeCohomology.complRestrict R A q (coe_map_subset_coe_map i h)
        (compactExcision R A i hi q K c) := by
  refine (bijective_map_compl_map R A i hi q L).1 ?_
  have hm : Set.MapsTo i (L : Set U)ᶜ (K.map i i.continuous : Set X)ᶜ := fun x hx =>
    mapsTo_compl_map hi.injective K fun hK => hx (h hK)
  rw [map_compactExcision]
  conv_lhs => rw [← map_compactExcision R A i hi q K c]
  exact (relativeCohomology.map_map R A q i (ContinuousMap.id U) _ _ _ hm).trans
    (relativeCohomology.map_map R A q (ContinuousMap.id X) i _ _ _ hm).symm

/-- The preimage of a compact subset under a proper map, as a compact subset. -/
def properPreimage (f : C(U, X)) (hf : f.IsProper) (L : Compacts X) : Compacts U :=
  ⟨f ⁻¹' L, hf L L.isCompact⟩

/-- A proper map sends the complement of the preimage of `L` into the complement of `L`. -/
theorem mapsTo_compl_properPreimage (f : C(U, X)) (hf : f.IsProper) (L : Compacts X) :
    Set.MapsTo f (properPreimage f hf L : Set U)ᶜ (L : Set X)ᶜ :=
  fun _ hx => hx

/-- The preimage of a larger compact subset is larger. -/
theorem properPreimage_subset (f : C(U, X)) (hf : f.IsProper) {K L : Compacts X}
    (h : (K : Set X) ⊆ L) : (properPreimage f hf K : Set U) ⊆ properPreimage f hf L :=
  fun _ hx => h hx

/-- The pull-back along a proper map commutes with the homomorphisms for compact subsets `K ⊆ L`. -/
theorem map_complRestrict (f : C(U, X)) (hf : f.IsProper) (q : ℕ) {K L : Compacts X}
    (h : (K : Set X) ⊆ L) (c : relativeCohomology R X A (K : Set X)ᶜ q) :
    relativeCohomology.map R A q f (mapsTo_compl_properPreimage f hf L)
        (relativeCohomology.complRestrict R A q h c) =
      relativeCohomology.complRestrict R A q (properPreimage_subset f hf h)
        (relativeCohomology.map R A q f (mapsTo_compl_properPreimage f hf K) c) := by
  have hm : Set.MapsTo f (properPreimage f hf L : Set U)ᶜ (K : Set X)ᶜ := fun x hx hK => hx (h hK)
  exact (relativeCohomology.map_map R A q (ContinuousMap.id X) f _ _ _ hm).trans
    (relativeCohomology.map_map R A q f (ContinuousMap.id U) _ _ _ hm).symm

variable {R A}

/-- Forgetting that a class is relative to `X - K` does not depend on whether the class is first
seen relative to `X - L`, for `K ⊆ L`. -/
theorem forget_complRestrict (q : ℕ) {K L : Set X} (h : K ⊆ L)
    (c : relativeCohomology R X A Kᶜ q) :
    relativeCohomology.forget R X A Lᶜ q (relativeCohomology.complRestrict R A q h c) =
      relativeCohomology.forget R X A Kᶜ q c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- Forgetting that a class is relative commutes with the pull-back along a continuous map. -/
theorem map_forget (q : ℕ) (f : C(U, X)) {S : Set X} {T : Set U} (hf : Set.MapsTo f T S)
    (c : relativeCohomology R X A S q) :
    singularCohomologyB.map R A q f (relativeCohomology.forget R X A S q c) =
      relativeCohomology.forget R U A T q (relativeCohomology.map R A q f hf c) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  rfl

/-- The preimage of a compact subset of the image of an embedding, as a compact subset. -/
def inducedPreimage (i : C(U, X)) (hi : IsInducing i) (K : Compacts X)
    (hK : (K : Set X) ⊆ Set.range i) : Compacts U :=
  ⟨i ⁻¹' K, hi.isCompact_preimage' K.isCompact hK⟩

/-- An embedding sends the complement of the preimage of `K` into the complement of `K`. -/
theorem mapsTo_compl_inducedPreimage (i : C(U, X)) (hi : IsInducing i) (K : Compacts X)
    (hK : (K : Set X) ⊆ Set.range i) :
    Set.MapsTo i (inducedPreimage i hi K hK : Set U)ᶜ (K : Set X)ᶜ :=
  fun _ hx => hx

namespace compactSupportCohomology

/-- The canonical homomorphisms of the terms commute with the homomorphisms between the terms. -/
theorem ι_apply_complRestrict (q : ℕ) {K L : Compacts X} (h : (K : Set X) ⊆ L)
    (c : relativeCohomology R X A (K : Set X)ᶜ q) :
    ι R A q L (relativeCohomology.complRestrict R A q h c) = ι R A q K c := by
  classical
  exact Module.DirectLimit.of_f (hij := SetLike.coe_subset_coe.1 h)

open Classical in
/-- A family of linear maps on the modules `H^q(X, X - K; A)`, for the compact subsets `K` of `X`,
that is compatible with the homomorphisms for `K ⊆ L` gives a linear map on `H_c^q(X; A)`. -/
noncomputable def lift {P : Type*} [AddCommGroup P] [Module R P] (q : ℕ)
    (g : ∀ K : Compacts X, relativeCohomology R X A (K : Set X)ᶜ q →ₗ[R] P)
    (hg : ∀ (K L : Compacts X) (h : (K : Set X) ⊆ L) (c : relativeCohomology R X A (K : Set X)ᶜ q),
      g L (relativeCohomology.complRestrict R A q h c) = g K c) :
    compactSupportCohomology R X A q →ₗ[R] P :=
  Module.DirectLimit.lift R _ _ _ g fun K L h c => hg K L (SetLike.coe_subset_coe.2 h) c

/-- The linear map of a compatible family, on the classes that come from a compact subset. -/
theorem lift_ι {P : Type*} [AddCommGroup P] [Module R P] (q : ℕ)
    (g : ∀ K : Compacts X, relativeCohomology R X A (K : Set X)ᶜ q →ₗ[R] P)
    (hg : ∀ (K L : Compacts X) (h : (K : Set X) ⊆ L) (c : relativeCohomology R X A (K : Set X)ᶜ q),
      g L (relativeCohomology.complRestrict R A q h c) = g K c)
    (K : Compacts X) (c : relativeCohomology R X A (K : Set X)ᶜ q) :
    lift q g hg (ι R A q K c) = g K c := by
  classical
  exact Module.DirectLimit.lift_of _ _ _

/-- Every class with compact support comes from a compact subset. -/
theorem exists_eq_ι (q : ℕ) (z : compactSupportCohomology R X A q) :
    ∃ (K : Compacts X) (c : relativeCohomology R X A (K : Set X)ᶜ q), ι R A q K c = z := by
  classical
  exact Module.DirectLimit.exists_of z

end compactSupportCohomology

end AlgebraicTopology
