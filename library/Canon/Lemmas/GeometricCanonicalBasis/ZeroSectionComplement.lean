import Canon.Lemmas.GeometricCanonicalBasis.CoordinateSubspace
import Canon.Lemmas.GeometricCanonicalBasis.PushforwardIso
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.OpenMorphism

/-!
# Complexes on the complement of a coordinate subspace

Let `K` and `L` be complexes on `S`, and let `V` be the open part of an affine space over `S` where
one of the `c` coordinates in a set `A` does not vanish. By purity for the complement of `V`, the
morphisms between the inverse images of `K` and `L` on `V` are governed by the morphisms from `K` to
`L` and to the shift of `L` by `1 - 2 c`.

The two properties of lines that this needs, invariance and purity, are hypotheses on `L`.

## Main results

* `surjective_map_pullback`: the morphisms on `V` extend to the affine space if there are no
  morphisms from `K` to the shift of `L` by `1 - 2 c`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section General

variable {C D : Type*} [Category* C] [Category* D]

/-- A functor isomorphic to one that is bijective on certain morphisms is bijective on them. -/
theorem bijective_map_of_iso {F G : C ⥤ D} (e : F ≅ G) {K L : C}
    (h : Function.Bijective (F.map : (K ⟶ L) → _)) :
    Function.Bijective (G.map : (K ⟶ L) → _) := by
  convert ((e.app K).homCongr (e.app L)).bijective.comp h using 1
  ext f
  simp

variable [Preadditive C] [Preadditive D] {F : C ⥤ D} [F.Additive] {K L : C}
  (hF : Function.Surjective (F.map : (K ⟶ L) → _)) {K' L' : D}

include hF

/-- If a functor is surjective on morphisms from `K` to `L` and all these morphisms vanish, so do
the morphisms between the images. -/
theorem eq_zero_of_surjective_map (h : ∀ f : K ⟶ L, f = 0) (e₁ : K' ≅ F.obj K)
    (e₂ : L' ≅ F.obj L) (f : K' ⟶ L') : f = 0 := by
  obtain ⟨g, hg⟩ := hF (e₁.inv ≫ f ≫ e₂.hom)
  rw [h g, F.map_zero] at hg
  rw [← cancel_epi e₁.inv, ← cancel_mono e₂.hom, Category.assoc, ← hg, comp_zero, zero_comp]

end General

variable {ℓ : ℕ} [Fact ℓ.Prime] {W X Z S : Scheme.{u}} {i : Z ⟶ X} {p : X ⟶ S} {L : AdicComplex ℓ S}

section Purity

/-- The right adjoint of the direct image along `i` takes the inverse image of `L` along `p` to the
restriction of this inverse image to `Z`, shifted by `n`. -/
def HasPurity (i : Z ⟶ X) (p : X ⟶ S) (L : AdicComplex ℓ S) (n : ℤ) : Prop :=
  ∃ (G : AdicComplex ℓ X ⥤ AdicComplex ℓ Z) (_ : AdicComplex.pushforward ℓ i ⊣ G),
    Nonempty (G.obj ((AdicComplex.pullback ℓ p).obj L) ≅
      ((AdicComplex.pullback ℓ (i ≫ p)).obj L)⟦n⟧)

/-- Purity is compatible with composition, and the shifts add up. -/
theorem HasPurity.comp {n m : ℤ} (h : HasPurity i p L n) {j : W ⟶ Z}
    (h' : HasPurity j (i ≫ p) L m) : HasPurity (j ≫ i) p L (m + n) := by
  obtain ⟨G, adj, ⟨e⟩⟩ := h
  obtain ⟨H, adj', ⟨e'⟩⟩ := h'
  let := adj'.rightAdjointCommShift ℤ
  exact ⟨G ⋙ H, (adj'.comp adj).ofNatIsoLeft (AdicComplex.pushforwardComp ℓ j i),
    ⟨H.mapIso e ≪≫ (H.commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso e' ≪≫
      ((shiftFunctorAdd _ m n).app _).symm ≪≫ eqToIso (by rw [Category.assoc])⟩⟩

/-- Isomorphisms satisfy purity without a shift. -/
theorem hasPurity_of_isIso (i : Z ⟶ X) [IsIso i] (p : X ⟶ S) (L : AdicComplex ℓ S) :
    HasPurity i p L 0 := by
  let e := (AdicComplex.pushforward ℓ i).asEquivalence
  exact ⟨e.inverse, e.toAdjunction, ⟨(e.symm.toAdjunction.leftAdjointUniq
    (AdicComplex.pullbackPushforwardAdjunction ℓ i)).app _ ≪≫
      (AdicComplex.pullbackComp ℓ i p).app L ≪≫ ((shiftFunctorZero _ ℤ).app _).symm⟩⟩

end Purity

section FullyFaithful

/-- The inverse image along `p` is fully faithful on morphisms to `L`. -/
def IsFullyFaithfulAt (p : X ⟶ S) (L : AdicComplex ℓ S) : Prop :=
  ∀ K : AdicComplex ℓ S, Function.Bijective ((AdicComplex.pullback ℓ p).map : (K ⟶ L) → _)

/-- Full faithfulness of inverse images is compatible with composition. -/
theorem IsFullyFaithfulAt.comp (h : IsFullyFaithfulAt p L) {q : Z ⟶ X}
    (h' : IsFullyFaithfulAt q ((AdicComplex.pullback ℓ p).obj L)) :
    IsFullyFaithfulAt (q ≫ p) L := fun K ↦
  bijective_map_of_iso (AdicComplex.pullbackComp ℓ q p) ((h' _).comp (h K))

/-- The inverse image is fully faithful on morphisms to `L` when `L` is the direct image of its
inverse image. -/
theorem isFullyFaithfulAt_of_isIso_unit
    [IsIso ((AdicComplex.pullbackPushforwardAdjunction ℓ p).unit.app L)] :
    IsFullyFaithfulAt p L := fun K ↦ by
  let adj := AdicComplex.pullbackPushforwardAdjunction ℓ p
  convert (adj.homEquiv _ _).symm.bijective.comp (asIso (adj.unit.app L)).homToEquiv.bijective
    using 1
  ext f
  simp [Adjunction.homEquiv_counit, adj]

/-- Inverse images along isomorphisms are fully faithful. -/
theorem isFullyFaithfulAt_of_isIso [IsIso p] : IsFullyFaithfulAt p L := fun K ↦ by
  have := (AdicComplex.pullbackPushforwardAdjunction ℓ p).isEquivalence_left_of_isEquivalence_right
  exact ⟨Functor.map_injective _, Functor.map_surjective _⟩

end FullyFaithful

section AffineSpace

variable {J B : Type u}

/-- The inverse images of `L` on affine spaces are the direct images of their inverse images on the
lines over these spaces. -/
def HasLineInvariance (L : AdicComplex ℓ S) : Prop := ∀ (B : Type u) [Finite B],
  IsIso ((AdicComplex.pullbackPushforwardAdjunction ℓ
    (𝔸(PUnit.{u + 1}; 𝔸(B; S)) ↘ 𝔸(B; S))).unit.app ((AdicComplex.pullback ℓ (𝔸(B; S) ↘ S)).obj L))

/-- The zero sections of the lines over affine spaces satisfy purity for the inverse images of
`L`. -/
def HasLinePurity (L : AdicComplex ℓ S) : Prop := ∀ (B : Type u) [Finite B],
  HasPurity (AffineSpace.homOfVector (𝟙 𝔸(B; S)) 0 : 𝔸(B; S) ⟶ 𝔸(PUnit.{u + 1}; 𝔸(B; S)))
    (𝔸(PUnit.{u + 1}; 𝔸(B; S)) ↘ 𝔸(B; S) ≫ 𝔸(B; S) ↘ S) L (-2)

/-- Inverse images on affine spaces are fully faithful on morphisms to `L`. -/
theorem isFullyFaithfulAt_affineSpace (hL : HasLineInvariance L) [Finite J] :
    IsFullyFaithfulAt (𝔸(J; S) ↘ S) L := by
  refine Finite.induction_empty_option (P := fun J ↦ IsFullyFaithfulAt (𝔸(J; S) ↘ S) L) ?_
    isFullyFaithfulAt_of_isIso ?_ J
  · intro J B e h
    have := isIso_coordinateInclusion S e.symm.bijective
    rw [← coordinateInclusion_over S e.symm]
    exact h.comp isFullyFaithfulAt_of_isIso
  · intro B _ h
    have := hL B
    rw [← AffineSpace.reindex_over some S, ← optionIso_hom_over_assoc]
    exact (h.comp isFullyFaithfulAt_of_isIso_unit).comp isFullyFaithfulAt_of_isIso

/-- The points where one of the coordinates with number in `A` does not vanish are the complement of
a coordinate subspace. -/
theorem isCompl_range_coordinateInclusion {A : Set J} {V : Scheme.{u}} {j : V ⟶ 𝔸(J; S)}
    (hj : ∀ x, x ∈ Set.range j ↔ ∃ a ∈ A, x ∈ 𝔸(J; S).basicOpen (AffineSpace.coord S a)) :
    IsCompl (Set.range (coordinateInclusion S ((↑) : ↥Aᶜ → J))) (Set.range j) := by
  have : Set.range j = (Set.range (coordinateInclusion S ((↑) : ↥Aᶜ → J)))ᶜ := by
    ext x
    rw [hj, Set.mem_compl_iff, mem_range_coordinateInclusion_iff S Subtype.val_injective]
    simp
  exact this ▸ isCompl_compl

variable (hL : HasLinePurity L)

include hL

/-- Purity for a coordinate hyperplane. -/
theorem hasPurity_some [Finite B] :
    HasPurity (coordinateInclusion S (some : B → Option B)) (𝔸(Option B; S) ↘ S) L (-2) := by
  have h : (optionIso S B).inv ≫ 𝔸(Option B; S) ↘ S =
      𝔸(PUnit.{u + 1}; 𝔸(B; S)) ↘ 𝔸(B; S) ≫ 𝔸(B; S) ↘ S := by
    rw [Iso.inv_comp_eq, optionIso_hom_over_assoc, AffineSpace.reindex_over]
  have := (hasPurity_of_isIso (optionIso S B).inv (𝔸(Option B; S) ↘ S) L).comp (h.symm ▸ hL B)
  rwa [← coordinateInclusion_some_optionIso_hom, Category.assoc, Iso.hom_inv_id,
    Category.comp_id] at this

/-- Purity for coordinate subspaces. -/
theorem hasPurity_coordinateInclusion [Finite J] (n : ℕ) :
    ∀ (B : Type u) (σ : B → J), Function.Injective σ → Nat.card J = Nat.card B + n →
      HasPurity (coordinateInclusion S σ) (𝔸(J; S) ↘ S) L (-(2 * n)) := by
  induction n with
  | zero =>
    intro B σ hσ hn
    have := isIso_coordinateInclusion S ((Nat.bijective_iff_injective_and_card σ).2 ⟨hσ, hn.symm⟩)
    exact hasPurity_of_isIso _ _ _
  | succ n ih =>
    intro B σ hσ hn
    have := Finite.of_injective σ hσ
    obtain ⟨j, hj⟩ : ∃ j, j ∉ Set.range σ := by
      by_contra! h
      have := Nat.card_eq_of_bijective σ ⟨hσ, h⟩
      omega
    let τ : Option B ↪ J := Function.Embedding.optionElim ⟨σ, hσ⟩ j hj
    have := (ih (Option B) τ τ.injective (by rw [Finite.card_option]; omega)).comp
      (j := coordinateInclusion S some) (by
        rw [coordinateInclusion_over]
        exact hasPurity_some hL)
    rw [coordinateInclusion_comp S (Option.some_injective B) τ.injective] at this
    have hn : -(2 * ((n + 1 : ℕ) : ℤ)) = -2 + -(2 * n) := by
      push_cast
      ring
    rwa [hn]

/-- Both restrictions of an inverse image from the base to a coordinate subspace are inverse images
from the base, up to a shift. -/
theorem exists_iso_coordinateInclusion [Finite J] (A : Set J) (K : AdicComplex ℓ S) :
    ∃ (G : AdicComplex ℓ 𝔸(J; S) ⥤ AdicComplex ℓ 𝔸(↥Aᶜ; S))
      (_ : AdicComplex.pushforward ℓ (coordinateInclusion S ((↑) : ↥Aᶜ → J)) ⊣ G),
      Nonempty ((AdicComplex.pullback ℓ (coordinateInclusion S ((↑) : ↥Aᶜ → J))).obj
          ((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj K) ≅
        (AdicComplex.pullback ℓ (𝔸(↥Aᶜ; S) ↘ S)).obj K) ∧
      Nonempty ((G.obj ((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj L))⟦(1 : ℤ)⟧ ≅
        (AdicComplex.pullback ℓ (𝔸(↥Aᶜ; S) ↘ S)).obj (L⟦(1 - 2 * A.ncard : ℤ)⟧)) := by
  obtain ⟨G, adj, ⟨e⟩⟩ := hasPurity_coordinateInclusion hL A.ncard ↥Aᶜ ((↑) : ↥Aᶜ → J)
    Subtype.val_injective <| by
      rw [add_comm, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl]
  rw [coordinateInclusion_over] at e
  refine ⟨G, adj, ⟨(AdicComplex.pullbackComp ℓ _ _).app K ≪≫ eqToIso ?_⟩, ⟨?_⟩⟩
  · rw [coordinateInclusion_over]
  · exact (shiftFunctor _ (1 : ℤ)).mapIso e ≪≫
      ((shiftFunctorAdd' _ (-(2 * A.ncard : ℤ)) 1 _ (by ring)).app _).symm ≪≫
        ((AdicComplex.pullback ℓ (𝔸(↥Aᶜ; S) ↘ S)).commShiftIso _).symm.app L

variable [Finite J] {A : Set J} {V : Scheme.{u}} {j : V ⟶ 𝔸(J; S)} [IsOpenImmersion j]
  [QuasiCompact j]
  (hj : ∀ x, x ∈ Set.range j ↔ ∃ a ∈ A, x ∈ 𝔸(J; S).basicOpen (AffineSpace.coord S a))
  (hA : HasLineInvariance (L⟦(1 - 2 * A.ncard : ℤ)⟧))

include hj hA

/-- The morphisms between the inverse images on the complement of a coordinate subspace of
codimension `c` extend if there are no morphisms to the shift by `1 - 2 c`. -/
theorem surjective_map_pullback {K : AdicComplex ℓ S}
    (h : ∀ f : K ⟶ L⟦(1 - 2 * A.ncard : ℤ)⟧, f = 0) :
    Function.Surjective ((AdicComplex.pullback ℓ j).map :
      ((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj K ⟶
        (AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj L) → _) := by
  have := isClosedImmersion_coordinateInclusion S (J := J) (B := ↥Aᶜ) Subtype.val_injective
  obtain ⟨G, adj, ⟨e₁⟩, ⟨e₂⟩⟩ := exists_iso_coordinateInclusion hL A K
  exact (isRecollement (isCompl_range_coordinateInclusion hj)).surjective_map adj
    (eq_zero_of_surjective_map (isFullyFaithfulAt_affineSpace hA K).2 h e₁ e₂)

end AffineSpace

end ComparisonTheorems.GeometricCanonicalBasis
