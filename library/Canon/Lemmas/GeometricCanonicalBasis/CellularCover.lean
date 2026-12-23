import Canon.Lemmas.GeometricCanonicalBasis.PushforwardIso
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.OpenUnionComplex
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# Cellular covers

An open cover of a scheme by affine spaces over `S` is cellular if its members can be added one by
one in such a way that each of them meets the union of the earlier ones in the complement of a
coordinate subspace. Morphisms of complexes extend from the first member to the whole scheme if they
extend from the complements of coordinate subspaces to the affine spaces.

## Main results

* `IsCellularCover.surjective_map`: the extension of morphisms.
* `IsCellularCover.isNilpotent`: endomorphisms that vanish on the first member are nilpotent.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section General

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {K K' L L' : C}

/-- If every morphism from `F K` to `F L` is the image of a morphism, then this is also true for the
retracts of `K` and `L`. -/
theorem surjective_map_of_retract (r : Retract K' K) (s : Retract L' L)
    (h : Function.Surjective (F.map : (K ⟶ L) → _)) :
    Function.Surjective (F.map : (K' ⟶ L') → _) := fun f => by
  obtain ⟨g, hg⟩ := h (F.map r.r ≫ f ≫ F.map s.i)
  refine ⟨r.i ≫ g ≫ s.r, ?_⟩
  rw [F.map_comp, F.map_comp, hg, Category.assoc, Category.assoc, ← F.map_comp, s.retract,
    ← F.map_comp_assoc, r.retract]
  simp

/-- If a functor is injective on the morphisms from `K` to `L`, then it is injective on the
morphisms between retracts of `K` and `L`. -/
theorem injective_map_of_retract (r : Retract K' K) (s : Retract L' L)
    (h : Function.Injective (F.map : (K ⟶ L) → _)) :
    Function.Injective (F.map : (K' ⟶ L') → _) := fun f g hfg => by
  have : r.r ≫ f ≫ s.i = r.r ≫ g ≫ s.i := h (by simp [hfg])
  simpa using congrArg (r.i ≫ · ≫ s.r) this

/-- Isomorphic functors are surjective on the same morphisms. -/
theorem surjective_map_of_iso {F G : C ⥤ D} (e : F ≅ G)
    (h : Function.Surjective (F.map : (K ⟶ L) → _)) :
    Function.Surjective (G.map : (K ⟶ L) → _) := by
  convert ((e.app K).homCongr (e.app L)).surjective.comp h using 1
  ext f
  simp

end General

variable {ℓ : ℕ} [Fact ℓ.Prime] {S X : Scheme.{u}} {J : Type u} {κ : Type*}
  (φ : κ → (𝔸(J; S) ⟶ X)) [∀ σ, IsOpenImmersion (φ σ)]

/-- An open cover of `X` by affine spaces over `S` is cellular if we can begin with the affine space
`b` and then add the others one after the other in such a way that each of them meets the union of
the earlier ones in the complement of a coordinate subspace. -/
def IsCellularCover (b : κ) : Prop :=
  ∀ P : X.Opens → Prop, P (φ b).opensRange →
    (∀ O σ (A : Set J), A.Nonempty → (φ b).opensRange ≤ O →
      (∀ x, φ σ x ∈ O ↔ ∃ a ∈ A, x ∈ 𝔸(J; S).basicOpen (AffineSpace.coord S a)) →
      P O → P (O ⊔ (φ σ).opensRange)) → P ⊤

variable {φ} {b : κ}

/-- If two morphisms factor through a monomorphism, their pullback does not depend on it. -/
theorem isPullback_of_mono {C : Type*} [Category* C] {P X Y Z Z' : C} {f : P ⟶ X} {g : P ⟶ Y}
    {h : X ⟶ Z} {i : Y ⟶ Z} (m : Z ⟶ Z') [Mono m] {h' : X ⟶ Z'} {i' : Y ⟶ Z'} (hh : h ≫ m = h')
    (hi : i ≫ m = i') (sq : IsPullback f g h' i') : IsPullback f g h i := by
  subst hh hi
  exact ⟨⟨(cancel_mono m).1 (by simpa using sq.w)⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => sq.lift s.fst s.snd (by simpa using s.condition =≫ m)) (fun s => sq.lift_fst _ _ _)
    (fun s => sq.lift_snd _ _ _) fun s m h₁ h₂ =>
      sq.hom_ext (by simpa using h₁) (by simpa using h₂)⟩⟩

/-- The principle of induction for cellular covers, for open immersions `j : Y ⟶ X` with a lift of
the first affine space to `Y`. -/
theorem IsCellularCover.induction (h : IsCellularCover φ b)
    {P : ∀ {Y : Scheme.{u}}, (Y ⟶ X) → (𝔸(J; S) ⟶ Y) → Prop}
    (h₀ : ∀ {Y : Scheme.{u}} (j : Y ⟶ X) (v : 𝔸(J; S) ⟶ Y) [IsIso v], v ≫ j = φ b → P j v)
    (h₁ : ∀ {U V Y : Scheme.{u}} (j : Y ⟶ X) (i : U ⟶ Y) (v : 𝔸(J; S) ⟶ U) (σ : κ)
      (w : 𝔸(J; S) ⟶ Y) (i' : V ⟶ 𝔸(J; S)) (w' : V ⟶ U) [IsOpenImmersion j] [IsOpenImmersion i]
      [IsOpenImmersion w] [IsOpenImmersion i'] (A : Set J), w ≫ j = φ σ → IsPullback w' i' i w →
      (∀ y, y ∈ Set.range i ∨ y ∈ Set.range w) → A.Nonempty →
      (∀ x, x ∈ Set.range i' ↔ ∃ a ∈ A, x ∈ 𝔸(J; S).basicOpen (AffineSpace.coord S a)) →
      P (i ≫ j) v → P j (v ≫ i)) : P (𝟙 X) (φ b) := by
  refine h (fun O => ∀ (Y : Scheme.{u}) (j : Y ⟶ X) [IsOpenImmersion j] (v : 𝔸(J; S) ⟶ Y),
    j.opensRange = O → v ≫ j = φ b → P j v) ?_ ?_ X (𝟙 X) (φ b) (Scheme.Hom.opensRange_of_isIso _)
    (Category.comp_id _)
  · intro Y j _ v hj hv
    have : IsOpenImmersion (v ≫ j) := hv ▸ inferInstance
    have : IsOpenImmersion v := .of_comp v j
    have : IsIso v := isIso_of_isOpenImmersion_of_opensRange_eq_top _ <| top_unique fun y _ => by
      obtain ⟨x, hx⟩ : j y ∈ (φ b).opensRange := hj ▸ ⟨y, rfl⟩
      exact ⟨x, j.isOpenEmbedding.injective (by rw [← hx, ← hv, Scheme.Hom.comp_apply])⟩
    exact h₀ j v hv
  · intro O σ A hA hO hA' h Y j _ v hj hv
    have hj' : Set.range j = O ⊔ (φ σ).opensRange := by rw [← hj, Scheme.Hom.coe_opensRange]
    let i : O.toScheme ⟶ Y := IsOpenImmersion.lift j O.ι (by
      rw [hj', Scheme.Opens.range_ι]
      exact Set.subset_union_left)
    have hi : i ≫ j = O.ι := IsOpenImmersion.lift_fac _ _ _
    let w : 𝔸(J; S) ⟶ Y := IsOpenImmersion.lift j (φ σ) (by
      rw [hj']
      exact Set.subset_union_right)
    have hw : w ≫ j = φ σ := IsOpenImmersion.lift_fac _ _ _
    let v' : 𝔸(J; S) ⟶ O.toScheme := IsOpenImmersion.lift O.ι (φ b) (by
      rw [Scheme.Opens.range_ι]
      exact hO)
    have hv' : v' ≫ O.ι = φ b := IsOpenImmersion.lift_fac _ _ _
    obtain rfl : v' ≫ i = v := (cancel_mono j).1 (by rw [Category.assoc, hi, hv', hv])
    have : IsOpenImmersion (i ≫ j) := hi ▸ inferInstance
    have : IsOpenImmersion i := .of_comp i j
    have : IsOpenImmersion (w ≫ j) := hw ▸ inferInstance
    have : IsOpenImmersion w := .of_comp w j
    refine h₁ j i v' σ w (φ σ ⁻¹ᵁ O).ι (φ σ ∣_ O) A hw
      (isPullback_of_mono j hi hw (isPullback_morphismRestrict (φ σ) O)) (fun y => ?_) hA
      (fun x => ?_) (hi ▸ h _ O.ι v' O.opensRange_ι hv')
    · obtain hy | ⟨x, hx⟩ : j y ∈ O ⊔ (φ σ).opensRange := hj ▸ ⟨y, rfl⟩
      · obtain ⟨x, hx⟩ : j y ∈ Set.range O.ι := O.range_ι.symm ▸ hy
        exact Or.inl ⟨x, j.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hi, hx])⟩
      · exact Or.inr ⟨x, j.isOpenEmbedding.injective (by rw [← Scheme.Hom.comp_apply, hw, hx])⟩
    · rw [← hA', Scheme.Opens.range_ι]
      rfl

section Extension

variable {K K' : AdicComplex ℓ X}

/-- The inverse image of a complex along a composition, up to isomorphism. -/
theorem nonempty_pullback_iso {U Y : Scheme.{u}} (i : U ⟶ Y) (j : Y ⟶ X) {j' : U ⟶ X}
    (h : i ≫ j = j') {L : AdicComplex ℓ Y} (e : Nonempty (L ≅ (AdicComplex.pullback ℓ j).obj K)) :
    Nonempty ((AdicComplex.pullback ℓ i).obj L ≅ (AdicComplex.pullback ℓ j').obj K) := by
  subst h
  obtain ⟨e⟩ := e
  exact ⟨(AdicComplex.pullback ℓ i).mapIso e ≪≫ (AdicComplex.pullbackComp ℓ i j).app K⟩

variable [IsLocallyNoetherian X]

/-- Morphisms of complexes extend from the first member of a cellular cover if they extend from the
complements of coordinate subspaces. -/
theorem IsCellularCover.surjective_map (h : IsCellularCover φ b)
    (hs : ∀ σ {V : Scheme.{u}} (i : V ⟶ 𝔸(J; S)) [IsOpenImmersion i] (A : Set J), A.Nonempty →
      (∀ x, x ∈ Set.range i ↔ ∃ a ∈ A, x ∈ 𝔸(J; S).basicOpen (AffineSpace.coord S a)) →
      Function.Surjective ((AdicComplex.pullback ℓ i).map : ((AdicComplex.pullback ℓ (φ σ)).obj K ⟶
        (AdicComplex.pullback ℓ (φ σ)).obj K') → _)) :
    Function.Surjective ((AdicComplex.pullback ℓ (φ b)).map : (K ⟶ K') → _) := by
  refine h.induction (P := fun {Y} j v => ∀ {L L' : AdicComplex ℓ Y},
    Nonempty (L ≅ (AdicComplex.pullback ℓ j).obj K) →
    Nonempty (L' ≅ (AdicComplex.pullback ℓ j).obj K') →
    Function.Surjective ((AdicComplex.pullback ℓ v).map : (L ⟶ L') → _)) ?_ ?_
    ⟨((AdicComplex.pullbackId ℓ).app K).symm⟩ ⟨((AdicComplex.pullbackId ℓ).app K').symm⟩
  · intro Y j v _ _ L L' _ _
    have := (AdicComplex.pullbackPushforwardAdjunction ℓ
      v).isEquivalence_left_of_isEquivalence_right
    exact (AdicComplex.pullback ℓ v).map_surjective
  · intro U V Y j i v σ w i' w' _ _ _ _ A hw sq hY hA hA' h L L' e e'
    have := isLocallyNoetherian_of_isOpenImmersion j
    obtain ⟨f⟩ := nonempty_pullback_iso w j hw e
    obtain ⟨f'⟩ := nonempty_pullback_iso w j hw e'
    refine surjective_map_of_iso (AdicComplex.pullbackComp ℓ v i) ?_
    exact (h (nonempty_pullback_iso i j rfl e) (nonempty_pullback_iso i j rfl e')).comp
      (surjective_pullback_map sq hY (surjective_map_of_retract _ (.ofIso f) (.ofIso f')
        (hs σ i' A hA hA')))

/-- The endomorphisms of a complex that vanish on the first member of a cellular cover are nilpotent
if the endomorphisms on the members are determined on the complements of coordinate subspaces. -/
theorem IsCellularCover.isNilpotent (h : IsCellularCover φ b)
    (hs : ∀ σ {V : Scheme.{u}} (i : V ⟶ 𝔸(J; S)) [IsOpenImmersion i] (A : Set J), A.Nonempty →
      (∀ x, x ∈ Set.range i ↔ ∃ a ∈ A, x ∈ 𝔸(J; S).basicOpen (AffineSpace.coord S a)) →
      Function.Injective ((AdicComplex.pullback ℓ i).map : ((AdicComplex.pullback ℓ (φ σ)).obj K ⟶
        (AdicComplex.pullback ℓ (φ σ)).obj K) → _)) {g : End K}
    (hg : (AdicComplex.pullback ℓ (φ b)).map g = 0) : IsNilpotent g := by
  refine h.induction (P := fun {Y} j v => ∀ {L : AdicComplex ℓ Y},
    Nonempty (L ≅ (AdicComplex.pullback ℓ j).obj K) → ∀ g : End L,
      (AdicComplex.pullback ℓ v).map g = 0 → IsNilpotent g) ?_ ?_
    ⟨((AdicComplex.pullbackId ℓ).app K).symm⟩ g hg
  · intro Y j v _ _ L _ g hg
    have := (AdicComplex.pullbackPushforwardAdjunction ℓ
      v).isEquivalence_left_of_isEquivalence_right
    exact ⟨1, (pow_one g).trans ((AdicComplex.pullback ℓ v).map_injective
      (hg.trans (Functor.map_zero _ _ _).symm))⟩
  · intro U V Y j i v σ w i' w' _ _ _ _ A hw sq hY hA hA' h L e g hg
    have := isLocallyNoetherian_of_isOpenImmersion j
    obtain ⟨f⟩ := nonempty_pullback_iso w j hw e
    let e₀ : AdicComplex.pullback ℓ i ⋙ AdicComplex.pullback ℓ w' ≅
        AdicComplex.pullback ℓ w ⋙ AdicComplex.pullback ℓ i' :=
      AdicComplex.pullbackComp ℓ w' i ≪≫ eqToIso (congrArg _ sq.w) ≪≫
        (AdicComplex.pullbackComp ℓ i' w).symm
    refine (isOpenUnion sq hY).isNilpotent e₀
      (injective_map_of_retract _ (.ofIso f) (.ofIso f) (hs σ i' A hA hA')) (h
        (nonempty_pullback_iso i j rfl e) _ ?_)
    rw [← cancel_epi ((AdicComplex.pullbackComp ℓ v i).inv.app L), comp_zero]
    refine ((AdicComplex.pullbackComp ℓ v i).inv.naturality g).symm.trans ?_
    rw [hg, zero_comp]

end Extension

end ComparisonTheorems.GeometricCanonicalBasis
