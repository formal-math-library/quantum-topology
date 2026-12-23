import Canon.Lemmas.Bicategory.DirectSum.Family
import Canon.Lemmas.Bicategory.DirectSum.Whiskering
import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential

/-!
# Products of finite families of objects of linear 2-categories

Direct sums of objects of a linear 2-category are products, and strict linear 2-functors preserve
them.

## Main definitions

* `AreJointlyFaithful π`: composition with the 1-morphisms `π` is faithful;
* `AreProjections π`: the 1-morphisms `π` to a family of objects are the projections of a product.
-/

universe w v v₁ u

open CategoryTheory Bicategory Limits HigherFusion

namespace FurtherProofs

section

variable {B : Type u} [Bicategory.{w, v} B] {I J : Type*} {L : I → B} {M : J → B} {x y : B}

/-- Composition with a family of 1-morphisms is faithful on 2-morphisms. -/
def AreJointlyFaithful (π : ∀ s, x ⟶ L s) : Prop :=
  ∀ {a : B} {f g : a ⟶ x} {η θ : f ⟶ g}, (∀ s, η ▷ π s = θ ▷ π s) → η = θ

/-- The 1-morphisms to a family of objects are the projections of a product. -/
structure AreProjections (π : ∀ s, x ⟶ L s) : Prop where
  /-- They are jointly faithful on 2-morphisms. -/
  ext : AreJointlyFaithful π
  /-- They are jointly full on isomorphisms. -/
  exists_iso {a : B} {f g : a ⟶ x} (γ : ∀ s, f ≫ π s ≅ g ≫ π s) :
    ∃ η : f ≅ g, ∀ s, η.hom ▷ π s = (γ s).hom
  /-- Families of 1-morphisms factor. -/
  exists_lift {a : B} (ρ : ∀ s, a ⟶ L s) : ∃ f : a ⟶ x, ∀ s, Nonempty (f ≫ π s ≅ ρ s)

namespace AreProjections

/-- The index set may be replaced. -/
theorem of_comp (e : J ≃ I) {π : ∀ s, x ⟶ L s} (h : AreProjections fun j => π (e j)) :
    AreProjections π where
  ext h' := h.ext fun j => h' (e j)
  exists_iso γ := by
    obtain ⟨η, hη⟩ := h.exists_iso fun j => γ (e j)
    exact ⟨η, e.surjective.forall.2 hη⟩
  exists_lift ρ := by
    obtain ⟨f, hf⟩ := h.exists_lift fun j => ρ (e j)
    exact ⟨f, e.surjective.forall.2 hf⟩

/-- 1-morphisms of products that are compatible with equivalences of the factors are
equivalences. -/
theorem isEquivalence {π : ∀ s, x ⟶ L s} {ρ : ∀ t, y ⟶ M t} (hπ : AreProjections π)
    (hρ : AreProjections ρ) (σ : I ≃ J) (e : ∀ s, L s ⟶ M (σ s))
    (he : ∀ s, Bicategory.IsEquivalence (e s)) (f : x ⟶ y)
    (n : ∀ s, Nonempty (π s ≫ e s ≅ f ≫ ρ (σ s))) : Bicategory.IsEquivalence f := by
  choose e' u c using he
  obtain ⟨g, hg⟩ := hπ.exists_lift fun s => ρ (σ s) ≫ e' s
  have h₁ (s : I) : 𝟙 x ≫ π s ≅ (f ≫ g) ≫ π s :=
    λ_ _ ≪≫ (ρ_ _).symm ≪≫ whiskerLeftIso (π s) (u s).some ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (n s).some (e' s) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso f (hg s).some.symm ≪≫
        (α_ _ _ _).symm
  have h₂ : ∀ t, Nonempty ((g ≫ f) ≫ ρ t ≅ 𝟙 y ≫ ρ t) := σ.surjective.forall.2 fun s =>
    ⟨α_ _ _ _ ≪≫ whiskerLeftIso g (n s).some.symm ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (hg s).some (e s) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (c s).some ≪≫ ρ_ _ ≪≫
        (λ_ _).symm⟩
  exact ⟨g, ⟨(hπ.exists_iso h₁).choose⟩, ⟨(hρ.exists_iso fun t => (h₂ t).some).choose⟩⟩

end AreProjections

variable [∀ a b : B, Preadditive (a ⟶ b)] [IsLocallyAdditive B]

theorem areProjections_familyDirectSum {n : Type} [Fintype n] {z : n → B}
    (S : FamilyDirectSum z) : AreProjections S.π where
  ext := S.eq_of_whiskerRight
  exists_iso γ := by
    obtain ⟨η, h⟩ := S.exists_whiskerRightIso γ
    exact ⟨η, fun j => congrArg Iso.hom (h j)⟩
  exists_lift := exists_comp_iso_of_orthogonal S.π S.incl (fun j => ⟨S.unit j⟩) S.orth

/-- A product of two objects is a direct sum. -/
theorem nonempty_binaryDirectSum_of_product {x₁ x₂ x : B} (π₁ : x ⟶ x₁) (π₂ : x ⟶ x₂)
    (hlift : ∀ {a : B} (f₁ : a ⟶ x₁) (f₂ : a ⟶ x₂),
      ∃ f : a ⟶ x, Nonempty (f ≫ π₁ ≅ f₁) ∧ Nonempty (f ≫ π₂ ≅ f₂))
    (hiso : ∀ {a : B} (f g : a ⟶ x), (f ≫ π₁ ≅ g ≫ π₁) → (f ≫ π₂ ≅ g ≫ π₂) →
      Nonempty (f ≅ g)) : Nonempty (BinaryDirectSum x₁ x₂) := by
  have (a b : B) : HasBinaryBiproducts (a ⟶ b) := hasBinaryBiproducts_of_finite_biproducts _
  obtain ⟨z₁₂, hz₁₂⟩ := HasZeroObject.zero (C := x₁ ⟶ x₂)
  obtain ⟨z₂₁, hz₂₁⟩ := HasZeroObject.zero (C := x₂ ⟶ x₁)
  obtain ⟨ι₁, ⟨e₁⟩, ⟨i₁₂⟩⟩ := hlift (𝟙 x₁) z₁₂
  obtain ⟨ι₂, ⟨i₂₁⟩, ⟨e₂⟩⟩ := hlift z₂₁ (𝟙 x₂)
  have h₁₂ : IsZero (ι₁ ≫ π₂) := hz₁₂.of_iso i₁₂
  have h₂₁ : IsZero (ι₂ ≫ π₁) := hz₂₁.of_iso i₂₁
  have hr := @IsLocallyAdditive.add_whiskerRight B _ _ _
  let c := BinaryBiproduct.bicone (π₁ ≫ ι₁) (π₂ ≫ ι₂)
  have k₁ : c.pt ≫ π₁ ≅ 𝟙 x ≫ π₁ :=
    biprodWhiskerRightIso hr _ _ π₁ ≪≫
      (isoBiprodZero ((isZero_comp_of_right π₂ h₂₁).of_iso (α_ _ _ _))).symm ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso π₁ e₁ ≪≫ ρ_ _ ≪≫ (λ_ _).symm
  have k₂ : c.pt ≫ π₂ ≅ 𝟙 x ≫ π₂ :=
    biprodWhiskerRightIso hr _ _ π₂ ≪≫ biprod.braiding _ _ ≪≫
      (isoBiprodZero ((isZero_comp_of_right π₁ h₁₂).of_iso (α_ _ _ _))).symm ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso π₂ e₂ ≪≫ ρ_ _ ≪≫ (λ_ _).symm
  obtain ⟨e⟩ := hiso c.pt (𝟙 x) k₁ k₂
  exact ⟨⟨x, ι₁, ι₂, π₁, π₂, e₁, e₂, h₁₂, h₂₁, c, BinaryBiproduct.isBilimit _ _, e⟩⟩

/-- A locally additive 2-category with products of finite families has direct sums. -/
theorem hasFiniteDirectSums_of_projections
    (h : ∀ (I : Type v₁) [Finite I] (L : I → B), ∃ (x : B) (π : ∀ s, x ⟶ L s), AreProjections π) :
    HasFiniteDirectSums B where
  exists_isZero := by
    obtain ⟨x, π, h⟩ := h PEmpty PEmpty.elim
    exact ⟨x, (IsZero.iff_id_eq_zero _).2 (h.ext PEmpty.rec)⟩
  nonempty_binaryDirectSum x₁ x₂ := by
    obtain ⟨x, π, h⟩ := h (ULift Bool) fun s => cond s.down x₁ x₂
    refine nonempty_binaryDirectSum_of_product (π ⟨true⟩) (π ⟨false⟩) (fun {a} f₁ f₂ => ?_)
      fun {a} f g e₁ e₂ => ?_
    · obtain ⟨f, hf⟩ := h.exists_lift (a := a) fun s => match s with
        | ⟨true⟩ => f₁
        | ⟨false⟩ => f₂
      exact ⟨f, hf ⟨true⟩, hf ⟨false⟩⟩
    · obtain ⟨e, -⟩ := h.exists_iso (f := f) (g := g) fun s => match s with
        | ⟨true⟩ => e₁
        | ⟨false⟩ => e₂
      exact ⟨e⟩

end

variable {k : Type w} [Field k] {B : LinearTwoCat.{w, u} k}

/-- Finite families of objects have products that are preserved by strict linear 2-functors. -/
theorem exists_areProjections [HasFiniteDirectSums B.Obj] {I : Type*} [Finite I] (L : I → B) :
    ∃ (x : B) (π : ∀ s, x ⟶ L s), AreProjections π ∧ ∀ {C : LinearTwoCat.{w, u} k} {F : B → C}
      (Φ : LinearTwoFun B C F) [IsLocallyAdditive C.Obj],
        AreProjections fun s => (Φ.map _ _).obj (π s) := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin I
  obtain ⟨S⟩ := FamilyDirectSum.exists_of_hasFiniteDirectSums B.Obj (Fin n) fun j => L (e.symm j)
  let π : ∀ s, S.pt ⟶ L s := Equiv.piCongrLeft (fun s => S.pt ⟶ L s) e.symm S.π
  have h (j : Fin n) : π (e.symm j) = S.π j := Equiv.piCongrLeft_apply_apply _ _ _ _
  refine ⟨S.pt, π, .of_comp e.symm ?_, fun {C F} Φ _ => .of_comp e.symm ?_⟩
  · simp only [h]
    exact areProjections_familyDirectSum S
  · simp only [h]
    exact areProjections_familyDirectSum (S.map (ShortProofs.WeakEquivalence.toPseudofunctor Φ)
      fun a b => (Φ.linear a b).1)

end FurtherProofs
