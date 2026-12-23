import Canon.Lemmas.GeometricCanonicalBasis.CompactificationImage
import Canon.Lemmas.GeometricCanonicalBasis.ExtendByZeroComp

/-!
# Direct images with compact support

Let `f : X ⟶ S` be a morphism to a scheme of finite type over a field. A compactification of `f` is
a scheme `P` that is good over `S` and contains `X` as an open subscheme. We define the direct image
with compact support along `f` as the direct image of the extension by zero to `P`. On constructible
complexes it does not depend on `P`.

## Main definitions

* `Compactification`: compactifications of a morphism.
* `IsCompactifiable`: morphisms that have a compactification.
* `AdicComplex.lowerShriek`: the direct image with compact support.

## Main results

* `Compactification.nonempty_lowerShriek_iso`: every compactification computes the direct image with
  compact support.
* `nonempty_lowerShriek_iso_extendByZero`: for open immersions it is the extension by zero.
* `nonempty_lowerShriek_iso_pushforward`: for good morphisms it is the direct image.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] {X S : Scheme.{u}} (f : X ⟶ S)

/-- A compactification of `f : X ⟶ S`. -/
structure Compactification where
  /-- The scheme that contains `X`. -/
  scheme : Scheme.{u}
  /-- The inclusion of `X`. -/
  ι : X ⟶ scheme
  /-- The morphism to `S`. -/
  π : scheme ⟶ S
  isOpenImmersion : IsOpenImmersion ι
  quasiCompact : QuasiCompact ι
  isGood : IsGood ℓ k π
  ι_π : ι ≫ π = f

variable {ℓ k f} in
instance (c : Compactification ℓ k f) : IsOpenImmersion c.ι := c.isOpenImmersion

variable {ℓ k f} in
instance (c : Compactification ℓ k f) : QuasiCompact c.ι := c.quasiCompact

/-- A morphism is compactifiable if it has a compactification and its target is of finite type over
`k`. -/
class IsCompactifiable : Prop where
  nonempty_compactification : Nonempty (Compactification ℓ k f)
  exists_locallyOfFiniteType : ∃ s : S ⟶ Spec (.of k), LocallyOfFiniteType s ∧ QuasiCompact s

variable {ℓ k f} in
/-- The direct image of the extension by zero to a compactification. -/
noncomputable def Compactification.lowerShriek (c : Compactification ℓ k f) :
    AdicComplex ℓ X ⥤ AdicComplex ℓ S :=
  AdicComplex.extendByZero ℓ c.ι ⋙ AdicComplex.pushforward ℓ c.π

/-- The direct image with compact support. -/
noncomputable def AdicComplex.lowerShriek [h : IsCompactifiable ℓ k f] :
    AdicComplex ℓ X ⥤ AdicComplex ℓ S :=
  h.nonempty_compactification.some.lowerShriek

section Instances

variable {ℓ k f}

noncomputable instance (c : Compactification ℓ k f) : c.lowerShriek.CommShift ℤ :=
  inferInstanceAs ((AdicComplex.extendByZero ℓ c.ι ⋙ AdicComplex.pushforward ℓ c.π).CommShift ℤ)

instance (c : Compactification ℓ k f) : c.lowerShriek.IsTriangulated :=
  inferInstanceAs (AdicComplex.extendByZero ℓ c.ι ⋙ AdicComplex.pushforward ℓ c.π).IsTriangulated

instance (c : Compactification ℓ k f) : c.lowerShriek.Linear (PadicAlgCl ℓ) := by
  have := linear_of_adjunction (PadicAlgCl ℓ) (AdicComplex.extendByZeroAdjunction ℓ c.ι)
  exact inferInstanceAs ((AdicComplex.extendByZero ℓ c.ι ⋙ AdicComplex.pushforward ℓ c.π).Linear _)

instance [h : IsCompactifiable ℓ k f] (c : Compactification ℓ k f) :
    KeepsConstructible c.lowerShriek := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  have := c.isGood.keepsConstructible s
  exact inferInstanceAs
    (KeepsConstructible (AdicComplex.extendByZero ℓ c.ι ⋙ AdicComplex.pushforward ℓ c.π))

end Instances

variable [h : IsCompactifiable ℓ k f]

noncomputable instance : (AdicComplex.lowerShriek ℓ k f).CommShift ℤ :=
  inferInstanceAs (h.nonempty_compactification.some.lowerShriek.CommShift ℤ)

instance : (AdicComplex.lowerShriek ℓ k f).IsTriangulated :=
  inferInstanceAs h.nonempty_compactification.some.lowerShriek.IsTriangulated

instance : (AdicComplex.lowerShriek ℓ k f).Linear (PadicAlgCl ℓ) :=
  inferInstanceAs (h.nonempty_compactification.some.lowerShriek.Linear _)

instance : KeepsConstructible (AdicComplex.lowerShriek ℓ k f) :=
  inferInstanceAs (KeepsConstructible h.nonempty_compactification.some.lowerShriek)

variable {ℓ k f}

/-- Every compactification computes the direct image with compact support. -/
theorem Compactification.nonempty_lowerShriek_iso (c : Compactification ℓ k f) :
    Nonempty (restrictConstructible (AdicComplex.lowerShriek ℓ k f) ≅
      restrictConstructible c.lowerShriek) := by
  obtain ⟨s, _, _⟩ := h.exists_locallyOfFiniteType
  let c₀ := h.nonempty_compactification.some
  have := c.isGood.keepsConstructible s
  have := c₀.isGood.keepsConstructible s
  exact AdicComplex.nonempty_extendByZero_iso (c₀.ι_π.trans c.ι_π.symm) c₀.isGood c.isGood s

/-- For an open immersion the direct image with compact support is the extension by zero. -/
theorem nonempty_lowerShriek_iso_extendByZero [IsOpenImmersion f] [QuasiCompact f] :
    Nonempty (restrictConstructible (AdicComplex.lowerShriek ℓ k f) ≅
      restrictConstructible (AdicComplex.extendByZero ℓ f)) := by
  obtain ⟨e⟩ := Compactification.nonempty_lowerShriek_iso (ℓ := ℓ) (k := k) (f := f)
    ⟨S, f, 𝟙 S, ‹_›, ‹_›, .of_isClosedImmersion _, Category.comp_id f⟩
  exact ⟨e ≪≫ restrictConstructibleIso (Functor.whiskerLeft (AdicComplex.extendByZero ℓ f)
    (AdicComplex.pushforwardId ℓ).hom) fun K _ ↦ inferInstanceAs
      (IsIso ((AdicComplex.pushforwardId ℓ).hom.app ((AdicComplex.extendByZero ℓ f).obj K)))⟩

/-- For a good morphism the direct image with compact support is the direct image. -/
theorem nonempty_lowerShriek_iso_pushforward (hf : IsGood ℓ k f)
    [KeepsConstructible (AdicComplex.pushforward ℓ f)] :
    Nonempty (restrictConstructible (AdicComplex.lowerShriek ℓ k f) ≅
      restrictConstructible (AdicComplex.pushforward ℓ f)) := by
  obtain ⟨e⟩ := Compactification.nonempty_lowerShriek_iso (f := f)
    ⟨X, 𝟙 X, f, inferInstance, inferInstance, hf, Category.id_comp f⟩
  exact ⟨e ≪≫ restrictConstructibleIso (Functor.whiskerRight (AdicComplex.extendByZeroId ℓ X).hom
    (AdicComplex.pushforward ℓ f)) fun K _ ↦ inferInstanceAs
      (IsIso ((AdicComplex.pushforward ℓ f).map ((AdicComplex.extendByZeroId ℓ X).hom.app K)))⟩

end ComparisonTheorems.GeometricCanonicalBasis
