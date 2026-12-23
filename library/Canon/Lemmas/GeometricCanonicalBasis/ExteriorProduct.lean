import Canon.Lemmas.GeometricCanonicalBasis.InductionSquare
import Canon.Lemmas.GeometricCanonicalBasis.Kunneth

/-!
# Products of direct images of constant sheaves

Let `P` be the fibre product over `S` of the inverse images on `S` of two schemes `X` and `Y`, which
are proper over their bases. The direct image on `S` of the constant sheaf of `P` is the tensor
product of the inverse images of the direct images of the constant sheaves of `X` and `Y`.

## Main results

* `IsGood.isTensorProduct_pullback`
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

/-- Two morphisms `f : X ⟶ A` and `f' : Y ⟶ B` and two morphisms from `S` to `A` and `B` have a
fibre product. -/
theorem exists_product {C : Type*} [Category C] [Limits.HasPullbacks C] {X Y S A B : C} (f : X ⟶ A)
    (g : S ⟶ A) (f' : Y ⟶ B) (g' : S ⟶ B) :
    ∃ (P : C) (α : P ⟶ X) (β : P ⟶ Y) (c : P ⟶ S), α ≫ f = c ≫ g ∧ β ≫ f' = c ≫ g' ∧
      ∀ ⦃T : C⦄ (x : T ⟶ X) (y : T ⟶ Y) (z : T ⟶ S), x ≫ f = z ≫ g → y ≫ f' = z ≫ g' →
        ∃! l : T ⟶ P, l ≫ α = x ∧ l ≫ β = y ∧ l ≫ c = z := by
  have h := IsPullback.of_hasPullback f g
  have h' := IsPullback.of_hasPullback f' g'
  have h'' := IsPullback.of_hasPullback (Limits.pullback.snd f g) (Limits.pullback.snd f' g')
  exact ⟨_, _, _, _, by rw [Category.assoc, h.w, Category.assoc],
    by rw [Category.assoc, h'.w, ← Category.assoc, ← h''.w],
    fun T x y z => existsUnique_of_isPullback h h' h''⟩

/-- The product over `S` of two fibre products `X ×_A S` and `Y ×_B S`. -/
theorem isPullback_lift {C : Type*} [Category C] {X Y X' Y' S P A B : C} {f : X ⟶ A}
    {g : S ⟶ A} {f' : Y ⟶ B} {g' : S ⟶ B} {a : X' ⟶ X} {a' : X' ⟶ S} {b : Y' ⟶ Y} {b' : Y' ⟶ S}
    (h : IsPullback a a' f g) (h' : IsPullback b b' f' g') {α : P ⟶ X} {β : P ⟶ Y} {c : P ⟶ S}
    (hα : α ≫ f = c ≫ g) (hβ : β ≫ f' = c ≫ g')
    (hP : ∀ ⦃T : C⦄ (x : T ⟶ X) (y : T ⟶ Y) (z : T ⟶ S), x ≫ f = z ≫ g → y ≫ f' = z ≫ g' →
      ∃! l : T ⟶ P, l ≫ α = x ∧ l ≫ β = y ∧ l ≫ c = z) :
    IsPullback (h.lift α c hα) (h'.lift β c hβ) a' b' := by
  refine isPullback_of_existsUnique (by simp) fun T x y hxy => ?_
  obtain ⟨l, ⟨h₁, h₂, h₃⟩, hl⟩ := hP (x ≫ a) (y ≫ b) (x ≫ a') (by simp [h.w]) (by simp [hxy, h'.w])
  refine ⟨l, ⟨h.hom_ext (by simpa) (by simpa), h'.hom_ext (by simpa) (by simpa [← hxy])⟩, ?_⟩
  rintro l' ⟨rfl, rfl⟩
  exact hl l' (by simp)

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [IsAlgClosed k]
  {X Y A B S P : Scheme.{u}}

/-- The tensor product of the inverse images of two shifted direct images of constant sheaves is a
shifted direct image of the constant sheaf of the fibre product. -/
theorem IsGood.isTensorProduct_pullback {f : X ⟶ A} {f' : Y ⟶ B} (hf : IsGood ℓ k f)
    (hf' : IsGood ℓ k f') {g : S ⟶ A} {g' : S ⟶ B} (a : A ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    [QuasiCompact a] (b : B ⟶ Spec (.of k)) [LocallyOfFiniteType b] [QuasiCompact b]
    [LocallyOfFiniteType g] [QuasiCompact g] [LocallyOfFiniteType g'] [QuasiCompact g'] {α : P ⟶ X}
    {β : P ⟶ Y} {c : P ⟶ S} (hα : α ≫ f = c ≫ g) (hβ : β ≫ f' = c ≫ g')
    (hP : ∀ ⦃T : Scheme.{u}⦄ (x : T ⟶ X) (y : T ⟶ Y) (z : T ⟶ S),
      x ≫ f = z ≫ g → y ≫ f' = z ≫ g' → ∃! l : T ⟶ P, l ≫ α = x ∧ l ≫ β = y ∧ l ≫ c = z) {n n' : ℤ}
    {K : AdicComplex ℓ A} {K' : AdicComplex ℓ B}
    (e : K ≅ ((AdicComplex.pushforward ℓ f).obj (.constant ℓ X))⟦n⟧)
    (e' : K' ≅ ((AdicComplex.pushforward ℓ f').obj (.constant ℓ Y))⟦n'⟧) :
    AdicComplex.IsTensorProduct ((AdicComplex.pullback ℓ g).obj K)
      ((AdicComplex.pullback ℓ g').obj K')
      (((AdicComplex.pushforward ℓ c).obj (.constant ℓ P))⟦n + n'⟧) := by
  have h₁ := IsPullback.of_hasPullback f g
  have h₂ := IsPullback.of_hasPullback f' g'
  obtain ⟨i⟩ := hf.nonempty_pullback_iso h₁ a
  obtain ⟨i'⟩ := hf'.nonempty_pullback_iso h₂ b
  have hp := MorphismProperty.of_isPullback (P := @IsGood ℓ _ k _) h₁ hf
  have hq := MorphismProperty.of_isPullback (P := @IsGood ℓ _ k _) h₂ hf'
  have h := hp.isTensorProduct_pushforward hq (isPullback_lift h₁ h₂ hα hβ hP) (g ≫ a)
    (h₁.lift_snd _ _ _)
  have key {X Y : Scheme.{u}} (g : Y ⟶ X) {K K' : AdicComplex ℓ X} {L : AdicComplex ℓ Y} (n : ℤ)
      (e : K ≅ K'⟦n⟧) (f : (AdicComplex.pullback ℓ g).obj K' ≅ L) :
      L⟦n⟧ ≅ (AdicComplex.pullback ℓ g).obj K :=
    (shiftFunctor _ n).mapIso f.symm ≪≫
      (((AdicComplex.pullback ℓ g).commShiftIso n).app K').symm ≪≫
        (AdicComplex.pullback ℓ g).mapIso e.symm
  exact ((h.shift n).symm.shift n').symm.of_iso (key g n e i) (key g' n' e' i')
    (shiftAdd _ _ _).symm

end ComparisonTheorems.GeometricCanonicalBasis
