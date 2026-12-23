import Canon.Lemmas.GeometricCanonicalBasis.AffineCohomology
import Canon.Lemmas.GeometricCanonicalBasis.CompactificationImage
import Canon.Lemmas.GeometricCanonicalBasis.PavedImage
import Canon.Lemmas.GeometricCanonicalBasis.ProjectiveTower
import Canon.Lemmas.GeometricCanonicalBasis.SectionPurity

/-!
# Morphisms between direct images of constant sheaves

Let `q : X ⟶ Y` and `q' : H ⟶ Y` be morphisms of schemes, where `q` is good. Suppose that the fibre
product is paved by affine spaces, each of them over an affine space that is open in `H`. Then the
pieces count the morphisms from the direct image of the constant sheaf of `X` to the shifts of the
direct image of the constant sheaf of `H`. A piece of dimension `e` over an open affine space of
dimension `d` gives one morphism, to the shift by `2 (d - e)`.

## Main results

* `nonempty_hom_cell_equiv`: a single piece.
* `finrank_hom_pushforward_constant`: the dimensions.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {X Y Z H S T W P : Scheme.{u}}

section Graph

variable {E D : Type u}

/-- The graph of a morphism between affine spaces over `S` is a section of an affine space over the
source, and this affine space is also one over the target. -/
theorem exists_graph (φ : 𝔸(E; S) ⟶ 𝔸(D; S)) (h : φ ≫ 𝔸(D; S) ↘ S = 𝔸(E; S) ↘ S) :
    ∃ (γ : 𝔸(E; S) ⟶ 𝔸(D; 𝔸(E; S))) (e : 𝔸(D; 𝔸(E; S)) ≅ 𝔸(E; 𝔸(D; S))),
      γ ≫ 𝔸(D; 𝔸(E; S)) ↘ 𝔸(E; S) = 𝟙 _ ∧ γ ≫ e.hom ≫ 𝔸(E; 𝔸(D; S)) ↘ 𝔸(D; S) = φ := by
  let e := (AffineSpace.isPullback_map (n := D) (𝔸(E; S) ↘ S)).isoIsPullback _ _
    (AffineSpace.isPullback_map (n := E) (𝔸(D; S) ↘ S)).flip
  refine ⟨AffineSpace.homOfVector (𝟙 _) fun d => φ.appTop (AffineSpace.coord S d), e,
    AffineSpace.homOfVector_over _ _, ?_⟩
  rw [IsPullback.isoIsPullback_hom_fst]
  refine AffineSpace.hom_ext ?_ fun d => ?_
  · rw [Category.assoc, AffineSpace.map_over, AffineSpace.homOfVector_over_assoc, h,
      Category.id_comp]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
      AffineSpace.homOfVector_appTop_coord]

end Graph

/-- Let `X` be open in a scheme `T` and closed in an open subscheme `W` of a scheme `P`, where `T`
and `P` are good over `H`. Then the direct images to `H` of extensions by zero from `X` to `T` and
to `P` agree. -/
theorem nonempty_pushforward_iso {j : X ⟶ T} {t : T ⟶ H} [IsOpenImmersion j] [QuasiCompact j]
    {a : X ⟶ W} {i : W ⟶ P} {p : P ⟶ H} [IsClosedImmersion a] [IsOpenImmersion i] [QuasiCompact i]
    (w : j ≫ t = a ≫ i ≫ p) (ht : IsGood ℓ k t) (hp : IsGood ℓ k p) (s : H ⟶ Spec (.of k))
    [LocallyOfFiniteType s] [QuasiCompact s] {K : AdicComplex ℓ X} (hK : K.IsConstructible) :
    Nonempty ((AdicComplex.pushforward ℓ t).obj ((AdicComplex.extendByZero ℓ j).obj K) ≅
      (AdicComplex.pushforward ℓ p).obj
        ((AdicComplex.extendByZero ℓ i).obj ((AdicComplex.pushforward ℓ a).obj K))) := by
  have := hp.isProper
  have := isNoetherian_of_finiteType (p ≫ s)
  let f := a ≫ i
  have : TopologicalSpace.NoetherianSpace X := f.isEmbedding.isInducing.noetherianSpace
  have : QuasiCompact f := quasiCompact_of_noetherianSpace_source f
  have : QuasiCompact f.toImage := quasiCompact_of_noetherianSpace_source _
  have sq : IsPullback f.toImage a f.imageι i := isPullback_of_isClosedImmersion f.toImage_imageι
  have hf : IsGood ℓ k f.imageι := .of_isClosedImmersion _
  have := AdicComplex.isIso_exchange sq hf (p ≫ s) hK
  obtain ⟨e⟩ := AdicComplex.nonempty_iso_of_isGood (j' := f.toImage) (p' := f.imageι ≫ p)
    (by rw [Scheme.Hom.toImage_imageι_assoc, w, Category.assoc]) ht
    (MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _ hf hp) s hK
  exact ⟨e ≪≫ (AdicComplex.pushforwardComp ℓ f.imageι p).symm.app _ ≪≫
    (AdicComplex.pushforward ℓ p).mapIso (asIso ((AdicComplex.exchange sq).app K)).symm⟩

/-- **The direct image of a cell.** Let `T` be good over `H`, and let an affine space `𝔸(E; k)` be
open in `T` and lie over an affine space `𝔸(D; k)` that is open in `H`. The morphisms to the shifts
of the constant sheaf of `H` from the direct image of the constant sheaf of `𝔸(E; k)`, extended by
zero to `T`, are the cohomology classes of `𝔸(E; k)`, shifted by twice the difference of the
dimensions. -/
theorem nonempty_hom_cell_equiv [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0) {E D : Type u} [Finite E]
    [Finite D] {t : T ⟶ H} (ht : IsGood ℓ k t) (x : H ⟶ Spec (.of k)) [LocallyOfFiniteType x]
    [QuasiCompact x] (j : 𝔸(E; Spec (.of k)) ⟶ T) [IsOpenImmersion j] [QuasiCompact j]
    (χ : 𝔸(D; Spec (.of k)) ⟶ H) [IsOpenImmersion χ]
    (φ : 𝔸(E; Spec (.of k)) ⟶ 𝔸(D; Spec (.of k)))
    (h₁ : φ ≫ 𝔸(D; Spec (.of k)) ↘ Spec (.of k) = 𝔸(E; Spec (.of k)) ↘ Spec (.of k))
    (h₂ : φ ≫ χ = j ≫ t) (m : ℤ) :
    Nonempty (((AdicComplex.pushforward ℓ t).obj ((AdicComplex.extendByZero ℓ j).obj
        (AdicComplex.constant ℓ _)) ⟶ (AdicComplex.constant ℓ H)⟦m⟧) ≃ₗ[PadicAlgCl ℓ]
      (AdicComplex.constant ℓ 𝔸(E; Spec (.of k)) ⟶ (AdicComplex.constant ℓ _)⟦m + 2 * (Nat.card E -
        Nat.card D : ℤ)⟧)) := by
  obtain ⟨γ, e, hγ, he⟩ := exists_graph φ h₁
  let r := 𝔸(D; 𝔸(E; Spec (.of k))) ↘ 𝔸(E; Spec (.of k))
  obtain ⟨P, p, i, _, hi, hp⟩ := exists_tower hℓ χ E
  have := hp.isGood.isProper
  have := isNoetherian_of_finiteType (p ≫ x)
  have : IsClosedImmersion (γ ≫ r) := hγ ▸ inferInstance
  have : IsClosedImmersion γ := .of_comp γ r
  let J := e.hom ≫ i
  have : TopologicalSpace.NoetherianSpace 𝔸(D; 𝔸(E; Spec (.of k))) :=
    J.isEmbedding.isInducing.noetherianSpace
  have : QuasiCompact J := quasiCompact_of_noetherianSpace_source J
  have w : j ≫ t = γ ≫ J ≫ p := by
    rw [← h₂, Category.assoc, hi, ← he]
    simp
  obtain ⟨e₁⟩ := nonempty_pushforward_iso w ht hp.isGood x (isConstructible_constant (ℓ := ℓ))
  obtain ⟨e₂⟩ := hp.nonempty_hom_equiv x (isConstructible_extendByZero J
    (isConstructible_pushforward_of_isClosedImmersion γ (isConstructible_constant (ℓ := ℓ))))
    (isConstructible_shift (isConstructible_constant (ℓ := ℓ)) m)
  have := LocallyOfFiniteType.isLocallyNoetherian (𝔸(E; Spec (.of k)) ↘ Spec (.of k))
  obtain ⟨e₃⟩ := (hasPurity_of_section (hasLinePurity_constant hℓ (𝔸(E; Spec (.of k)) ↘ _)) D γ
    hγ).nonempty_hom_equiv (AdicComplex.constant ℓ _) (m + 2 * Nat.card E)
  have := linear_of_adjunction (PadicAlgCl ℓ) (AdicComplex.extendByZeroAdjunction ℓ J)
  let e₄ := homLinearEquiv (PadicAlgCl ℓ) (AdicComplex.extendByZeroAdjunction ℓ J)
    ((AdicComplex.pushforward ℓ γ).obj (AdicComplex.constant ℓ _))
    (((AdicComplex.pullback ℓ p).obj ((AdicComplex.constant ℓ H)⟦m⟧))⟦(2 * Nat.card E : ℤ)⟧)
  let e₅ : (AdicComplex.pullback ℓ J).obj (((AdicComplex.pullback ℓ p).obj
      ((AdicComplex.constant ℓ H)⟦m⟧))⟦(2 * Nat.card E : ℤ)⟧) ≅
        ((AdicComplex.pullback ℓ r).obj (AdicComplex.constant ℓ _))⟦m + 2 * (Nat.card E : ℤ)⟧ :=
    ((AdicComplex.pullback ℓ J).commShiftIso _).app _ ≪≫ (shiftFunctor _ _).mapIso
      ((AdicComplex.pullback ℓ J).mapIso (((AdicComplex.pullback ℓ p).commShiftIso m).app _) ≪≫
        ((AdicComplex.pullback ℓ J).commShiftIso m).app _ ≪≫ (shiftFunctor _ m).mapIso
          ((AdicComplex.pullback ℓ J).mapIso (AdicComplex.pullbackConstantIso ℓ p) ≪≫
            AdicComplex.pullbackConstantIso ℓ J ≪≫ (AdicComplex.pullbackConstantIso ℓ r).symm)) ≪≫
      ((shiftFunctorAdd _ m (2 * Nat.card E : ℤ)).app _).symm
  exact ⟨(Linear.homCongr _ e₁ (Iso.refl _)).trans (e₂.trans (e₄.trans
    ((Linear.homCongr _ (Iso.refl _) e₅).trans (e₃.trans (Linear.homCongr _ (Iso.refl _)
      ((shiftFunctor _ _).mapIso (AdicComplex.pullbackConstantIso ℓ _) ≪≫
        eqToIso (congrArg (fun n : ℤ => (AdicComplex.constant ℓ _)⟦n⟧) (by ring))))))))⟩

/-- The morphisms between the direct images of the constant sheaf along `q` and of a complex along
`q'` are morphisms of complexes on the source of `q'`. -/
theorem nonempty_hom_pushforward_equiv {q : X ⟶ Y} {q' : H ⟶ Y} {p : Z ⟶ X} {ρ : Z ⟶ H}
    (sq : IsPullback p ρ q q') (hq : IsGood ℓ k q) (y : Y ⟶ Spec (.of k)) [LocallyOfFiniteType y]
    [QuasiCompact y] [LocallyOfFiniteType q'] [QuasiCompact q']
    (B : AdicComplex ℓ H) (n : ℤ) :
    Nonempty (((AdicComplex.pushforward ℓ q).obj (AdicComplex.constant ℓ X) ⟶
        ((AdicComplex.pushforward ℓ q').obj B)⟦n⟧) ≃ₗ[PadicAlgCl ℓ]
      ((AdicComplex.pushforward ℓ ρ).obj (AdicComplex.constant ℓ Z) ⟶ B⟦n⟧)) := by
  have := hq.isIso_baseChange (IsPullback.id_horiz q) sq y (isConstructible_constant (ℓ := ℓ))
  let e : (AdicComplex.pullback ℓ q').obj
      ((AdicComplex.pushforward ℓ q).obj (AdicComplex.constant ℓ X)) ≅
        (AdicComplex.pushforward ℓ ρ).obj (AdicComplex.constant ℓ Z) :=
    asIso ((AdicComplex.baseChange sq.w).app (AdicComplex.constant ℓ X)) ≪≫
      (AdicComplex.pushforward ℓ ρ).mapIso (AdicComplex.pullbackConstantIso ℓ p)
  exact ⟨(Linear.homCongr _ (Iso.refl _)
    (((AdicComplex.pushforward ℓ q').commShiftIso n).symm.app B)).trans
      ((homLinearEquiv _ (AdicComplex.pullbackPushforwardAdjunction ℓ q') _ _).symm.trans
        (Linear.homCongr _ e (Iso.refl _)))⟩

/-- **Morphisms between direct images of constant sheaves.** Let the fibre product `Z` of `X` and
`H` over `Y` be paved by affine spaces `𝔸(E i; k)`, each of them over an affine space `𝔸(D i; k)`
that is open in `H`. Then the pieces with `2 (|D i| - |E i|) = n` count the morphisms from the
direct image of the constant sheaf of `X` to the shift by `n` of the direct image of the constant
sheaf of `H`. -/
theorem finrank_hom_pushforward_constant [IsAlgClosed k] (hℓ : (ℓ : k) ≠ 0)
    {q : X ⟶ Y} {q' : H ⟶ Y} {a : Z ⟶ X} {a' : Z ⟶ H} (sq : IsPullback a a' q q')
    (hq : IsGood ℓ k q) (y : Y ⟶ Spec (.of k)) [LocallyOfFiniteType y] [QuasiCompact y]
    [LocallyOfFiniteType q'] [QuasiCompact q'] {ι : Type*} {E D : ι → Type u}
    {ψ : ∀ i, 𝔸(E i; Spec (.of k)) ⟶ Z} (hψ : IsPaving ψ)
    (hι : ∀ i, Finite (E i) ∧ Finite (D i) ∧ ∃ (χ : 𝔸(D i; Spec (.of k)) ⟶ H)
      (φ : 𝔸(E i; Spec (.of k)) ⟶ 𝔸(D i; Spec (.of k))), IsOpenImmersion χ ∧ φ ≫ χ = ψ i ≫ a' ∧
        φ ≫ 𝔸(D i; Spec (.of k)) ↘ Spec (.of k) = 𝔸(E i; Spec (.of k)) ↘ Spec (.of k)) (n : ℤ) :
    FiniteDimensional (PadicAlgCl ℓ) ((AdicComplex.pushforward ℓ q).obj (AdicComplex.constant ℓ X) ⟶
      ((AdicComplex.pushforward ℓ q').obj (AdicComplex.constant ℓ H))⟦n⟧) ∧
    Module.finrank (PadicAlgCl ℓ) ((AdicComplex.pushforward ℓ q).obj (AdicComplex.constant ℓ X) ⟶
      ((AdicComplex.pushforward ℓ q').obj (AdicComplex.constant ℓ H))⟦n⟧) =
        Nat.card {i // 2 * (Nat.card (D i) - Nat.card (E i) : ℤ) = n} := by
  have ha' : IsGood ℓ k a' := MorphismProperty.of_isPullback (P := @IsGood ℓ _ k _) sq hq
  have := ha'.isProper
  have := isNoetherian_of_finiteType (a' ≫ q' ≫ y)
  obtain ⟨e⟩ := nonempty_hom_pushforward_equiv sq hq y (AdicComplex.constant ℓ H) n
  have := hψ.isImmersion
  have : ∀ i, QuasiCompact (ψ i) := fun i =>
    have : TopologicalSpace.NoetherianSpace 𝔸(E i; Spec (.of k)) :=
      (ψ i).isEmbedding.isInducing.noetherianSpace
    quasiCompact_of_noetherianSpace_source (ψ i)
  have h := hψ.finrank_hom_eq_card a' (AdicComplex.constant ℓ H)
    (fun i => (Nat.card (D i) - Nat.card (E i) : ℤ)) (fun i T t j _ _ _ hj => ?_) n
  · obtain ⟨h₁, h₂⟩ := h
    exact ⟨Module.Finite.equiv e.symm, e.finrank_eq.trans h₂⟩
  · obtain ⟨_, _, χ, φ, _, h₁, h₂⟩ := hι i
    have ht : IsGood ℓ k (t ≫ a') :=
      MorphismProperty.comp_mem (@IsGood ℓ _ k _) _ _ (.of_isClosedImmersion t) ha'
    have h := nonempty_hom_cell_equiv hℓ ht (q' ≫ y) j χ φ h₂
      (by rw [h₁, ← hj, Category.assoc])
    obtain ⟨h₃, h₄⟩ := hom_constant_affineSpace hℓ (E i)
    refine ⟨fun n hn f => ?_, ?_⟩
    · obtain ⟨e⟩ := h n
      rw [← e.symm_apply_apply f, h₃ _ (by omega) (e f), map_zero]
    · have h := h (2 * (Nat.card (D i) - Nat.card (E i) : ℤ))
      rw [← mul_add, sub_add_sub_cancel, sub_self, mul_zero] at h
      exact h.some.finrank_eq.trans h₄

end ComparisonTheorems.GeometricCanonicalBasis
