import Canon.Lemmas.LanglandsSpectral.LS.Chart.InjectiveUnion

/-!
# Restrictions of families of points with connected fibres

Restriction of the points of a left fibration along a monomorphism of diagrams is a Kan fibration;
it has connected fibres when two points with one restriction are joined over it. The property
passes along equivalent restrictions and invertible transformations of diagrams, and a base
change of such a restriction is injective on components.

## Main definitions and results

* `LanglandsSpectral.ConnectedAlong`: the property.
* `LanglandsSpectral.connectedAlong_iff_of_commSq`: invariance along equivalent restrictions.
* `LanglandsSpectral.connectedAlong_iff_of_transformation`: invariance of the diagram.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat HigherCat HomotopicalAlgebra SSet.modelCategoryQuillen
open SSet (leftFibrations ι₀ ι₁)

noncomputable section

namespace LanglandsSpectral

variable {B : SSet.{u}} {W : Over B} {Y Y' Z Z' : SSet.{u}}

/-- Restriction of the points of `W` over `Φ` along `i` has connected fibres. -/
def ConnectedAlong (W : Over B) (i : Y' ⟶ Y) (Φ : Y ⟶ B) : Prop :=
  ∀ b : (Δ[0] : SSet.{u}) ⟶ mapOver (i ≫ Φ) W.hom,
    Subsingleton (SSet.π₀ (pullback (mapOver.precomp i (rfl : i ≫ Φ = i ≫ Φ) W.hom) b))

/-- Connected fibres of the target of a weak equivalence of fibrations give those of the source. -/
theorem subsingleton_π₀_fibre_comap {E₀ B₀ E₁ B₁ : SSet.{u}} [SSet.KanComplex E₀]
    [SSet.KanComplex B₀] [SSet.KanComplex E₁] [SSet.KanComplex B₁] {p : E₀ ⟶ B₀} {p' : E₁ ⟶ B₁}
    [Fibration p] [Fibration p'] {f : E₀ ⟶ E₁} {g : B₀ ⟶ B₁} (hf : IsWeakEquivalence f)
    (hg : IsWeakEquivalence g) (h : p ≫ g = f ≫ p') (b : Δ[0] ⟶ B₀)
    [Subsingleton (SSet.π₀ (pullback p' (b ≫ g)))] : Subsingleton (SSet.π₀ (pullback p b)) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  exact (Export.isWeakEquivalence_pullback_map (g' := b ≫ g) hf (isWeakEquivalence_id _) hg h
    (Category.id_comp _).symm).bijective_mapπ₀.1.subsingleton

/-- The property, at any presentation of the smaller diagram. -/
theorem connectedAlong_iff {i : Y' ⟶ Y} {Φ : Y ⟶ B} {X : Y' ⟶ B} (h : i ≫ Φ = X) :
    ConnectedAlong W i Φ ↔ ∀ b : (Δ[0] : SSet.{u}) ⟶ mapOver X W.hom,
      Subsingleton (SSet.π₀ (pullback (mapOver.precomp i h W.hom) b)) := by
  subst h
  exact Iff.rfl

/-- **Connected fibres make a restriction injective on components.** -/
theorem ConnectedAlong.injective (hW : leftFibrations W.hom) {i : Y' ⟶ Y} [Mono i] {Φ : Y ⟶ B}
    (h : ConnectedAlong W i Φ) : InjectiveAlong W i Φ := by
  have := hW.kanComplex_mapOver Φ
  have := hW.kanComplex_mapOver (i ≫ Φ)
  have := hW.fibration_precomp i (rfl : i ≫ Φ = _)
  exact injective_mapπ₀_of_isPullback
    (IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans (Category.id_comp _).symm⟩ :
      IsPullback (mapOver.precomp i (rfl : i ≫ Φ = _) W.hom) (𝟙 _) (𝟙 _)
        (mapOver.precomp i (rfl : i ≫ Φ = _) W.hom)) h

/-- **Invariance along equivalent restrictions.** -/
theorem connectedAlong_iff_of_commSq (hW : leftFibrations W.hom) {i : Y' ⟶ Y} {j : Z' ⟶ Z}
    [Mono i] [Mono j] {g : Z ⟶ Y} {g' : Z' ⟶ Y'} (sq : j ≫ g = g' ≫ i) {Φ : Y ⟶ B} {Ψ : Z ⟶ B}
    (hΨ : g ≫ Φ = Ψ) (hg : IsWeakEquivalence (mapOver.precomp g hΨ W.hom))
    (hg' : IsWeakEquivalence (mapOver.precomp g' (rfl : g' ≫ i ≫ Φ = _) W.hom)) :
    ConnectedAlong W i Φ ↔ ConnectedAlong W j Ψ := by
  subst hΨ
  have hj : j ≫ g ≫ Φ = g' ≫ i ≫ Φ := by rw [← Category.assoc, sq, Category.assoc]
  have := hW.kanComplex_mapOver Φ
  have := hW.kanComplex_mapOver (i ≫ Φ)
  have := hW.kanComplex_mapOver (g ≫ Φ)
  have := hW.kanComplex_mapOver (g' ≫ i ≫ Φ)
  have := hW.fibration_precomp i (rfl : i ≫ Φ = _)
  have := hW.fibration_precomp j hj
  have e : mapOver.precomp i (rfl : i ≫ Φ = _) W.hom ≫ mapOver.precomp g' rfl W.hom =
      mapOver.precomp g (rfl : g ≫ Φ = _) W.hom ≫ mapOver.precomp j hj W.hom := by
    rw [SSet.ArrowRetraction.precomp_comp, SSet.ArrowRetraction.precomp_comp]
    simp only [sq]
  rw [connectedAlong_iff (i := j) hj]
  refine ⟨fun h b => ?_, fun h b => ?_⟩
  · obtain ⟨b₀, hb₀⟩ := hg'.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.yonedaEquiv b))
    obtain ⟨b₀, rfl⟩ := SSet.π₀.mk_surjective b₀
    have := h (SSet.yonedaEquiv.symm b₀)
    have := HigherCat.subsingleton_π₀_fibre_map hg hg' e (SSet.yonedaEquiv.symm b₀)
    refine HigherCat.subsingleton_π₀_fibre_of_π₀_eq
      (b := SSet.yonedaEquiv.symm b₀ ≫ mapOver.precomp g' rfl W.hom) ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, ← SSet.mapπ₀_mk, hb₀]
  · have := h (b ≫ mapOver.precomp g' rfl W.hom)
    exact subsingleton_π₀_fibre_comap hg hg' e b

/-- **Invariance under invertible transformations of diagrams.** -/
theorem connectedAlong_iff_of_transformation [SSet.Quasicategory B] (hW : leftFibrations W.hom)
    (i : Y' ⟶ Y) [Mono i] (H : Y ⊗ Δ[1] ⟶ B) (hH : IsInvertibleTransformation H) {Φ₀ Φ₁ : Y ⟶ B}
    (h₀ : ι₀ ≫ H = Φ₀) (h₁ : ι₁ ≫ H = Φ₁) :
    ConnectedAlong W i Φ₀ ↔ ConnectedAlong W i Φ₁ := by
  subst h₀ h₁
  have hH' := isInvertibleTransformation_whiskerRight_comp i hH
  have := mono_whiskerRight' (L := (Δ[1] : SSet.{u})) i
  have := hW.kanComplex_mapOver H
  have := hW.kanComplex_mapOver ((i ▷ Δ[1]) ≫ H)
  have := hW.kanComplex_mapOver (ι₀ ≫ H)
  have := hW.kanComplex_mapOver (ι₁ ≫ H)
  have := hW.kanComplex_mapOver (ι₀ ≫ (i ▷ Δ[1]) ≫ H)
  have := hW.kanComplex_mapOver (ι₁ ≫ (i ▷ Δ[1]) ≫ H)
  have e₀ : (ι₀ : Y' ⟶ Y' ⊗ Δ[1]) ≫ (i ▷ Δ[1]) = i ≫ ι₀ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have e₁ : (ι₁ : Y' ⟶ Y' ⊗ Δ[1]) ≫ (i ▷ Δ[1]) = i ≫ ι₁ :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  refine (connectedAlong_iff_of_commSq hW (i := i ▷ Δ[1]) (j := i) (g := ι₀) (g' := ι₀) e₀.symm rfl
      ((SSet.isEquivalence_iff_isWeakEquivalence _).1
        (isEquivalence_precomp_cylinder_zero hW H rfl))
      ((SSet.isEquivalence_iff_isWeakEquivalence _).1
        (isEquivalence_precomp_cylinder_zero hW _ rfl))).symm.trans
    (connectedAlong_iff_of_commSq hW (i := i ▷ Δ[1]) (j := i) (g := ι₁) (g' := ι₁) e₁.symm rfl
      ((SSet.isEquivalence_iff_isWeakEquivalence _).1
        (isEquivalence_precomp_cylinder_one hW H hH rfl))
      ((SSet.isEquivalence_iff_isWeakEquivalence _).1
        (isEquivalence_precomp_cylinder_one hW _ hH' rfl)))

/-- **Base change in a family.** -/
theorem ConnectedAlong.injectiveAlong_union (hW : leftFibrations W.hom) {N L : SSet.{u}}
    {A C : N.Subcomplex} (hAC : A ⊔ C = ⊤) (Φ : N ⊗ L ⟶ B)
    (h : ConnectedAlong W (SSet.Subcomplex.homOfLE (inf_le_left : A ⊓ C ≤ A) ▷ L)
      ((A.ι ▷ L) ≫ Φ)) :
    InjectiveAlong W (C.ι ▷ L) Φ :=
  LanglandsSpectral.injectiveAlong_union hW hAC Φ ((connectedAlong_iff _).1 h)

end LanglandsSpectral

end
