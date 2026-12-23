import Canon.Lemmas.AlgebraicGeometry.RepresentableLocal.AffineSpaceSmooth

/-!
# Morphisms that are open parts of affine spaces

A morphism `f : X ⟶ Y` and functions on `X` give a morphism from `X` to an affine space over `Y`. If
every morphism to an open part of this affine space lifts to `X` in one way, then this part is an
open subscheme of `X`. A morphism for which such open subschemes cover `X` is smooth. -/

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- If all morphisms to an open part of the target lift along `j`, each in one way only, then `j` is
an open immersion over this part. -/
theorem isOpenImmersion_preimage_ι_comp (j : X ⟶ Y) (O : Y.Opens)
    (h : ∀ ⦃T : Scheme.{u}⦄ (x : T ⟶ Y), (∀ t, x t ∈ O) → ∃! l : T ⟶ X, l ≫ j = x) :
    IsOpenImmersion ((j ⁻¹ᵁ O).ι ≫ j) := by
  obtain ⟨l, hl, -⟩ := h O.ι fun t => t.2
  have hr : Set.range l ⊆ Set.range (j ⁻¹ᵁ O).ι := by
    rintro _ ⟨t, rfl⟩
    rw [Scheme.Opens.range_ι]
    change j (l t) ∈ O
    rw [← Scheme.Hom.comp_apply, hl]
    exact t.2
  have e := IsOpenImmersion.lift_fac (j ⁻¹ᵁ O).ι l hr
  have h₁ : (j ∣_ O) ≫ IsOpenImmersion.lift (j ⁻¹ᵁ O).ι l hr = 𝟙 _ := by
    rw [← cancel_mono (j ⁻¹ᵁ O).ι, Category.assoc, e, Category.id_comp]
    refine (h ((j ⁻¹ᵁ O).ι ≫ j) fun t => t.2).unique ?_ rfl
    rw [Category.assoc, hl, morphismRestrict_ι]
  have h₂ : IsOpenImmersion.lift (j ⁻¹ᵁ O).ι l hr ≫ (j ∣_ O) = 𝟙 _ := by
    rw [← cancel_mono O.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc, e, hl,
      Category.id_comp]
  have : IsIso (j ∣_ O) := ⟨_, h₁, h₂⟩
  rw [← morphismRestrict_ι]
  infer_instance

/-- If `j` maps to an open part of the target and all morphisms to this part lift along `j`, each in
one way only, then `j` is an open immersion. -/
theorem isOpenImmersion_of_existsUnique (j : X ⟶ Y) (O : Y.Opens) (hj : ∀ x, j x ∈ O)
    (h : ∀ ⦃T : Scheme.{u}⦄ (x : T ⟶ Y), (∀ t, x t ∈ O) → ∃! l : T ⟶ X, l ≫ j = x) :
    IsOpenImmersion j := by
  have h₁ := isOpenImmersion_preimage_ι_comp j O h
  have : IsIso (j ⁻¹ᵁ O).ι := isIso_of_isOpenImmersion_of_opensRange_eq_top _
    ((Scheme.Opens.opensRange_ι _).trans (top_le_iff.1 fun x _ => hj x))
  exact (MorphismProperty.cancel_left_of_respectsIso @IsOpenImmersion (j ⁻¹ᵁ O).ι j).1 h₁

/-- A morphism is smooth of relative dimension `n` if it is, near every point, an open part of an
affine space with `n` coordinates over the target. -/
theorem smoothOfRelativeDimension_of_isOpenImmersion (n : ℕ) (f : X ⟶ Y)
    (h : ∀ x : X, ∃ (J : Type u) (_ : Finite J) (c : J → Γ(X, ⊤)) (U : X.Opens), Nat.card J = n ∧
      x ∈ U ∧ IsOpenImmersion (U.ι ≫ AffineSpace.homOfVector f c)) :
    SmoothOfRelativeDimension n f := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} n) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
  choose J _ c U hn hU h using h
  refine (IsZariskiLocalAtSource.iff_of_iSup_eq_top (P := @SmoothOfRelativeDimension n) U
    (top_le_iff.1 fun x _ => TopologicalSpace.Opens.mem_iSup.2 ⟨x, hU x⟩)).2 fun x => ?_
  have : SmoothOfRelativeDimension n (𝔸(J x; Y) ↘ Y) :=
    hn x ▸ AffineSpace.smoothOfRelativeDimension_over (J x) Y
  have e : (U x).ι ≫ f = ((U x).ι ≫ AffineSpace.homOfVector f (c x)) ≫ 𝔸(J x; Y) ↘ Y := by
    rw [Category.assoc, AffineSpace.homOfVector_over]
  rw [e]
  exact Nat.zero_add n ▸ smoothOfRelativeDimension_comp 0 _ _ _

/-- A function is invertible on a scheme that is mapped into its non-vanishing locus. -/
theorem isUnit_appTop_of_forall_mem_basicOpen {f : Γ(Y, ⊤)} (x : X ⟶ Y)
    (h : ∀ s, x s ∈ Y.basicOpen f) : IsUnit (x.appTop f) := by
  refine X.toRingedSpace.isUnit_of_isUnit_germ ⊤ _ fun s hs => ?_
  have := h s
  rw [← Scheme.Hom.mem_preimage, Scheme.preimage_basicOpen_top] at this
  exact (Scheme.mem_basicOpen_top _ _ _).1 this

end AlgebraicGeometry
