import Canon.Lemmas.GeometricCanonicalBasis.GoodMorphism
import Canon.Lemmas.GeometricCanonicalBasis.OpenBaseChange
import Canon.Lemmas.GeometricCanonicalBasis.OpenLocal
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Support

/-!
# Examples of good morphisms

Closed immersions are good, and a morphism is good if it is good near every point of the target.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] {P S P' S' U V : Scheme.{u}}

/-- A scheme of finite type over a noetherian scheme is noetherian. -/
theorem isNoetherian_of_finiteType (g : S' ⟶ S) [LocallyOfFiniteType g] [QuasiCompact g]
    [IsNoetherian S] : IsNoetherian S' where
  toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian g
  toCompactSpace := QuasiCompact.compactSpace_of_compactSpace g

/-- Closed immersions are good. -/
theorem IsGood.of_isClosedImmersion (i : P ⟶ S) [IsClosedImmersion i] : IsGood ℓ k i where
  isProper := inferInstance
  isConstructible_pushforward {_ _ _ i' _} sq s _ _ _ hK := by
    have : IsClosedImmersion i' := MorphismProperty.of_isPullback sq ‹_›
    have := isNoetherian_of_finiteType s
    exact isConstructible_pushforward_of_isClosedImmersion i' hK
  isIso_baseChange {_ _ _ _ _ i' _ _ _ _} sq sq' s _ _ _ _ K _ := by
    have : IsClosedImmersion i' := MorphismProperty.of_isPullback sq ‹_›
    have := isNoetherian_of_finiteType s
    exact AdicComplex.isIso_baseChange_of_isClosedImmersion sq' K

/-- A base change of a morphism and its restriction to a scheme over the target have a common base
change. -/
theorem exists_isPullback_isPullback {p : P ⟶ S} {g' : P' ⟶ P} {p' : P' ⟶ S'} {g : S' ⟶ S}
    {v : V ⟶ P} {q : V ⟶ U} {u : U ⟶ S} (sq : IsPullback g' p' p g) (sq₁ : IsPullback v q p u) :
    ∃ (U' V' : Scheme.{u}) (j : U' ⟶ S') (r : U' ⟶ U) (j' : V' ⟶ P') (q' : V' ⟶ U') (l : V' ⟶ V),
      IsPullback j r g u ∧ IsPullback j' q' p' j ∧ IsPullback l q' q r ∧ l ≫ v = j' ≫ g' := by
  have h := (IsPullback.of_hasPullback p' (pullback.fst g u)).paste_horiz sq
  refine ⟨_, _, pullback.fst g u, pullback.snd g u, pullback.fst p' _, pullback.snd p' _,
    sq₁.lift (pullback.fst p' _ ≫ g') (pullback.snd p' _ ≫ pullback.snd g u) ?_,
      .of_hasPullback _ _, .of_hasPullback _ _, .of_right ?_ (sq₁.lift_snd _ _ _) sq₁,
        sq₁.lift_fst _ _ _⟩
  · rw [h.w, pullback.condition, Category.assoc]
  · rwa [sq₁.lift_fst, ← pullback.condition]

/-- A morphism is good if it is good near every point of the target. -/
instance : IsZariskiLocalAtTarget (@IsGood ℓ _ k _) := by
  refine .mk_of_isStableUnderBaseChange fun {_ S} p 𝒰 hp ↦
    { isProper := IsZariskiLocalAtTarget.of_openCover (P := @IsProper) 𝒰 fun i ↦ (hp i).isProper
      isConstructible_pushforward := fun {_ S' _ p' g} sq s _ _ K hK ↦ ?_
      isIso_baseChange := fun {_ _ _ _ _ p' g h' p'' h} sq sq' s _ _ _ _ K hK ↦ ?_ }
  · have := isNoetherian_of_finiteType s
    refine .of_forall_exists fun x ↦ ?_
    obtain ⟨n, y, hy⟩ := Scheme.Cover.exists_eq 𝒰 (g x)
    obtain ⟨U', V', j, r, j', q', l, s₁, s₂, s₃, -⟩ :=
      exists_isPullback_isPullback sq (.of_hasPullback p (𝒰.f n))
    have : IsOpenImmersion j := MorphismProperty.of_isPullback s₁.flip inferInstance
    have := AdicComplex.isIso_baseChange_of_isOpenImmersion s₂ K
    refine ⟨U', j, ‹_›, ?_, ObjectProperty.prop_of_iso _
      (asIso ((AdicComplex.baseChange s₂.w).app K)).symm
        ((hp n).isConstructible_pushforward s₃ (j ≫ s) (hK.pullback j'))⟩
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback s₁ x y hy.symm
    exact ⟨z, hz⟩
  · have := isNoetherian_of_finiteType s
    have := isNoetherian_of_finiteType h
    refine AdicComplex.isIso_of_forall_exists _ fun x ↦ ?_
    obtain ⟨n, y, hy⟩ := Scheme.Cover.exists_eq 𝒰 (g (h x))
    obtain ⟨U', V', j, r, j', q', l, s₁, s₂, s₃, -⟩ :=
      exists_isPullback_isPullback sq (.of_hasPullback p (𝒰.f n))
    obtain ⟨U'', V'', i, r', i', q'', l', t₁, t₂, t₃, e⟩ := exists_isPullback_isPullback sq' s₂
    have : IsOpenImmersion j := MorphismProperty.of_isPullback s₁.flip inferInstance
    have : IsOpenImmersion i := MorphismProperty.of_isPullback t₁.flip ‹_›
    have : LocallyOfFiniteType r' := MorphismProperty.of_isPullback t₁ ‹_›
    have : QuasiCompact r' := MorphismProperty.of_isPullback t₁ ‹_›
    have := AdicComplex.isIso_baseChange_of_isOpenImmersion s₂ K
    have := AdicComplex.isIso_baseChange_of_isOpenImmersion t₂ ((AdicComplex.pullback ℓ h').obj K)
    have := (hp n).isIso_baseChange s₃ t₃ (j ≫ s) (hK.pullback j')
    refine ⟨U'', i, ‹_›, ?_, (AdicComplex.isIso_baseChange_trans_iff rfl rfl sq'.w t₂.w
      (t₂.paste_horiz sq').w K).1 ?_⟩
    · obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback s₁ (h x) y hy.symm
      obtain ⟨z', hz', -⟩ := Scheme.exists_preimage_of_isPullback t₁ x z hz.symm
      exact ⟨z', hz'⟩
    · exact (AdicComplex.isIso_baseChange_trans_iff e t₁.w.symm s₂.w t₃.w
        (t₂.paste_horiz sq').w K).2 inferInstance

end ComparisonTheorems.GeometricCanonicalBasis
