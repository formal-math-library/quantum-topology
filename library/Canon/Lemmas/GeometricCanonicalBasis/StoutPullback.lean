import Canon.Lemmas.GeometricCanonicalBasis.CellularCover
import Canon.Lemmas.GeometricCanonicalBasis.LocallyNoetherian
import Canon.Lemmas.GeometricCanonicalBasis.OpenLocal
import Canon.Lemmas.GeometricCanonicalBasis.PointStout
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.ExtendByZero
import Canon.Lemmas.GeometricCanonicalBasis.StoutOpen

/-!
# Inverse images of stout perverse sheaves

The support of a stout perverse sheaf is irreducible: two open subschemes on which the sheaf is not
zero have an intersection on which it is not zero. So the inverse image of a stout perverse sheaf
along a surjective morphism is stout up to shift if this is true locally on the target.

## Main results

* `AdicComplex.IsStout.isZero_or_isZero`: the support is irreducible.
* `AdicComplex.IsStout.pullback_of_surjective`: the inverse image.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {X U V W : Scheme.{u}} {k : Type u} [Field k]

/-- The support of a stout perverse sheaf is irreducible. -/
theorem AdicComplex.IsStout.isZero_or_isZero [NoetherianSpace X] (a : X ⟶ Spec (.of k))
    [LocallyOfFiniteType a] {P : AdicComplex ℓ X} (hP : P.IsStout) {j₁ : U ⟶ X} {j₂ : V ⟶ X}
    {w₁ : W ⟶ U} {w₂ : W ⟶ V} [IsOpenImmersion j₁] [IsOpenImmersion j₂] [QuasiCompact j₁]
    [QuasiCompact j₂] (sq : IsPullback w₁ w₂ j₁ j₂)
    (h : IsZero ((AdicComplex.pullback ℓ w₁).obj ((AdicComplex.pullback ℓ j₁).obj P))) :
    IsZero ((AdicComplex.pullback ℓ j₁).obj P) ∨ IsZero ((AdicComplex.pullback ℓ j₂).obj P) := by
  refine or_iff_not_imp_left.2 fun h₁ => ?_
  let adj := AdicComplex.extendByZeroAdjunction ℓ j₁
  let R := AdicComplex.pullback ℓ j₁
  have hc : IsIso (R.map (adj.counit.app P)) :=
    IsIso.of_isIso_fac_left (adj.right_triangle_components P)
  have hc₀ : adj.counit.app P ≠ 0 := fun h => h₁ (IsZero.of_epi_eq_zero (R.map (adj.counit.app P))
    (by rw [h, Functor.map_zero]))
  have hL := hP.isPerverse.isConstructible.pullback j₁
  obtain ⟨C, g, δ, hT⟩ := distinguished_cocone_triangle (adj.counit.app P)
  have hC := hP.supportLE _ g δ hT (isConstructible_extendByZero j₁ hL)
    (supportLE_extendByZero j₁ hL a
      (supportLE_pullback_of_isImmersion a j₁ hP.isPerverse.supportLE)) hc₀
  have : IsOpenImmersion w₂ := MorphismProperty.of_isPullback sq inferInstance
  have : QuasiCompact w₂ := MorphismProperty.of_isPullback sq inferInstance
  have := AdicComplex.isIso_extendByZeroBaseChange sq ((AdicComplex.pullback ℓ j₁).obj P)
  have h₀ := ((AdicComplex.extendByZero ℓ w₂).map_isZero h).of_iso
    (asIso ((AdicComplex.extendByZeroBaseChange sq.w).app ((AdicComplex.pullback ℓ j₁).obj P))).symm
  have hg : IsIso ((AdicComplex.pullback ℓ j₂).map g) := (Triangle.isZero₁_iff_isIso₂ _
    ((AdicComplex.pullback ℓ j₂).map_distinguished _ hT)).1 h₀
  have h₂ := hP.isPerverse.pullback_of_isOpenImmersion a j₂
  exact (IsZero.iff_id_eq_zero _).2 (h₂.eq_zero _ _ h₂.isConstructible
    (supportLE_of_iso (asIso ((AdicComplex.pullback ℓ j₂).map g)).symm
      (supportLE_pullback_of_isImmersion a j₂ hC)))

/-- Let the restrictions of a complex to two open subschemes be stout or zero. Then this holds for
their union if one of them is zero as soon as the restriction to the intersection is zero. -/
theorem isStout_or_isZero_sup [NoetherianSpace X] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    {K : AdicComplex ℓ X} {A B C D : X.Opens} (hC : C = A ⊔ B) (hD : D = A ⊓ B)
    (hA : ((AdicComplex.pullback ℓ A.ι).obj K).IsStout ∨
      IsZero ((AdicComplex.pullback ℓ A.ι).obj K))
    (hB : ((AdicComplex.pullback ℓ B.ι).obj K).IsStout ∨
      IsZero ((AdicComplex.pullback ℓ B.ι).obj K))
    (h : IsZero ((AdicComplex.pullback ℓ D.ι).obj K) →
      IsZero ((AdicComplex.pullback ℓ A.ι).obj K) ∨ IsZero ((AdicComplex.pullback ℓ B.ι).obj K)) :
    ((AdicComplex.pullback ℓ C.ι).obj K).IsStout ∨ IsZero ((AdicComplex.pullback ℓ C.ι).obj K) := by
  subst hC hD
  have key {V W : X.Opens} (h : V ≤ W) : Nonempty ((AdicComplex.pullback ℓ (X.homOfLE h)).obj
      ((AdicComplex.pullback ℓ W.ι).obj K) ≅ (AdicComplex.pullback ℓ V.ι).obj K) :=
    nonempty_pullback_iso _ W.ι (X.homOfLE_ι h) ⟨Iso.refl _⟩
  have hA' : A ≤ A ⊔ B := le_sup_left
  have hB' : B ≤ A ⊔ B := le_sup_right
  have sq := isPullback_opens_inf_le hA' hB'
  have hn (V : X.Opens) : NoetherianSpace V := V.ι.isOpenEmbedding.isInducing.noetherianSpace
  have := quasiCompact_of_noetherianSpace_source (X.homOfLE hA')
  have := quasiCompact_of_noetherianSpace_source (X.homOfLE hB')
  obtain ⟨eA⟩ := key hA'
  obtain ⟨eB⟩ := key hB'
  have cover (x : ↥(A ⊔ B)) : x ∈ Set.range (X.homOfLE hA') ∨ x ∈ Set.range (X.homOfLE hB') :=
    x.2.imp (fun hx => ⟨⟨x.1, hx⟩, Subtype.ext (by simp)⟩)
      fun hx => ⟨⟨x.1, hx⟩, Subtype.ext (by simp)⟩
  obtain hA | hA := hA
  · refine .inl (isStout_of_openUnion sq cover ((A ⊔ B).ι ≫ a) (isStout_of_iso eA.symm hA)
      (hB.imp (isStout_of_iso eB.symm) (·.of_iso eB)) fun h₀ => ?_)
    obtain ⟨e⟩ := nonempty_pullback_iso (X.homOfLE (inf_le_right : A ⊓ B ≤ B)) B.ι
      (X.homOfLE_ι _) ⟨eB⟩
    exact ((h (h₀.of_iso e.symm)).resolve_left hA.not_isZero).of_iso eB
  obtain hB | hB := hB
  · exact .inl (isStout_of_openUnion sq.flip (fun x => (cover x).symm) ((A ⊔ B).ι ≫ a)
      (isStout_of_iso eB.symm hB) (.inr (hA.of_iso eA)) fun _ => hA.of_iso eA)
  · exact .inr (AdicComplex.isZero_of_forall_exists fun x => (cover x).elim
      (fun hx => ⟨_, _, inferInstance, hx, hA.of_iso eA⟩)
      fun hx => ⟨_, _, inferInstance, hx, hB.of_iso eB⟩)

/-- A complex is zero if its inverse image along a surjective morphism, shifted by `n`, is zero. -/
theorem AdicComplex.isZero_of_isZero_pullback_shift {Y : Scheme.{u}} {g : Y ⟶ X} [QuasiCompact g]
    [Surjective g] {K : AdicComplex ℓ X} {n : ℤ}
    (h : IsZero (((AdicComplex.pullback ℓ g).obj K)⟦n⟧)) : IsZero K :=
  (plus_isZero_iff _).2 fun i => isZero_of_isZero_pullback ℓ (f := g)
    ((Functor.map_isZero (DerivedCategory.Plus.homologyFunctor _ i)
      (((shiftFunctor _ (-n)).map_isZero h).of_iso (shiftShiftNeg _ n).symm)).of_iso
        ((AdicComplex.pullbackHomologyIso ℓ g i).app K).symm)

/-- The inverse image of a stout perverse sheaf along a surjective morphism is stout up to shift if
this is true locally on the target. -/
theorem AdicComplex.IsStout.pullback_of_surjective [NoetherianSpace X] (a : X ⟶ Spec (.of k))
    [LocallyOfFiniteType a] {Y : Scheme.{u}} (g : Y ⟶ X) [LocallyOfFiniteType g] [QuasiCompact g]
    [Surjective g] {P : AdicComplex ℓ X} (hP : P.IsStout) {n : ℤ}
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
      (((AdicComplex.pullback ℓ (g ⁻¹ᵁ U).ι).obj (((AdicComplex.pullback ℓ g).obj P)⟦n⟧)).IsStout ∨
        IsZero ((AdicComplex.pullback ℓ (g ⁻¹ᵁ U).ι).obj
          (((AdicComplex.pullback ℓ g).obj P)⟦n⟧)))) :
    (((AdicComplex.pullback ℓ g).obj P)⟦n⟧).IsStout := by
  have := QuasiCompact.compactSpace_of_compactSpace g
  have := noetherianSpace_of_locallyOfFiniteType (g ≫ a)
  let K := ((AdicComplex.pullback ℓ g).obj P)⟦n⟧
  have hU (U : X.Opens) : IsZero ((AdicComplex.pullback ℓ (g ⁻¹ᵁ U).ι).obj K) ↔
      IsZero ((AdicComplex.pullback ℓ U.ι).obj P) := by
    let e : (AdicComplex.pullback ℓ (g ⁻¹ᵁ U).ι).obj K ≅
        ((AdicComplex.pullback ℓ (g ∣_ U)).obj ((AdicComplex.pullback ℓ U.ι).obj P))⟦n⟧ :=
      ((AdicComplex.pullback ℓ (g ⁻¹ᵁ U).ι).commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso
        ((AdicComplex.pullbackComp ℓ _ g).app P ≪≫
          (eqToIso (congrArg _ (morphismRestrict_ι g U).symm)).app P ≪≫
            (AdicComplex.pullbackComp ℓ _ U.ι).symm.app P)
    have : Surjective (g ∣_ U) :=
      MorphismProperty.of_isPullback (isPullback_morphismRestrict g U).flip inferInstance
    exact ⟨fun h => AdicComplex.isZero_of_isZero_pullback_shift (h.of_iso e.symm), fun h =>
      ((shiftFunctor _ n).map_isZero ((AdicComplex.pullback ℓ _).map_isZero h)).of_iso e⟩
  have hsup {U V : X.Opens}
      (h₁ : ((AdicComplex.pullback ℓ (g ⁻¹ᵁ U).ι).obj K).IsStout ∨
        IsZero ((AdicComplex.pullback ℓ (g ⁻¹ᵁ U).ι).obj K))
      (h₂ : ((AdicComplex.pullback ℓ (g ⁻¹ᵁ V).ι).obj K).IsStout ∨
        IsZero ((AdicComplex.pullback ℓ (g ⁻¹ᵁ V).ι).obj K)) :
      ((AdicComplex.pullback ℓ (g ⁻¹ᵁ (U ⊔ V)).ι).obj K).IsStout ∨
        IsZero ((AdicComplex.pullback ℓ (g ⁻¹ᵁ (U ⊔ V)).ι).obj K) := by
    refine isStout_or_isZero_sup (g ≫ a) (D := g ⁻¹ᵁ (U ⊓ V)) rfl rfl h₁ h₂ fun h => ?_
    have hn (V : X.Opens) : QuasiCompact V.ι :=
      have : NoetherianSpace V := V.ι.isOpenEmbedding.isInducing.noetherianSpace
      quasiCompact_of_noetherianSpace_source _
    obtain ⟨e⟩ := nonempty_pullback_iso (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) U.ι (X.homOfLE_ι _)
      ⟨Iso.refl _⟩ (K := P)
    exact (hP.isZero_or_isZero a (isPullback_opens_inf U V) (((hU _).1 h).of_iso e)).imp (hU U).2
      (hU V).2
  obtain ⟨W, hW, hmax⟩ := wellFounded_gt.has_min {W : X.Opens |
      ((AdicComplex.pullback ℓ (g ⁻¹ᵁ W).ι).obj K).IsStout ∨
        IsZero ((AdicComplex.pullback ℓ (g ⁻¹ᵁ W).ι).obj K)} ⟨⊥, .inr ((hU ⊥).2
          (AdicComplex.isZero_of_forall_exists fun x => x.2.elim))⟩
  have hW' : W = ⊤ := eq_top_iff.2 fun x _ => by
    obtain ⟨U, hx, hU⟩ := h x
    by_contra hxW
    exact hmax _ (hsup hW hU) (lt_of_le_of_ne le_sup_left fun h => hxW (h ▸ .inr hx))
  subst hW'
  obtain ⟨e⟩ := nonempty_pullback_iso (Scheme.topIso Y).inv (⊤ : Y.Opens).ι
    (Scheme.topIso Y).inv_hom_id ⟨Iso.refl _⟩ (K := K)
  obtain hW | hW := hW
  · have : NoetherianSpace (⊤ : Y.Opens) :=
      (⊤ : Y.Opens).ι.isOpenEmbedding.isInducing.noetherianSpace
    exact isStout_of_iso (e ≪≫ (AdicComplex.pullbackId ℓ).app K)
      (hW.pullback_of_isIso ((⊤ : Y.Opens).ι ≫ g ≫ a) (Scheme.topIso Y).inv)
  · exact (hP.not_isZero (AdicComplex.isZero_of_forall_exists fun x => ⟨_, (⊤ : X.Opens).ι,
      inferInstance, ⟨⟨x, trivial⟩, rfl⟩, (hU ⊤).1 hW⟩)).elim

end ComparisonTheorems.GeometricCanonicalBasis
