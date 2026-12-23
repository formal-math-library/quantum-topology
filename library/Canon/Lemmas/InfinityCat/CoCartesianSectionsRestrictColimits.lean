import Canon.Lemmas.DerivedGeometry.QCohSections
import Canon.Lemmas.InfinityCat.CoCartesianSectionsTransport
import Canon.Lemmas.InfinityCat.FamilyMemberTransport
import Canon.Lemmas.InfinityCat.StableSections.CoCartesianSections

/-!
# Restriction of coCartesian sections preserves colimits

Let `p : X ⟶ S ⊗ T` be a coCartesian fibration and `v` a vertex of `T`.  When the family over
`S ⊗ {v}` has colimits of shape `L` in its fibres and transports that preserve them, colimits of
coCartesian sections at `v` are pointwise, so restriction along a map of parameters preserves
them (Lurie, *Higher topos theory*, 5.1.2.2).

## Main results

* `InfinityCat.exists_iso_fibre_coCartesianSections`
* `InfinityCat.preservesColimitsOfShape_coCartesianSectionsRestrict`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S T K K' L : SSet.{u}}

/-- The part of a family over `S ⊗ T` over the vertex `v` of `T`, as a family over `S`. -/
noncomputable abbrev familyAt (p : X ⟶ S ⊗ T) (v : T _⦋0⦌) :
    (fibre (p ≫ snd S T) v : SSet.{u}) ⟶ S :=
  (fibre (p ≫ snd S T) v).ι ≫ p ≫ fst S T

/-- The part of a family over `v` is its base change along the slice at `v`. -/
theorem isPullback_familyAt (p : X ⟶ S ⊗ T) (v : T _⦋0⦌) :
    IsPullback (fibre (p ≫ snd S T) v).ι (familyAt p v) p (lift (𝟙 S) (SSet.const v)) := by
  have h := isPullback_fibre_snd (p ≫ fst S T) (p ≫ snd S T) v
  have e : lift (p ≫ fst S T) (p ≫ snd S T) = p := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  rwa [e] at h

/-- The coCartesian sections at `v` are those of the part of the family over `v`, compatibly with
evaluation. -/
theorem exists_iso_fibre_coCartesianSections {p : X ⟶ S ⊗ T} (hp : IsCoCartesianFibration p)
    (v : T _⦋0⦌) (M : K ⟶ S) :
    ∃ Ψ : (coCartesianSections (familyAt p v) (fst K (Δ[0] : SSet.{u}) ≫ M) : SSet.{u}) ≅
        (fibre (coCartesianSectionsProj p (M ▷ T)) v : SSet.{u}),
      ∀ k, Ψ.hom ≫ (fibre _ v).ι ≫ coCartesianSectionsEval p (M ▷ T) k =
        coCartesianSectionsEval (familyAt p v) (fst _ _ ≫ M) k ≫ (fibre (p ≫ snd S T) v).ι := by
  have sq := isPullback_familyAt p v
  let g : K ⊗ (Δ[0] : SSet.{u}) ⟶ S := fst _ _ ≫ M
  obtain ⟨ψ, hψ, hψι⟩ := exists_isIso_coCartesianSections_of_isPullback sq hp g
  obtain ⟨χ, hχ, hχe⟩ := exists_isIso_coCartesianSections_fibre p (M ▷ T) v
  have hg : g ≫ lift (𝟙 S) (SSet.const v) =
      K ◁ (SSet.const v : (Δ[0] : SSet.{u}) ⟶ T) ≫ M ▷ T := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;> simp [g]
  have hev : ∀ k, ψ ≫ coCartesianSectionsEval p _ k =
      coCartesianSectionsEval (familyAt p v) g k ≫ (fibre (p ≫ snd S T) v).ι := fun k => by
    rw [coCartesianSectionsEval, coCartesianSectionsEval, comp_lift_const_assoc,
      ← MonoidalClosed.uncurry_natural_left, reassoc_of% hψι, whiskerRight_fst,
      Category.assoc, ← MonoidalClosed.uncurry_natural_right, Category.assoc]
  revert ψ
  rw [hg]
  intro ψ hψ _ hev
  refine ⟨asIso ψ ≪≫ @asIso _ _ _ _ χ hχ, fun k => ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Category.assoc]
  rw [hχe, hev]

/-- **Restriction of coCartesian sections preserves colimits** when the family at `v` has them
and its transports preserve them. -/
theorem preservesColimitsOfShape_coCartesianSectionsRestrict [Quasicategory S] {p : X ⟶ S ⊗ T}
    (hp : IsCoCartesianFibration p) (v : T _⦋0⦌)
    (hcol : ∀ s, HasColimitsOfShape L (fibre (familyAt p v) s : SSet.{u}))
    (hF : ∀ {s t : S _⦋0⦌} (f : Edge s t), ∃ F, IsAssociatedFunctor (familyAt p v) f F ∧
      PreservesColimitsOfShape L F)
    {M : K ⟶ S} {N : K' ⟶ S} (a : K' ⟶ K) (ha : a ≫ M = N)
    (R : (fibre (coCartesianSectionsProj p (M ▷ T)) v : SSet.{u}) ⟶
      fibre (coCartesianSectionsProj p (N ▷ T)) v)
    (hR : ∀ k, R ≫ (fibre _ v).ι ≫ coCartesianSectionsEval p (N ▷ T) k =
      (fibre _ v).ι ≫ coCartesianSectionsEval p (M ▷ T) (a.app _ k)) :
    PreservesColimitsOfShape L R := by
  subst ha
  have hq : IsCoCartesianFibration (familyAt p v) := hp.of_isPullback (isPullback_familyAt p v)
  -- evaluations into the fibres
  have hev : ∀ {P : SSet.{u}} (N : P ⟶ S) (k : P _⦋0⦌),
      ∃ ev : (coCartesianSections (familyAt p v) (fst P (Δ[0] : SSet.{u}) ≫ N) : SSet.{u}) ⟶
          (fibre (familyAt p v) (N.app _ k) : SSet.{u}),
        ev ≫ (fibre _ _).ι = coCartesianSectionsEval (familyAt p v) (fst _ _ ≫ N) k :=
    fun N k => ⟨Subcomplex.lift _ (range_le_fibre _ _ _ (by
      rw [coCartesianSectionsEval_comp, lift_fst_assoc, const_comp])), Subcomplex.lift_ι _ _⟩
  choose ev hev using @hev
  obtain ⟨Ψ, hΨ⟩ := exists_iso_fibre_coCartesianSections hp v M
  obtain ⟨Ψ', hΨ'⟩ := exists_iso_fibre_coCartesianSections hp v (a ≫ M)
  suffices h : PreservesColimitsOfShape L (Ψ.hom ≫ R ≫ Ψ'.inv) by
    have h' := h.iso_comp_iso Ψ.symm Ψ'
    simpa using h'
  intro h x hh
  obtain ⟨hx, -⟩ := id hh
  refine (isColimitCocone_coCartesianSections_iff hq rfl hcol hF (ev (a ≫ M)) (hev (a ≫ M))
    (ι₁_comp_comp_eq_const _ hx)).2 fun k => ?_
  have hk := (isColimitCocone_coCartesianSections_iff hq rfl hcol hF (ev M) (hev M) hx).1 hh
    (a.app _ k)
  have key : (Ψ.hom ≫ R ≫ Ψ'.inv) ≫ ev (a ≫ M) k = ev M (a.app _ k) := by
    refine (cancel_mono (fibre (familyAt p v) ((a ≫ M).app _ k)).ι).1
      ((cancel_mono (fibre (p ≫ snd S T) v).ι).1 ?_)
    refine Eq.trans ?_ ((congrArg (· ≫ (fibre (p ≫ snd S T) v).ι) (hev M (a.app _ k))).trans
      (hΨ (a.app _ k)).symm).symm
    refine ((congrArg (· ≫ (fibre (p ≫ snd S T) v).ι) ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) (hev (a ≫ M) k)))).trans (Category.assoc _ _ _)).trans ?_
    rw [← hΨ' k, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hR]
  rw [Category.assoc, ← NatTrans.comp_app_apply, key]
  exact hk

end InfinityCat
