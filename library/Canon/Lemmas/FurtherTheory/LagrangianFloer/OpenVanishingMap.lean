/-
Pull back of vanishing cycles along open embeddings.
-/
import Canon.FurtherTheory.LagrangianFloer.VanishingMap
import Canon.Lemmas.FurtherTheory.LagrangianFloer.DirectImage
import Canon.Lemmas.MicrolocalSheaf.Derived.Cut
import Canon.Lemmas.Homology.ConeFunctor

/-!
# Pull back of vanishing cycles along open embeddings

Direct images commute with restriction to an open subspace, and restriction preserves K-injective
complexes.  So vanishing cycles are local: pull back along an open embedding is a quasi-isomorphism.

## Main results

* `FurtherTheory.LagrangianFloer.quasiIso_vanishingCyclesMap`: pull back along an open embedding is
  a quasi-isomorphism.
-/

open CategoryTheory Limits TopologicalSpace Opposite TopCat.Sheaf.Microlocal Topology

noncomputable section

namespace FurtherTheory.LagrangianFloer

attribute [local instance] MicrolocalSheaf.pullback_preservesFiniteLimits
  MicrolocalSheaf.pullback_additive

variable {k : Type} [CommRing k] {U U' : TopCat.{0}} {G : U' ⟶ U}

/-- A map to a direct image along an open embedding has a quasi-isomorphism as adjunct if and only
if it is a quasi-isomorphism on the open subspace. -/
theorem quasiIso_adjunct_iff (hG : IsOpenEmbedding G) {C : SheafComplex k U}
    {C' : SheafComplex k U'} (c : C ⟶ (directImageFunctor k G).obj C') :
    QuasiIso (((imageAdjunction k G).homEquiv _ _).symm c) ↔
      QuasiIso (((openRestrict hG).mapHomologicalComplex (.up ℤ)).map c) := by
  have hc : IsIso ((imageAdjunction k G).counit.app C') :=
    have : ∀ n, IsIso (((imageAdjunction k G).counit.app C').f n) := fun n =>
      have := isIso_openCounit (R := k) hG
      inferInstanceAs (IsIso ((TopCat.Sheaf.pullbackPushforwardAdjunction
        (ModuleCat.{0} k) G).counit.app (C'.X n)))
    HomologicalComplex.Hom.isIso_of_components _
  let r := NatIso.mapHomologicalComplex (hG.sheafPullbackIso (ModuleCat.{0} k)) (.up ℤ)
  rw [Adjunction.homEquiv_counit, quasiIso_iff_comp_right]
  exact quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk (r.app _) (r.app _) (r.hom.naturality c).symm)

variable {f : U → ℂ} {f' : U' → ℂ} (hf : ∀ u, f' u = f (G u))

/-- The cover of an open subspace is an open subspace of the cover. -/
theorem isOpenEmbedding_expCoverMap (hG : IsOpenEmbedding G) :
    IsOpenEmbedding (expCoverMap (exp_coverLog hf) : expCover f' ⟶ expCover f) := by
  refine ⟨.of_comp (expCoverMap (exp_coverLog hf)).hom.continuous continuous_subtype_val
    ((hG.isEmbedding.prodMap .id).comp .subtypeVal), ?_⟩
  have h : Set.range (expCoverMap (exp_coverLog hf) : expCover f' ⟶ expCover f) =
      (expProjection f : expCover f ⟶ U) ⁻¹' Set.range G := by
    ext p
    refine ⟨fun ⟨q, hq⟩ => ⟨q.1.1, congrArg (fun p => p.1.1) hq⟩, fun ⟨u, hu⟩ => ?_⟩
    exact ⟨⟨(u, p.1.2), p.2.trans ((congrArg f hu.symm).trans (hf u).symm)⟩,
      Subtype.ext (Prod.ext hu rfl)⟩
  rw [h]
  exact hG.isOpen_range.preimage (expProjection f).hom.continuous

/-- The part of the cover over an open subset of the open subspace. -/
theorem map_expProjection_functor (hG : IsOpenEmbedding G) (V : Opens U') :
    (Opens.map (expProjection f)).obj (hG.functor.obj V) =
      (isOpenEmbedding_expCoverMap hf hG).functor.obj ((Opens.map (expProjection f')).obj V) := by
  ext p
  refine ⟨fun ⟨u, hu, hp⟩ => ⟨⟨(u, p.1.2), p.2.trans ((congrArg f hp.symm).trans (hf u).symm)⟩, hu,
    Subtype.ext (Prod.ext hp rfl)⟩, ?_⟩
  rintro ⟨q, hq, rfl⟩
  exact ⟨q.1.1, hq, rfl⟩

/-- Direct images along the projection of the cover commute with restriction to an open subspace. -/
def directImageRestrictIso (hG : IsOpenEmbedding G) :
    TopCat.Sheaf.pushforward (ModuleCat.{0} k) (expProjection f) ⋙ openRestrict hG ≅
      openRestrict (isOpenEmbedding_expCoverMap hf hG) ⋙
        TopCat.Sheaf.pushforward (ModuleCat.{0} k) (expProjection f') :=
  NatIso.ofComponents
    (fun F => ObjectProperty.isoMk _ (NatIso.ofComponents
      (fun V => F.obj.mapIso (eqToIso (congrArg op (map_expProjection_functor hf hG V.unop))))
      (fun {V W} i => by
        change F.obj.map _ ≫ F.obj.map _ = F.obj.map _ ≫ F.obj.map _
        rw [← F.obj.map_comp, ← F.obj.map_comp]
        rfl)))
    (fun g => ObjectProperty.hom_ext _ (by
      ext V : 2
      exact (g.hom.naturality _).symm))

/-- Over an open subspace the direct image of a map of K-injective complexes on the cover has a
quasi-isomorphism as adjunct if the map has. -/
theorem quasiIso_adjunct_map_expProjection (hG : IsOpenEmbedding G)
    {I : SheafComplex k (expCover f)} {I' : SheafComplex k (expCover f')} [I.IsKInjective]
    [I'.IsKInjective]
    (e : I ⟶ (directImageFunctor k (expCoverMap (exp_coverLog hf))).obj I')
    (he : QuasiIso (((imageAdjunction k (expCoverMap (exp_coverLog hf))).homEquiv _ _).symm e)) :
    QuasiIso (((imageAdjunction k G).homEquiv ((directImageFunctor k (expProjection f)).obj I)
      ((directImageFunctor k (expProjection f')).obj I')).symm
        ((directImageFunctor k (expProjection f)).map e)) := by
  have hG' := isOpenEmbedding_expCoverMap hf hG
  have hK (J : SheafComplex k (expCover f)) (_ : J.IsKInjective) :
      CochainComplex.IsKInjective (((openRestrict hG').mapHomologicalComplex (.up ℤ)).obj J) :=
    (extendByZeroRestrictAdjunction hG').isKInjective_mapHomologicalComplex_obj J
  have h₁ := hK I inferInstance
  have h₂ := hK _ ((TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{0} k)
    (expCoverMap (exp_coverLog hf))).isKInjective_mapHomologicalComplex_obj I')
  have h₃ := (quasiIso_adjunct_iff hG' e).1 he
  let r := NatIso.mapHomologicalComplex (directImageRestrictIso (k := k) hf hG) (.up ℤ)
  exact (quasiIso_adjunct_iff hG _).2 ((quasiIso_iff_of_arrow_mk_iso _ _
    (Arrow.isoMk (r.app _) (r.app _) (r.hom.naturality e).symm)).2
      (quasiIso_directImage_map (expProjection f')
        (((openRestrict hG').mapHomologicalComplex (.up ℤ)).map e)))

/-- Inverse images along the two sides of the square of covers agree. -/
def inverseImageCoverIso : inverseImageFunctor k (expProjection f) ⋙
    inverseImageFunctor k (expCoverMap (exp_coverLog hf)) ≅
      inverseImageFunctor k G ⋙ inverseImageFunctor k (expProjection f') :=
  Adjunction.leftAdjointUniq
    ((imageAdjunction k (expProjection f)).comp (imageAdjunction k (expCoverMap (exp_coverLog hf))))
    ((imageAdjunction k G).comp (imageAdjunction k (expProjection f')))

/-- The adjunct of an extension to the resolutions on the covers. -/
theorem map_toResolution_comp_adjunct {C : SheafComplex k U} {C' : SheafComplex k U'}
    {c : C ⟶ (directImageFunctor k G).obj C'}
    {e : (resolution k _).obj ((inverseImageFunctor k (expProjection f)).obj C) ⟶
      (directImageFunctor k (expCoverMap (exp_coverLog hf))).obj
        ((resolution k _).obj ((inverseImageFunctor k (expProjection f')).obj C'))}
    (he : (toCoverDirectImage k f).app C ≫ (directImageFunctor k (expProjection f)).map e =
      c ≫ (directImageFunctor k G).map ((toCoverDirectImage k f').app C')) :
    (inverseImageFunctor k (expCoverMap (exp_coverLog hf))).map
        ((toResolution k _).app ((inverseImageFunctor k (expProjection f)).obj C)) ≫
          ((imageAdjunction k (expCoverMap (exp_coverLog hf))).homEquiv _ _).symm e =
      (inverseImageCoverIso hf).hom.app C ≫ (inverseImageFunctor k (expProjection f')).map
        (((imageAdjunction k G).homEquiv _ _).symm c) ≫
          (toResolution k _).app ((inverseImageFunctor k (expProjection f')).obj C') := by
  let a := imageAdjunction k (expProjection f)
  let a' := imageAdjunction k (expProjection f')
  let b := imageAdjunction k (expCoverMap (exp_coverLog hf))
  let g := imageAdjunction k G
  have h₁ {Z} (y : (inverseImageFunctor k (expProjection f')).obj
      ((inverseImageFunctor k G).obj C) ⟶ Z) :
        (a.comp b).homEquiv C Z ((inverseImageCoverIso hf).hom.app C ≫ y) =
          (g.comp a').homEquiv C Z y :=
    ((a.comp b).homEquiv_naturality_right _ _).trans ((congrArg (· ≫ _)
      (Adjunction.homEquiv_leftAdjointUniq_hom_app (a.comp b) (g.comp a') C)).trans
        ((g.comp a').homEquiv_unit _ _ _).symm)
  have h₂ : b.homEquiv _ _ ((inverseImageFunctor k (expCoverMap (exp_coverLog hf))).map
      ((toResolution k _).app _) ≫ (b.homEquiv _ _).symm e) = (toResolution k _).app _ ≫ e :=
    (b.homEquiv_naturality_left _ _).trans (congrArg (_ ≫ ·) (Equiv.apply_symm_apply _ _))
  have h₃ : a'.homEquiv _ _ ((inverseImageFunctor k (expProjection f')).map
      ((g.homEquiv _ _).symm c) ≫ (toResolution k _).app _) =
        (g.homEquiv _ _).symm c ≫ (toCoverDirectImage k f').app C' :=
    (a'.homEquiv_naturality_left _ _).trans (congrArg (_ ≫ ·) (a'.homEquiv_unit _ _ _))
  refine ((a.comp b).homEquiv C _).injective (Eq.trans ?_ (h₁ _).symm)
  rw [Adjunction.comp_homEquiv, Adjunction.comp_homEquiv]
  refine (congrArg (a.homEquiv _ _) h₂).trans (Eq.trans ?_ (congrArg (g.homEquiv _ _) h₃).symm)
  refine Eq.trans ?_ ((g.homEquiv_naturality_right _ _).trans
    ((congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans he.symm)).symm
  exact (a.homEquiv_unit _ _ _).trans ((congrArg (_ ≫ ·)
    ((directImageFunctor k (expProjection f)).map_comp _ _)).trans (Category.assoc _ _ _).symm)

section Cone

variable {P P' : TopCat.{0}} {i : P ⟶ U} {i' : P' ⟶ U'} {j : P' ⟶ P} (h : j ≫ i = i' ≫ G)

/-- A map with a quasi-isomorphism as adjunct restricts to a quasi-isomorphism. -/
theorem quasiIso_restrictHom {C : SheafComplex k U} {C' : SheafComplex k U'}
    (c : C ⟶ (directImageFunctor k G).obj C')
    (hc : QuasiIso (((imageAdjunction k G).homEquiv _ _).symm c)) : QuasiIso (restrictHom k h c) :=
  have : QuasiIso ((inverseImageFunctor k i').map (((imageAdjunction k G).homEquiv _ _).symm c)) :=
    inferInstance
  inferInstanceAs (QuasiIso ((pullbackSquareIso k h).hom.app C ≫ _))

/-- A map of cones given by two maps with quasi-isomorphisms as adjuncts is a quasi-isomorphism. -/
theorem quasiIso_restrictCone {A B : SheafComplex k U} {a : A ⟶ B} {A' B' : SheafComplex k U'}
    {a' : A' ⟶ B'} (s : A ⟶ (directImageFunctor k G).obj A')
    (t : B ⟶ (directImageFunctor k G).obj B') (w : a ≫ t = s ≫ (directImageFunctor k G).map a')
    (hs : QuasiIso (((imageAdjunction k G).homEquiv _ _).symm s))
    (ht : QuasiIso (((imageAdjunction k G).homEquiv _ _).symm t)) :
    QuasiIso (restrictCone h s t w) := by
  have h₁ := @DerivedCategory.quasiIso_mappingCone_map _ _ _ _ _ _ _
    ((inverseImageFunctor k j).map ((inverseImageFunctor k i).map a))
    ((inverseImageFunctor k i').map a') (restrictHom k h s) (restrictHom k h t)
    ((map_comp_restrictHom h a t).trans ((congrArg _ w).trans (restrictHom_comp_map h s a').symm))
    (quasiIso_restrictHom h s hs) (quasiIso_restrictHom h t ht)
  exact (quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (CochainComplex.mappingCone.mapHomologicalComplexIso ((inverseImageFunctor k i).map a)
      (TopCat.Sheaf.pullback (ModuleCat.{0} k) j)) (Iso.refl _) (Category.comp_id _).symm)).2 h₁

/-- **Vanishing cycles are local**: pull back along an open embedding is a quasi-isomorphism, if
the coefficients on the open subspace are the restriction of those on the space. -/
theorem quasiIso_vanishingCyclesMap (hG : IsOpenEmbedding G) {C : SheafComplex k U}
    {C' : SheafComplex k U'} (c : C ⟶ (directImageFunctor k G).obj C')
    (hc : QuasiIso (((imageAdjunction k G).homEquiv _ _).symm c)) :
    QuasiIso (vanishingCyclesMap k h (exp_coverLog hf) c) := by
  obtain ⟨-, _, _, -⟩ := resolution_spec k ((inverseImageFunctor k (expProjection f)).obj C)
  obtain ⟨-, _, _, -⟩ := resolution_spec k ((inverseImageFunctor k (expProjection f')).obj C')
  let w := exists_resolution_map k (exp_coverLog hf) c
  have he : QuasiIso (((imageAdjunction k (expCoverMap (exp_coverLog hf))).homEquiv _ _).symm
      w.choose) := by
    refine (quasiIso_iff_comp_left ((inverseImageFunctor k (expCoverMap (exp_coverLog hf))).map
      ((toResolution k _).app _)) _).1 ?_
    rw [map_toResolution_comp_adjunct hf w.choose_spec]
    have h₁ : QuasiIso ((inverseImageFunctor k (expProjection f')).map
      (((imageAdjunction k G).homEquiv _ _).symm c)) := inferInstance
    exact (quasiIso_iff_comp_left ((inverseImageCoverIso hf).hom.app C) _).2 (quasiIso_comp _ _)
  exact quasiIso_restrictCone h _ _ _ hc (quasiIso_adjunct_map_expProjection hf hG w.choose he)

end Cone

end FurtherTheory.LagrangianFloer

end
