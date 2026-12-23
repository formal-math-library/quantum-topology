import Canon.Lemmas.GeometricCanonicalBasis.DerivedSections
import Canon.Lemmas.GeometricCanonicalBasis.HomologyBasis
import Canon.Lemmas.GeometricCanonicalBasis.InverseImage.Germs
import Canon.Lemmas.Links3.TwistedHomology.MapHomology

/-!
# Inverse images of complexes in the pro-étale topology

Let `f : Y ⟶ X` be a morphism of schemes. A morphism from a complex `K` of sheaves of
`ℚ̄_ℓ`-modules on `X` to the derived direct image of a complex `L` on `Y` makes `L` the inverse
image of `K` if it gives isomorphisms from the derived sections over `U` to those over `V`, for all
morphisms `V ⟶ U` over `f` that look like the map to the ring of germs.

## Main results

* `isLocalInverseImage_homology`: the criterion for the cohomology sheaves of complexes.
* `quasiIso_of_isGermPair`: the criterion for maps of complexes of sheaves.
* `AdicComplex.isIso_homEquiv_symm_of_isGermPair`: the criterion in the derived category.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section Elements

variable {S T : ShortComplex AddCommGrpCat.{u}} {φ : S ⟶ T}

private theorem exists_iCycles (S : ShortComplex AddCommGrpCat.{u}) {x : S.X₂} (hx : S.g x = 0) :
    ∃ c, S.iCycles c = x :=
  (ShortComplex.ab_exact_iff _).1
    (ShortComplex.exact_of_f_is_kernel (.mk S.iCycles S.g S.iCycles_g) S.cyclesIsKernel) x hx

private theorem exists_toCycles (S : ShortComplex AddCommGrpCat.{u}) {c : S.cycles}
    (hc : S.homologyπ c = 0) : ∃ w, S.toCycles w = c :=
  (ShortComplex.ab_exact_iff _).1 (ShortComplex.exact_of_g_is_cokernel
    (.mk S.toCycles S.homologyπ S.toCycles_comp_homologyπ) S.homologyIsCokernel) c hc

/-- A map of complexes of abelian groups that is injective on homology reflects boundaries. -/
theorem exists_eq_of_injective_homologyMap (h : Function.Injective (ShortComplex.homologyMap φ))
    {x : S.X₂} (hx : S.g x = 0) {w : T.X₁} (hw : φ.τ₂ x = T.f w) : ∃ z, S.f z = x := by
  obtain ⟨c, rfl⟩ := exists_iCycles S hx
  have h₁ : ShortComplex.cyclesMap φ c = T.toCycles w := by
    refine (AddCommGrpCat.mono_iff_injective T.iCycles).1 inferInstance ?_
    refine (ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ) c).trans (hw.trans ?_)
    exact (ConcreteCategory.congr_hom T.toCycles_i w).symm
  have h₂ : S.homologyπ c = 0 := h <| by
    refine (ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ) c).trans ?_
    refine (congrArg T.homologyπ h₁).trans ?_
    exact (ConcreteCategory.congr_hom T.toCycles_comp_homologyπ w).trans (map_zero _).symm
  obtain ⟨z, rfl⟩ := exists_toCycles S h₂
  exact ⟨z, (ConcreteCategory.congr_hom S.toCycles_i z).symm⟩

/-- If a map of complexes of abelian groups is surjective on homology, then every cycle is the image
of a cycle up to a boundary. -/
theorem exists_eq_add_of_surjective_homologyMap
    (h : Function.Surjective (ShortComplex.homologyMap φ)) {y : T.X₂} (hy : T.g y = 0) :
    ∃ x, S.g x = 0 ∧ ∃ w, y = φ.τ₂ x + T.f w := by
  obtain ⟨c, rfl⟩ := exists_iCycles T hy
  obtain ⟨a, ha⟩ := h (T.homologyπ c)
  obtain ⟨b, rfl⟩ := (AddCommGrpCat.epi_iff_surjective S.homologyπ).1 inferInstance a
  obtain ⟨w, hw⟩ := exists_toCycles T (c := c - ShortComplex.cyclesMap φ b) (by
    rw [map_sub, sub_eq_zero, ← ha]
    exact ConcreteCategory.congr_hom (ShortComplex.homologyπ_naturality φ) b)
  refine ⟨S.iCycles b, ConcreteCategory.congr_hom S.iCycles_g b, w, ?_⟩
  have h₁ := (ConcreteCategory.congr_hom T.toCycles_i w).symm.trans (congrArg T.iCycles hw)
  rw [map_sub] at h₁
  exact (eq_add_of_sub_eq' (h₁.trans (congrArg (_ - ·)
    (ConcreteCategory.congr_hom (ShortComplex.cyclesMap_i φ) b))).symm)

end Elements

/-- Let `G` be an exact functor with a right adjoint `F`. The adjoint of the map of homology that a
map `φ : G S ⟶ T` gives is on cycles the adjoint of `φ`. -/
theorem exists_comp_homEquiv_homologyMap {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [Abelian D] {G : C ⥤ D} {F : D ⥤ C} [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (adj : G ⊣ F) {S : ShortComplex C} {T : ShortComplex D}
    (φ : S.map G ⟶ T) : ∃ z : S.cycles ⟶ F.obj T.cycles,
      z ≫ F.map T.iCycles = S.iCycles ≫ adj.homEquiv S.X₂ T.X₂ φ.τ₂ ∧
        S.homologyπ ≫ adj.homEquiv _ _ ((S.mapHomologyIso G).inv ≫ ShortComplex.homologyMap φ) =
          z ≫ F.map T.homologyπ := by
  have h₁ : ((S.mapCyclesIso G).inv ≫ ShortComplex.cyclesMap φ) ≫ T.iCycles =
      G.map S.iCycles ≫ φ.τ₂ := by
    rw [Category.assoc, ShortComplex.cyclesMap_i, Iso.inv_comp_eq]
    exact (congrArg (· ≫ φ.τ₂) (S.mapCyclesIso_hom_iCycles G)).symm.trans (Category.assoc _ _ _)
  have h₂ : G.map S.homologyπ ≫ (S.mapHomologyIso G).inv ≫ ShortComplex.homologyMap φ =
      ((S.mapCyclesIso G).inv ≫ ShortComplex.cyclesMap φ) ≫ T.homologyπ := by
    have h := S.homologyπ_comp_mapHomologyIso_hom G
    rw [← Iso.eq_comp_inv, Category.assoc] at h
    rw [Category.assoc, ← ShortComplex.homologyπ_naturality, h, Category.assoc,
      Iso.inv_hom_id_assoc, Category.assoc]
  exact ⟨adj.homEquiv _ _ ((S.mapCyclesIso G).inv ≫ ShortComplex.cyclesMap φ),
    (adj.homEquiv_naturality_right _ _).symm.trans
      ((congrArg _ h₁).trans (adj.homEquiv_naturality_left _ _)),
    (adj.homEquiv_naturality_left _ _).symm.trans
      ((congrArg _ h₂).trans (adj.homEquiv_naturality_right _ _))⟩

variable {X Y : Scheme.{u}} {f : Y ⟶ X} {ℓ : ℕ} [Fact ℓ.Prime]

section Homology

variable {M : AdicSheaf ℓ X} {N : AdicSheaf ℓ Y} (β : M ⟶ (AdicSheaf.pushforward ℓ f).obj N)

/-- The section over `V` that a morphism to a direct image gives for a section over `U`. -/
def AdicSheaf.restrictApp {V : Y.ProEt} {U : X.ProEt} (v : V ⟶ (proEtBaseChange f).obj U)
    (x : M.val.obj (op U)) : N.val.obj (op V) :=
  N.val.map v.op (β.val.app (op U) x)

/-- The sections that a morphism to a direct image gives are compatible with restriction. -/
theorem AdicSheaf.restrictApp_restrict {V W : Y.ProEt} {U U' : X.ProEt}
    {v : V ⟶ (proEtBaseChange f).obj U} {w : W ⟶ (proEtBaseChange f).obj U'} {i : W ⟶ V}
    {k : U' ⟶ U} (e : w ≫ (proEtBaseChange f).map k = i ≫ v) (x : M.val.obj (op U)) :
    AdicSheaf.restrictApp β w (M.val.restrictₛₗ k.op x) =
      N.val.restrictₛₗ i.op (AdicSheaf.restrictApp β v x) := by
  refine (congrArg (N.val.map w.op) (app_restrict β k x)).trans ?_
  refine (restrict_restrict w ((proEtBaseChange f).map k) (β.val.app (op U) x)).trans ?_
  refine Eq.trans ?_ (restrict_restrict i v (β.val.app (op U) x)).symm
  exact N.val.congr_map_apply (congrArg Quiver.Hom.op e) _

variable {S : ShortComplex (AdicSheaf ℓ X)} {T : ShortComplex (AdicSheaf ℓ Y)}

/-- The cohomology sheaf of a complex `T` on `Y` is locally the inverse image of the one of a
complex `S` on `X` if the complexes of sections have the same cohomology, for all pairs that look
like the map to the ring of germs. -/
theorem isLocalInverseImage_homology {ψ : S.homology ⟶ (AdicSheaf.pushforward ℓ f).obj T.homology}
    {z : S.cycles ⟶ (AdicSheaf.pushforward ℓ f).obj T.cycles}
    {β : S.X₂ ⟶ (AdicSheaf.pushforward ℓ f).obj T.X₂}
    (hz : z ≫ (AdicSheaf.pushforward ℓ f).map T.iCycles = S.iCycles ≫ β)
    (hψ : S.homologyπ ≫ ψ = z ≫ (AdicSheaf.pushforward ℓ f).map T.homologyπ)
    (h₁ : ∀ ⦃V : Y.ProEt⦄ ⦃U : X.ProEt⦄ (v : V ⟶ (proEtBaseChange f).obj U), IsGermPair f v →
      ∀ x : S.X₂.val.obj (op U), S.g.val.app (op U) x = 0 → ∀ w : T.X₁.val.obj (op V),
        AdicSheaf.restrictApp β v x = T.f.val.app (op V) w → ∃ z, S.f.val.app (op U) z = x)
    (h₂ : ∀ ⦃V : Y.ProEt⦄ ⦃U : X.ProEt⦄ (v : V ⟶ (proEtBaseChange f).obj U), IsGermPair f v →
      ∀ y : T.X₂.val.obj (op V), T.g.val.app (op V) y = 0 → ∃ x, S.g.val.app (op U) x = 0 ∧
        ∃ w, y = AdicSheaf.restrictApp β v x + T.f.val.app (op V) w) :
    IsLocalInverseImage (Scheme.ProEt.topology Y) (presheafHom ψ) := by
  have hz' {V : Y.ProEt} {U : X.ProEt} (v : V ⟶ (proEtBaseChange f).obj U)
      (c : S.cycles.val.obj (op U)) : T.iCycles.val.app (op V) (AdicSheaf.restrictApp z v c) =
        AdicSheaf.restrictApp β v (S.iCycles.val.app (op U) c) :=
    (app_restrict T.iCycles v _).trans
      (congrArg (fun α : S.cycles ⟶ (AdicSheaf.pushforward ℓ f).obj T.X₂ ↦
        T.X₂.val.map v.op (α.val.app (op U) c)) hz)
  have hψ' {V : Y.ProEt} {U : X.ProEt} (v : V ⟶ (proEtBaseChange f).obj U)
      (c : S.cycles.val.obj (op U)) : AdicSheaf.restrictApp ψ v (S.homologyπ.val.app (op U) c) =
        T.homologyπ.val.app (op V) (AdicSheaf.restrictApp z v c) :=
    (congrArg (fun α : S.cycles ⟶ (AdicSheaf.pushforward ℓ f).obj T.homology ↦
      T.homology.val.map v.op (α.val.app (op U) c)) hψ).trans (app_restrict T.homologyπ v _).symm
  constructor
  · intro V s
    obtain ⟨P, hP, h⟩ := exists_local_lift T.homologyπ s
    refine (Scheme.ProEt.topology Y).transitive hP _ fun W i hi ↦ ?_
    obtain ⟨t, ht⟩ := h i hi
    refine mem_topology_of_isGermPair f (U := .mk (𝟙 X)) (proEtLift f (W.hom ≫ f)
      (Category.comp_id _)) fun W' g U k v hv _ ↦ ?_
    obtain ⟨x, hx, w, hw⟩ := h₂ v hv (T.iCycles.val.app (op W') (T.cycles.val.restrictₛₗ g.op t))
      (app_comp_apply T.iCycles_g _)
    obtain ⟨c, rfl⟩ := exists_iCycles_eq x hx
    refine ⟨U, v, S.homologyπ.val.app (op U) c, ?_⟩
    have h₃ : T.cycles.val.restrictₛₗ g.op t =
        AdicSheaf.restrictApp z v c + T.toCycles.val.app (op W') w := by
      refine injective_app T.iCycles _ (hw.trans ?_)
      rw [map_add, hz', app_comp_apply T.toCycles_i]
    have h₄ := congrArg (T.homologyπ.val.app (op W')) h₃
    rw [map_add, app_comp_apply T.toCycles_comp_homologyπ, ← hψ', app_restrict, ht] at h₄
    exact ((h₄.trans (add_zero _)).symm).trans (restrict_restrict g i s)
  · intro V U g m hm
    obtain ⟨P, hP, h⟩ := exists_local_lift S.homologyπ m
    have hF := CoverPreserving.of_isContinuous (proEtBaseChange f) (Scheme.ProEt.topology X)
      (Scheme.ProEt.topology Y)
    refine (Scheme.ProEt.topology Y).transitive ((Scheme.ProEt.topology Y).pullback_stable g
      (hF.cover_preserve hP)) _ ?_
    rintro W i ⟨U₁, k₁, g₁, hk₁, e⟩
    obtain ⟨c, hc⟩ := h k₁ hk₁
    have h₀ : T.homologyπ.val.app (op W) (AdicSheaf.restrictApp z g₁ c) = 0 := by
      rw [← hψ', hc]
      refine (AdicSheaf.restrictApp_restrict ψ (i := i) (v := g) e.symm m).trans ?_
      exact (congrArg _ hm).trans (map_zero _)
    obtain ⟨P', hP', h'⟩ := exists_local_eq_of_app_eq_zero
      (S := .mk T.toCycles T.homologyπ T.toCycles_comp_homologyπ)
      (ShortComplex.exact_of_g_is_cokernel _ T.homologyIsCokernel) _ h₀
    refine (Scheme.ProEt.topology Y).transitive hP' _ fun W₂ a ha ↦ ?_
    obtain ⟨w, hw⟩ := h' a ha
    refine mem_topology_of_isGermPair f (a ≫ g₁) fun W₃ b U₃ k v hv e₃ ↦ ?_
    refine ⟨U₃, k ≫ k₁, v, ?_, ?_⟩
    · rw [Functor.map_comp, reassoc_of% e₃, ← e, Category.assoc, Category.assoc]
    · obtain ⟨y, hy⟩ := h₁ v hv (S.iCycles.val.app _ (S.cycles.val.restrictₛₗ k.op c))
        (app_comp_apply S.iCycles_g _) (T.X₁.val.restrictₛₗ b.op w) (by
          rw [← hz', AdicSheaf.restrictApp_restrict z (i := b ≫ a) (v := g₁)
            (e₃.trans (Category.assoc _ _ _).symm) c, ← restrict_restrict, ← hw, ← app_restrict,
            app_comp_apply T.toCycles_i])
      have h₃ : S.toCycles.val.app _ y = S.cycles.val.restrictₛₗ k.op c :=
        injective_app S.iCycles _ ((app_comp_apply S.toCycles_i y).trans hy)
      refine (restrict_restrict k k₁ m).symm.trans ?_
      refine (congrArg (S.homology.val.restrictₛₗ k.op) hc.symm).trans ?_
      rw [← app_restrict, ← h₃, app_comp_apply S.toCycles_comp_homologyπ]
      rfl

end Homology

section Complex

variable {M : CochainComplex (AdicSheaf ℓ X) ℤ} {N : CochainComplex (AdicSheaf ℓ Y) ℤ}
  (b : M ⟶ ((AdicSheaf.pushforward ℓ f).mapHomologicalComplex (.up ℤ)).obj N)

/-- The map of complexes of sections given by a map of complexes to a direct image. -/
def AdicSheaf.sectionsHom {V : Y.ProEt} {U : X.ProEt} (v : V ⟶ (proEtBaseChange f).obj U) :
    ((AdicSheaf.sections ℓ U).mapHomologicalComplex (.up ℤ)).obj M ⟶
      ((AdicSheaf.sections ℓ V).mapHomologicalComplex (.up ℤ)).obj N :=
  ((AdicSheaf.sections ℓ U).mapHomologicalComplex _).map b ≫
    (NatTrans.mapHomologicalComplex (AdicSheaf.restrict f v) (.up ℤ)).app N

/-- A map from a complex on `X` to the direct image of a complex on `Y` makes the second one the
inverse image of the first one, up to quasi-isomorphism, if it is a quasi-isomorphism on sections
for all pairs that look like the map to the ring of germs. -/
theorem quasiIso_of_isGermPair
    (h : ∀ ⦃V : Y.ProEt⦄ ⦃U : X.ProEt⦄ (v : V ⟶ (proEtBaseChange f).obj U), IsGermPair f v →
      QuasiIso (AdicSheaf.sectionsHom b v)) :
    QuasiIso
      (((AdicSheaf.pullbackPushforwardAdjunction ℓ f).mapComplexes.homEquiv M N).symm b) := by
  let adj := AdicSheaf.pullbackPushforwardAdjunction ℓ f
  refine ⟨fun n ↦ (quasiIsoAt_iff_isIso_homologyMap _ n).2 ?_⟩
  let φ : (M.sc n).map (AdicSheaf.pullback ℓ f) ⟶ N.sc n :=
    (HomologicalComplex.shortComplexFunctor _ _ n).map ((adj.mapComplexes.homEquiv M N).symm b)
  obtain ⟨z, hz, hψ⟩ := exists_comp_homEquiv_homologyMap adj φ
  have hβ : adj.homEquiv (M.X n) (N.X n) φ.τ₂ = b.f n :=
    (adj.homEquiv_unit _ _ _).trans (HomologicalComplex.congr_hom
      ((adj.mapComplexes.homEquiv_unit _ _ _).symm.trans
        ((adj.mapComplexes.homEquiv M N).apply_symm_apply b)) n)
  have h₀ {V : Y.ProEt} {U : X.ProEt} (v : V ⟶ (proEtBaseChange f).obj U) (hv : IsGermPair f v) :
      Function.Bijective (HomologicalComplex.homologyMap (AdicSheaf.sectionsHom b v) n) :=
    have := (quasiIsoAt_iff_isIso_homologyMap _ n).1 ((h v hv).quasiIsoAt n)
    ConcreteCategory.bijective_of_isIso _
  have h₁ := (isLocalInverseImage_homology (hz.trans (congrArg _ hβ)) hψ
    (fun V U v hv x hx w hw ↦ exists_eq_of_injective_homologyMap
      (φ := (HomologicalComplex.shortComplexFunctor _ _ n).map (AdicSheaf.sectionsHom b v))
        (h₀ v hv).1 hx hw)
    fun V U v hv y hy ↦ exists_eq_add_of_surjective_homologyMap
      (φ := (HomologicalComplex.shortComplexFunctor _ _ n).map (AdicSheaf.sectionsHom b v))
        (h₀ v hv).2 hy).isIso_homEquiv_symm
  let i := (M.sc n).mapHomologyIso (AdicSheaf.pullback ℓ f)
  exact (isIso_comp_left_iff i.inv (ShortComplex.homologyMap φ)).1
    ((congrArg IsIso ((adj.homEquiv _ _).symm_apply_apply _)).mp h₁)

end Complex

namespace AdicComplex

private theorem isIso_homEquiv_symm_of_injective {K : HomotopyCategory.Plus (AdicSheaf ℓ X)}
    {L : HomotopyCategory.Plus (AdicSheaf ℓ Y)} (hK : ∀ n, Injective (K.obj.as.X n))
    (hL : ∀ n, Injective (L.obj.as.X n))
    (φ : Plus.Qh.obj K ⟶ (pushforward ℓ f).obj (Plus.Qh.obj L))
    (h : ∀ ⦃V : Y.ProEt⦄ ⦃U : X.ProEt⦄ (v : V ⟶ (proEtBaseChange f).obj U), IsGermPair f v →
      IsIso (sectionsMap φ v)) :
    IsIso (((pullbackPushforwardAdjunction ℓ f).homEquiv _ _).symm φ) := by
  let adj := AdicSheaf.pullbackPushforwardAdjunction ℓ f
  obtain ⟨g, hg⟩ := adj.exists_eq_homEquiv_symm hL ((adj.derivedPlus.homEquiv _ _).symm φ)
  obtain ⟨g, rfl⟩ := ObjectProperty.homMk_surjective g
  obtain ⟨b, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective g
  have hφ := (adj.derivedPlus.homEquiv _ _).symm.injective
    (hg.trans (adj.derivedPlus_homEquiv_symm hL _).symm)
  have hb := quasiIso_of_isGermPair (M := K.obj.as) (N := L.obj.as) b fun V U v hv ↦ by
    have h₁ := h v hv
    have h₂ := unit_comp_derivedMap (AdicSheaf.restrict (ℓ := ℓ) f v) (M := K) (N := L)
      (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map b))
    have h₃ : ((AdicSheaf.sections ℓ U).mapHomotopyCategoryPlus.map (X := K)
        (Y := (AdicSheaf.pushforward ℓ f).mapHomotopyCategoryPlus.obj L)
          (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map b)) ≫
        (compositionMap (AdicSheaf.restrict f v)).app L).hom =
      (HomotopyCategory.quotient _ _).map (AdicSheaf.sectionsHom b v) :=
      (congrArg (_ ≫ ·) (compositionMap_app_hom _ _)).trans
        ((HomotopyCategory.quotient _ _).map_comp _ _).symm
    refine (isIso_Qh_map_iff_quasiIso h₃).1 ?_
    have h₄ := (AdicSheaf.sections ℓ U).isIso_rightDerivedUnit_of_injective hK
    have h₅ := (AdicSheaf.sections ℓ V).isIso_rightDerivedUnit_of_injective hL
    rw [hφ] at h₁
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h₅ (h₂ ▸ IsIso.comp_isIso' h₄ h₁)
  have h₁ : (adj.mapHomotopyPlus.homEquiv K L).symm
        (ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map b)) =
      ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map
        ((adj.mapComplexes.homEquiv K.obj.as L.obj.as).symm b)) := by
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    apply ObjectProperty.hom_ext
    exact ((HomotopyCategory.quotient _ _).map_comp _ _).symm
  have h₂ := (isIso_Qh_map_iff_quasiIso
    (K := (AdicSheaf.pullback ℓ f).mapHomotopyCategoryPlus.obj K) (L := L)
    (f := ObjectProperty.homMk ((HomotopyCategory.quotient _ _).map _)) rfl).2 hb
  change IsIso ((adj.derivedPlus.homEquiv _ _).symm φ)
  rw [hg, h₁]
  exact IsIso.comp_isIso' inferInstance h₂

/-- **Criterion for inverse images of complexes.**  A morphism from `K` to the derived direct image
of `L` makes `L` the inverse image of `K` if it is an isomorphism on derived sections for all pairs
that look like the map to the ring of germs. -/
theorem isIso_homEquiv_symm_of_isGermPair {K : AdicComplex ℓ X} {L : AdicComplex ℓ Y}
    (φ : K ⟶ (pushforward ℓ f).obj L)
    (h : ∀ ⦃V : Y.ProEt⦄ ⦃U : X.ProEt⦄ (v : V ⟶ (proEtBaseChange f).obj U), IsGermPair f v →
      IsIso (sectionsMap φ v)) :
    IsIso (((pullbackPushforwardAdjunction ℓ f).homEquiv K L).symm φ) := by
  have key {Z : Scheme.{u}} (K : AdicComplex ℓ Z) : ∃ M : HomotopyCategory.Plus (AdicSheaf ℓ Z),
      (∀ n, Injective (M.obj.as.X n)) ∧ Nonempty (Plus.Qh.obj M ≅ K) :=
    have ⟨M, hM, h⟩ := StatementNotions.WebsterWilliamson.exists_injective_iso _ K
    ⟨(HomotopyCategory.Plus.quotient _).obj M, hM, h⟩
  obtain ⟨M, hM, ⟨e⟩⟩ := key K
  obtain ⟨N, hN, ⟨e'⟩⟩ := key L
  have h₁ := isIso_homEquiv_symm_of_injective hM hN (e.hom ≫ φ ≫ (pushforward ℓ f).map e'.inv)
    fun V U v hv ↦ by
      have h₂ := h v hv
      have h₃ : sectionsMap (e.hom ≫ φ ≫ (pushforward ℓ f).map e'.inv) v =
          (sections ℓ U).map e.hom ≫ sectionsMap φ v ≫ (sections ℓ V).map e'.inv := by
        have h₄ := (restrictSections f v).naturality e'.inv
        rw [sectionsMap, sectionsMap, Functor.map_comp, Functor.map_comp, Category.assoc,
          Category.assoc, Category.assoc, ← h₄]
        rfl
      rw [h₃]
      infer_instance
  rw [Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_right_symm,
    isIso_comp_left_iff, isIso_comp_right_iff] at h₁
  exact h₁

end AdicComplex

end ComparisonTheorems.GeometricCanonicalBasis
