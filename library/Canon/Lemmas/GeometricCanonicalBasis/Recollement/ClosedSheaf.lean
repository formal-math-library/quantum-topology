import Canon.Lemmas.GeometricCanonicalBasis.FreeSheaf
import Canon.Lemmas.GeometricCanonicalBasis.PullbackExact
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.ClosedSite
import Canon.Lemmas.GeometricCanonicalBasis.Restriction

/-!
# Sheaves on a closed subscheme and on its open complement

Let `i : Z ⟶ X` be a closed immersion and `j : U ⟶ X` the open complement. The direct image of
sheaves of `ℚ̄_ℓ`-modules along `i` is fully faithful and vanishes on `U`. If `j` is quasi-compact,
then a sheaf on `X` is zero as soon as its inverse images on `Z` and `U` are.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D] {F : C ⥤ D}
  [RepresentablyFlat F] {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [F.IsContinuous J K] {R : Sheaf J RingCat.{u + 1}} {S : Sheaf K RingCat.{u + 1}}
  (φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj S)
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [Presheaf.IsLocallyInjective K (extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom)]
  [Presheaf.IsLocallySurjective K (extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom)]

/-- If the inverse image of a sheaf of modules is zero, then its sections vanish locally for the
topology induced by the functor between the sites. -/
theorem functorPushforward_mem_of_isZero {M : SheafOfModules.{u + 1} R}
    (hM : IsZero ((SheafOfModules.pullback.{u + 1} φ).obj M)) {U : C} (m : M.val.obj (op U))
    {T : Sieve U} (hT : ∀ ⦃V : C⦄ (f : V ⟶ U), M.val.presheaf.map f.op m = 0 → T f) :
    T.functorPushforward F ∈ K (F.obj U) := by
  have h : IsZero ((sheafExtension φ).obj M) := hM.of_iso
    (((sheafExtensionAdjunction φ).leftAdjointUniq
      (SheafOfModules.pullbackPushforwardAdjunction.{u + 1} φ)).app M)
  have h' : IsZero (((sheafExtension φ).obj M).val.presheaf.obj (op (F.obj U))) :=
    (SheafOfModules.forget S ⋙ PresheafOfModules.toPresheaf _ ⋙
      (evaluation _ _).obj (op (F.obj U))).map_isZero h
  refine K.superset_covering ?_ (Presheaf.equalizerSieve_mem K (CategoryTheory.toSheafify K
    (extension F M.val.presheaf)) ((toExtension (𝟙 (F.obj U)) : M.val.presheaf.obj (op U) ⟶ _) m) 0
      ((AddCommGrpCat.subsingleton_of_isZero h').elim _ _))
  intro W f hf
  have hf' : (toExtension f : M.val.presheaf.obj (op U) ⟶ _) m = 0 := by
    have := ConcreteCategory.congr_hom (toExtension_map (G := M.val.presheaf) f (𝟙 (F.obj U))) m
    rw [Category.comp_id] at this
    exact this.symm.trans (Eq.trans hf (map_zero _))
  obtain ⟨V, k, g, hg, hk⟩ := (toExtension_eq_zero_iff (M := M.val) f m).1 hf'
  exact ⟨V, k, g, hT k hk, hg.symm⟩

end

variable (ℓ : ℕ) [Fact ℓ.Prime] {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The direct image from a closed subscheme is faithful. -/
instance faithful_pushforward : (AdicSheaf.pushforward ℓ i).Faithful := by
  have : (SheafOfModules.toSheaf (coefficientSheaf ℓ Z) ⋙
      (proEtBaseChange i).sheafPushforwardContinuous AddCommGrpCat.{u + 1} (Scheme.ProEt.topology X)
        (Scheme.ProEt.topology Z)).Faithful := inferInstance
  have : (AdicSheaf.pushforward ℓ i ⋙ SheafOfModules.toSheaf (coefficientSheaf ℓ X)).Faithful :=
    this
  exact Functor.Faithful.of_comp _ (SheafOfModules.toSheaf (coefficientSheaf ℓ X))

variable {ℓ} in
/-- Sections of the constant sheaf on a closed subscheme come from the whole scheme locally. -/
theorem mem_topology_of_coefficientMap {W : Z.ProEt} (r : (coefficientSheaf ℓ Z).obj.obj (op W))
    (S : Sieve W) (hS : ∀ (V : X.ProEt) (c : (proEtBaseChange i).obj V ⟶ W)
      (r' : (coefficientSheaf ℓ X).obj.obj (op V)),
      (coefficientMap ℓ i).hom.app (op V) r' = (coefficientSheaf ℓ Z).obj.map c.op r → S c) :
    S ∈ Scheme.ProEt.topology Z W := by
  refine (Scheme.ProEt.topology Z).transitive
    (Presheaf.imageSieve_mem (Scheme.ProEt.topology Z) (coefficientDesc i ℓ) r) S ?_
  rintro W' b ⟨d, hd⟩
  obtain ⟨U, h, r', rfl⟩ := exists_toExtension_ring_eq d
  refine mem_topology_of_forall_lift i h _ fun V _ f c hc ↦ ?_
  refine hS V (c ≫ b) ((coefficientSheaf ℓ X).obj.map f.op r') ?_
  have h₁ := ConcreteCategory.congr_hom ((coefficientMap ℓ i).hom.naturality f.op) r'
  have h₂ := ConcreteCategory.congr_hom ((coefficientSheaf ℓ Z).obj.map_comp h.op c.op)
    ((coefficientMap ℓ i).hom.app (op U) r')
  have h₃ := ConcreteCategory.congr_hom ((coefficientSheaf ℓ Z).obj.map_comp b.op c.op) r
  have h₄ := extensionDescApp_apply (coefficientMap ℓ i).hom h r'
  refine h₁.trans (Eq.trans ?_ h₃.symm)
  refine Eq.trans ?_ (congrArg ((coefficientSheaf ℓ Z).obj.map c.op) (h₄.symm.trans hd))
  refine Eq.trans ?_ h₂
  rw [← op_comp, hc]
  rfl

/-- The direct image from a closed subscheme is full. -/
instance full_pushforward : (AdicSheaf.pushforward ℓ i).Full where
  map_surjective {M N} g := by
    let G := (proEtBaseChange i).sheafPushforwardContinuous AddCommGrpCat.{u + 1}
      (Scheme.ProEt.topology X) (Scheme.ProEt.topology Z)
    obtain ⟨g', hg'⟩ : ∃ g' : (SheafOfModules.toSheaf _).obj M ⟶ (SheafOfModules.toSheaf _).obj N,
      G.map g' = (SheafOfModules.toSheaf _).map g := G.map_surjective _
    let e (W : Z.ProEtᵒᵖ) (m : M.val.obj W) : N.val.obj W := g'.hom.app W m
    have he (V : X.ProEt) (m : M.val.obj (op ((proEtBaseChange i).obj V))) :
        e _ m = g.val.app (op V) m :=
      congrArg (fun k : (SheafOfModules.toSheaf (coefficientSheaf ℓ X)).obj
        ((AdicSheaf.pushforward ℓ i).obj M) ⟶ _ ↦ k.hom.app (op V) m) hg'
    have he' {W W' : Z.ProEt} (c : W' ⟶ W) (m : M.val.obj (op W)) :
        N.val.restrictₛₗ c.op (e (op W) m) = e (op W') (M.val.restrictₛₗ c.op m) :=
      (ConcreteCategory.congr_hom (g'.hom.naturality c.op) m).symm
    have h (W : Z.ProEt) (r : (coefficientSheaf ℓ Z).obj.obj (op W)) (m : M.val.obj (op W)) :
        e (op W) (r • m) = r • e (op W) m := by
      refine N.isSheaf.isSeparated _ _ (mem_topology_of_coefficientMap i r
        (Presheaf.equalizerSieve (F := N.val.presheaf) _ _) fun V c r' h ↦ ?_) _ _ fun _ _ h ↦ h
      change N.val.restrictₛₗ c.op (e (op W) (r • m)) = N.val.restrictₛₗ c.op (r • e (op W) m)
      rw [he', he, map_smulₛₗ, map_smulₛₗ, he', he]
      let m' : M.val.obj (op ((proEtBaseChange i).obj V)) := M.val.restrictₛₗ c.op m
      let n' : N.val.obj (op ((proEtBaseChange i).obj V)) := g.val.app (op V) m'
      exact (congrArg (fun x : (coefficientSheaf ℓ Z).obj.obj _ ↦ g.val.app (op V) (x • m'))
        h.symm).trans (((g.val.app (op V)).hom.map_smul r' m').trans
          (congrArg (fun x : (coefficientSheaf ℓ Z).obj.obj _ ↦ x • n') h))
    exact ⟨⟨PresheafOfModules.homMk g'.hom fun W ↦ h W.unop⟩,
      (SheafOfModules.toSheaf _).map_injective hg'⟩

section Complement

variable {ℓ} {i} {U : Scheme.{u}} {j : U ⟶ X} [IsOpenImmersion j]

omit [IsClosedImmersion i] in
/-- A sheaf has no nonzero sections over the empty scheme. -/
theorem subsingleton_of_isEmpty (F : AdicSheaf ℓ X) (V : X.ProEt) [IsEmpty V.left] :
    Subsingleton (F.val.obj (op V)) :=
  ⟨fun s t ↦ F.isSheaf.isSeparated _ _ (Scheme.ProEt.bot_mem_topology V) s t fun _ _ h ↦ h.elim⟩

set_option backward.isDefEq.respectTransparency false in
/-- A sheaf whose inverse image on an open subscheme is zero has no sections over schemes that map
to the open subscheme. -/
theorem subsingleton_of_isZero_pullback {F : AdicSheaf ℓ X}
    (hF : IsZero ((AdicSheaf.pullback ℓ j).obj F)) {V : X.ProEt}
    (hV : ∀ v, (V.hom : V.left ⟶ X) v ∈ Set.range j) : Subsingleton (F.val.obj (op V)) := by
  have hF' : IsZero ((AdicSheaf.restriction ℓ j).obj F) :=
    hF.of_iso ((restrictionIsoPullback ℓ j).app F)
  have hV' : Set.range (V.hom : V.left ⟶ X) ⊆ Set.range j := by
    rintro _ ⟨v, rfl⟩
    exact hV v
  let g := IsOpenImmersion.lift j V.hom hV'
  have hg : g ≫ j = V.hom := IsOpenImmersion.lift_fac j V.hom hV'
  have : WeaklyEtale (g ≫ j) := hg ▸ (inferInstance : WeaklyEtale V.hom)
  have : WeaklyEtale g := .of_comp g j
  let e : V ≅ (proEtMap j).obj (.mk g) := MorphismProperty.Over.isoMk (Iso.refl _) (by
    refine (Category.id_comp _).trans ?_
    exact hg)
  have : Subsingleton (F.val.presheaf.obj (op ((proEtMap j).obj (.mk g)))) :=
    subsingleton_of_isZero hF' (.mk g)
  exact (ConcreteCategory.bijective_of_isIso (F.val.presheaf.map e.inv.op)).1.subsingleton

omit [IsClosedImmersion i] in
/-- The inverse image on the open complement of a direct image from a closed subscheme is zero. -/
theorem isZero_pullback_pushforward (h : Disjoint (Set.range i) (Set.range j)) (F : AdicSheaf ℓ Z) :
    IsZero ((AdicSheaf.pullback ℓ j).obj ((AdicSheaf.pushforward ℓ i).obj F)) := by
  refine IsZero.of_iso ?_ ((restrictionIsoPullback ℓ j).app _).symm
  refine (IsZero.iff_id_eq_zero _).2 ?_
  ext ⟨W⟩ s
  have : IsEmpty ((proEtBaseChange i).obj ((proEtMap j).obj W)).left := ⟨fun y ↦ by
    have := congrArg (fun f : ((proEtBaseChange i).obj ((proEtMap j).obj W)).left ⟶ X ↦ f y)
      (pullback.condition (f := ((proEtMap j).obj W).hom) (g := i))
    refine h.le_bot ⟨⟨_, this.symm⟩, ⟨_, rfl⟩⟩⟩
  exact (subsingleton_of_isEmpty F ((proEtBaseChange i).obj ((proEtMap j).obj W))).elim _ _

/-- A sheaf is zero if its inverse images on a closed subscheme and on the open complement are. -/
theorem isZero_of_isCompl [QuasiCompact j] (h : IsCompl (Set.range i) (Set.range j))
    {F : AdicSheaf ℓ X} (hi : IsZero ((AdicSheaf.pullback ℓ i).obj F))
    (hj : IsZero ((AdicSheaf.pullback ℓ j).obj F)) : IsZero F := by
  refine (IsZero.iff_id_eq_zero _).2 ?_
  ext ⟨V⟩ s
  have : QuasiCompact j.opensRange.ι := j.isoOpensRange_inv_comp ▸ inferInstance
  refine F.isSheaf.isSeparated V (Presheaf.equalizerSieve (F := F.val.presheaf) s 0)
    (mem_topology_of_functorPushforward_mem i (U := j.opensRange) ?_
      (functorPushforward_mem_of_isZero (coefficientMap ℓ i) hi s fun V f hf ↦ ?_)
      fun V f hf ↦ ?_) _ _ fun _ _ hf ↦ hf
  · exact fun x ↦ (h.codisjoint.top_le (Set.mem_univ x)).symm
  · exact hf.trans (map_zero _).symm
  · exact (subsingleton_of_isZero_pullback hj hf).elim _ _

end Complement

end ComparisonTheorems.GeometricCanonicalBasis
