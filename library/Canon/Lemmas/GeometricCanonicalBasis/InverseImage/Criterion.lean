import Canon.Lemmas.GeometricCanonicalBasis.FilteredPullback

/-!
# A criterion for inverse images

Let `F : C ⥤ D` be a functor between sites and `φ` a morphism from a presheaf `P` on `C` to the
direct image of a presheaf `Q` on `D`. We say that `Q` is locally the inverse image of `P` if
locally every section of `Q` comes from a section of `P`, and sections of `P` that become zero in
`Q` are zero locally. For sheaves of modules this means that the adjoint morphism from the inverse
image of `P` to `Q` is an isomorphism.

## Main definitions

* `IsLocalInverseImage`: the presheaf `Q` is locally the inverse image of `P`.

## Main results

* `IsLocalInverseImage.isIso_homEquiv_symm`: inverse images of sheaves of modules.
* `IsLocalInverseImage.of_isLocallyBijective`: the condition passes to the associated sheaves.
-/

universe u

open CategoryTheory Opposite

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [Category.{u} D] {F : C ⥤ D}

section

variable {P : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}} {Q : Dᵒᵖ ⥤ AddCommGrpCat.{u + 1}}

/-- The sieve of the morphisms along which a section of `Q` comes from a section of `P`. -/
def liftSieve (φ : P ⟶ F.op ⋙ Q) {V : D} (s : Q.obj (op V)) : Sieve V where
  arrows W f := ∃ (U : C) (h : W ⟶ F.obj U) (m : P.obj (op U)),
    Q.map h.op (φ.app (op U) m) = Q.map f.op s
  downward_closed := by
    rintro W Z f ⟨U, h, m, e⟩ g
    refine ⟨U, g ≫ h, m, ?_⟩
    rw [op_comp, op_comp, Q.map_comp, Q.map_comp]
    exact congrArg (Q.map g.op) e

/-- The sieve of the morphisms along which a section of `P` is zero. -/
def zeroSieve {V : D} {U : C} (h : V ⟶ F.obj U) (m : P.obj (op U)) : Sieve V where
  arrows W f := ∃ (U' : C) (k : U' ⟶ U) (h' : W ⟶ F.obj U'),
    h' ≫ F.map k = f ≫ h ∧ P.map k.op m = 0
  downward_closed := by
    rintro W Z f ⟨U', k, h', e, hm⟩ g
    exact ⟨U', k, g ≫ h', by rw [Category.assoc, Category.assoc, e], hm⟩

/-- The presheaf `Q` is locally the inverse image of the presheaf `P` by the morphism `φ` from `P`
to the direct image of `Q`. -/
structure IsLocalInverseImage (K : GrothendieckTopology D) (φ : P ⟶ F.op ⋙ Q) : Prop where
  /-- Locally every section of `Q` comes from a section of `P`. -/
  liftSieve_mem {V : D} (s : Q.obj (op V)) : liftSieve φ s ∈ K V
  /-- Sections of `P` that become zero in `Q` are zero locally. -/
  zeroSieve_mem {V : D} {U : C} (h : V ⟶ F.obj U) (m : P.obj (op U)) :
    Q.map h.op (φ.app (op U) m) = 0 → zeroSieve h m ∈ K V

/-- If `Q` is locally the inverse image of `P`, then the same holds for presheaves with locally
bijective morphisms from `P` and from `Q`. -/
theorem IsLocalInverseImage.of_isLocallyBijective {J : GrothendieckTopology C}
    {K : GrothendieckTopology D} [F.IsContinuous J K] [RepresentablyFlat F]
    {P' : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}} {Q' : Dᵒᵖ ⥤ AddCommGrpCat.{u + 1}} {φ : P ⟶ F.op ⋙ Q}
    (h : IsLocalInverseImage K φ) {φ' : P' ⟶ F.op ⋙ Q'} (α : P ⟶ P') (β : Q ⟶ Q')
    [Presheaf.IsLocallySurjective J α] [Presheaf.IsLocallyInjective K β]
    [Presheaf.IsLocallySurjective K β] (w : α ≫ φ' = φ ≫ F.op.whiskerLeft β) :
    IsLocalInverseImage K φ' := by
  have hw (U : C) (m : P.obj (op U)) :
      φ'.app (op U) (α.app (op U) m) = β.app (op (F.obj U)) (φ.app (op U) m) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app w (op U)) m
  constructor
  · intro V s
    refine K.transitive (Presheaf.imageSieve_mem K β s) _ fun W f ⟨t, ht⟩ ↦ ?_
    refine K.superset_covering ?_ (h.liftSieve_mem t)
    rintro Z g ⟨U, a, m, e⟩
    refine ⟨U, a, α.app _ m, ?_⟩
    rw [op_comp, Q'.map_comp, hw]
    refine (NatTrans.naturality_apply β a.op _).symm.trans ((congrArg (β.app _) e).trans ?_)
    exact (NatTrans.naturality_apply β g.op t).trans (congrArg (Q'.map g.op) ht)
  · intro V U g m hm
    have hF := CoverPreserving.of_isContinuous F J K
    refine K.transitive (K.pullback_stable g (hF.cover_preserve
      (Presheaf.imageSieve_mem J α m))) _ ?_
    rintro W f ⟨U₁, k₁, h₁, ⟨m₁, hm₁⟩, e⟩
    have h2 : β.app _ (Q.map h₁.op (φ.app _ m₁)) = β.app _ 0 := by
      refine (NatTrans.naturality_apply β h₁.op _).trans ?_
      have h3 : Q'.map h₁.op (φ'.app _ (P'.map k₁.op m)) = 0 := by
        refine (congrArg (Q'.map h₁.op) (NatTrans.naturality_apply φ' k₁.op m)).trans ?_
        refine (ConcreteCategory.congr_hom (Q'.map_comp (F.map k₁).op h₁.op) _).symm.trans ?_
        rw [← op_comp, ← e, op_comp, Q'.map_comp]
        exact (congrArg (Q'.map f.op) hm).trans (map_zero _)
      rw [← hm₁, hw] at h3
      exact h3.trans (map_zero _).symm
    refine K.transitive (Presheaf.equalizerSieve_mem K β _ _ h2) _ fun Z a ha ↦ ?_
    refine K.superset_covering ?_ (h.zeroSieve_mem (a ≫ h₁) m₁ ?_)
    · rintro Y b ⟨U₂, k₂, h₃, e₂, hm₂⟩
      refine ⟨U₂, k₂ ≫ k₁, h₃, ?_, ?_⟩
      · rw [F.map_comp, reassoc_of% e₂, ← e, Category.assoc, Category.assoc]
      · rw [op_comp, P'.map_comp]
        refine (congrArg (P'.map k₂.op) hm₁).symm.trans ?_
        refine (NatTrans.naturality_apply α k₂.op m₁).symm.trans ?_
        exact (congrArg (α.app _) hm₂).trans (map_zero _)
    · rw [op_comp, Q.map_comp]
      exact ha.trans (map_zero _)

end

section Sheaf

variable {J : GrothendieckTopology C} {K : GrothendieckTopology D} [F.IsContinuous J K]
  {R : Sheaf J RingCat.{u + 1}} {S : Sheaf K RingCat.{u + 1}}
  {φ : R ⟶ (F.sheafPushforwardContinuous RingCat.{u + 1} J K).obj S}
  {M : SheafOfModules.{u + 1} R} {N : SheafOfModules.{u + 1} S}
  (ψ : M ⟶ (SheafOfModules.pushforward φ).obj N)

/-- The underlying morphism of presheaves of a morphism to the direct image of a sheaf of
modules. -/
abbrev presheafHom : M.val.presheaf ⟶ F.op ⋙ N.val.presheaf :=
  (PresheafOfModules.toPresheaf R.obj).map ψ.val

variable {ψ} [RepresentablyFlat F] [HasSheafify K AddCommGrpCat.{u + 1}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [Presheaf.IsLocallyInjective K (extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom)]
  [Presheaf.IsLocallySurjective K (extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom)]

/-- If a sheaf of modules is locally an inverse image, then it is the inverse image. -/
theorem IsLocalInverseImage.isIso_homEquiv_symm (h : IsLocalInverseImage K (presheafHom ψ)) :
    IsIso (((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv M N).symm ψ) := by
  let α := extensionDesc (F := F) (G := R.obj) (H := S.obj) φ.hom
  let g : extensionModules (F := F) M.val ⟶ (PresheafOfModules.restrictScalars α).obj N.val :=
    (extensionModulesHomEquiv (M := M.val) (N := N.val) φ.hom).symm ψ.val
  let g' : (extensionModules (F := F) M.val).presheaf ⟶ N.val.presheaf :=
    (PresheafOfModules.toPresheaf _).map g
  have hg {V : D} {U : C} (h : V ⟶ F.obj U) (m : M.val.presheaf.obj (op U)) :
      g'.app (op V) ((toExtension h : M.val.presheaf.obj (op U) ⟶ _) m) =
        N.val.presheaf.map h.op ((presheafHom ψ).app (op U) m) :=
    extensionModulesHomEquiv_symm_apply φ.hom ψ.val h m
  have : Presheaf.IsLocallySurjective K g' := ⟨fun {V} s ↦ by
    refine K.superset_covering ?_ (h.liftSieve_mem s)
    rintro W f ⟨U, h, m, e⟩
    exact ⟨(toExtension h : M.val.presheaf.obj (op U) ⟶ _) m, (hg h m).trans e⟩⟩
  have : Presheaf.IsLocallyInjective K g' := ⟨fun {V} x y hxy ↦ by
    obtain ⟨U, h₁, m, hm⟩ := exists_toExtension_eq (V := V.unop) M.val (x - y)
    refine K.superset_covering ?_ (h.zeroSieve_mem h₁ m ((hg h₁ m).symm.trans
      ((congrArg (g'.app V) hm).trans ((map_sub (g'.app V).hom x y).trans (sub_eq_zero.2 hxy)))))
    rintro W f ⟨U', k, h', e, h0⟩
    let E := extension F M.val.presheaf
    have h1 : E.map f.op (x - y) = 0 := by
      rw [← hm]
      refine (ConcreteCategory.congr_hom (toExtension_map (G := M.val.presheaf) f h₁) m).trans ?_
      rw [← e, ← map_toExtension]
      exact (congrArg (toExtension h' : M.val.presheaf.obj (op U') ⟶ _) h0).trans (map_zero _)
    exact sub_eq_zero.1 ((map_sub (E.map f.op).hom x y).symm.trans h1)⟩
  have : IsIso ((presheafToSheaf K _).map g') := (K.W_iff _).1 (K.W_of_isLocallyBijective g')
  have h₁ : IsIso (((sheafExtensionAdjunction φ).homEquiv M N).symm ψ) := by
    have h₂ := (PresheafOfModules.toSheaf_map_sheafificationHomEquiv_symm α g).trans
      ((sheafificationAdjunction K AddCommGrpCat).homEquiv_counit
        (extensionModules M.val).presheaf ((SheafOfModules.toSheaf S).obj N) g')
    have h₃ : ((sheafExtensionAdjunction φ).homEquiv M N).symm ψ =
        (PresheafOfModules.sheafificationHomEquiv α).symm g := by
      refine (Equiv.symm_apply_eq _).2 (Eq.symm ?_)
      refine congr($(Adjunction.mkOfHomEquiv_homEquiv _) M N _).trans (SheafOfModules.hom_ext ?_)
      refine (congrArg (extensionModulesHomEquiv (N := N.val) φ.hom)
        ((PresheafOfModules.sheafificationHomEquiv α).apply_symm_apply g)).trans ?_
      exact (extensionModulesHomEquiv φ.hom).apply_symm_apply ψ.val
    rw [h₃]
    exact (isIso_iff_of_reflects_iso ((PresheafOfModules.sheafificationHomEquiv α).symm g)
      (SheafOfModules.toSheaf.{u + 1} S)).1 (h₂ ▸ IsIso.comp_isIso' this inferInstance)
  have h₂ : ((SheafOfModules.pullbackPushforwardAdjunction φ).homEquiv M N).symm ψ =
      ((SheafOfModules.pullbackPushforwardAdjunction φ).leftAdjointUniq
        (sheafExtensionAdjunction φ)).hom.app M ≫
          ((sheafExtensionAdjunction φ).homEquiv M N).symm ψ := by
    rw [Equiv.symm_apply_eq, Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app, ← Adjunction.homEquiv_unit,
      Equiv.apply_symm_apply]
  rw [h₂]
  infer_instance

end Sheaf

end ComparisonTheorems.GeometricCanonicalBasis
