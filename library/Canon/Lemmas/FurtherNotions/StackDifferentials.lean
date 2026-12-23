import Canon.ClassicalLanglands.StackLineBundle.Module
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.IdentityPullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.PullbackTilde
import Canon.Lemmas.ClassicalLanglands.StackLineBundle
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Modules on affine points

On affine points `Spec (A y)` a module with quasi-coherent values is given by modules `M y` over the
algebras `A y` and base changes `M b → M a` that compose. The differentials `Ω[A⁄k]` of the algebras
over a field `k` are not the values of a module: the differentials of the line do not restrict to
those of its origin.

## Main results

* `FurtherNotions.StackDifferentials.exists_iff`.
* `FurtherNotions.StackDifferentials.not_exists_differentials`.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry

namespace FurtherNotions.StackDifferentials

open Scheme.Modules

section Schemes

variable {X Y Z : Scheme.{u}}

/-- A composite of maps of modules acts on a section by one map after the other. -/
theorem comp_app_apply {K L N : X.Modules} (α : K ⟶ L) (β : L ⟶ N) (U : X.Opens) (x : Γ(K, U)) :
    (α ≫ β).app U x = β.app U (α.app U x) :=
  rfl

/-- An isomorphism of modules is injective on global sections. -/
theorem injective_app {N N' : X.Modules} (e : N ≅ N') : Function.Injective (e.hom.app ⊤) :=
  (ConcreteCategory.bijective_of_isIso (e.hom.app ⊤)).1

/-- Inverse images of global sections. -/
theorem pullbackSectionHom_top (f : X ⟶ Y) (M : Y.Modules) (x : Γ(M, ⊤)) :
    pullbackSectionHom f M (U := ⊤) (V := ⊤) le_rfl x =
      ((pullbackPushforwardAdjunction f).unit.app M).app ⊤ x :=
  res_self _

/-- Sections pulled back in two steps. -/
theorem pullbackComp_inv_pullbackSection (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) {W : Z.Opens}
    {U : Y.Opens} {V : X.Opens} (h₁ : U ≤ g ⁻¹ᵁ W) (h₂ : V ≤ f ⁻¹ᵁ U) (h₃ : V ≤ (f ≫ g) ⁻¹ᵁ W)
    (x : Γ(M, W)) :
    ((pullbackComp f g).inv.app M).app V (pullbackSectionHom (f ≫ g) M h₃ x) =
      pullbackSectionHom f _ h₂ (pullbackSectionHom g M h₁ x) := by
  have h := pullbackComp_hom_pullbackSection f g M h₁ h₂ x
  rw [← h, ← comp_app_apply, Iso.hom_inv_id_app]
  rfl

/-- A composite of comparison maps on pulled back sections. -/
theorem comp_pullbackSection {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (hh : h = f ≫ g)
    {M : Z.Modules} {N : Y.Modules} {P : X.Modules} (l : (pullback g).obj M ⟶ N)
    (l' : (pullback f).obj N ⟶ P) {W : Z.Opens} {U : Y.Opens} {V : X.Opens} (h₁ : U ≤ g ⁻¹ᵁ W)
    (h₂ : V ≤ f ⁻¹ᵁ U) (h₃ : V ≤ h ⁻¹ᵁ W) (x : Γ(M, W)) :
    ((pullbackCongr hh).hom.app M ≫ (pullbackComp f g).inv.app M ≫ (pullback f).map l ≫ l').app V
        (pullbackSectionHom h M h₃ x) =
      l'.app V (pullbackSectionHom f N h₂ (l.app U (pullbackSectionHom g M h₁ x))) := by
  rw [comp_app_apply, comp_app_apply, comp_app_apply, pullbackCongr_hom_pullbackSection,
    pullbackComp_inv_pullbackSection f g M h₁ h₂, pullbackSection_naturality]

/-- Maps out of inverse images compose if they do on the inverse images of global sections, for a
module on which maps are determined by their values there. -/
theorem map_comp_of_sections {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z} (e : f ≫ g = h) {M : Z.Modules}
    {N : Y.Modules} {P : X.Modules}
    (hM : ∀ {Q : Z.Modules} {s t : M ⟶ Q}, (∀ x : Γ(M, ⊤), s.app ⊤ x = t.app ⊤ x) → s = t)
    {l : (pullback g).obj M ⟶ N} {l' : (pullback f).obj N ⟶ P} {l'' : (pullback h).obj M ⟶ P}
    (H : ∀ x : Γ(M, ⊤),
      l''.app ⊤ (pullbackSectionHom h M (U := ⊤) (V := ⊤) le_rfl x) =
        l'.app ⊤ (pullbackSectionHom f N (U := ⊤) (V := ⊤) le_rfl
          (l.app ⊤ (pullbackSectionHom g M (U := ⊤) (V := ⊤) le_rfl x)))) :
    (pullback f).map l ≫ l' =
      (pullbackComp f g).hom.app M ≫ (pullbackCongr e).hom.app M ≫ l'' := by
  refine PullbackCoherence.map_comp_of_eq e ?_
  refine ((pullbackPushforwardAdjunction h).homEquiv _ _).injective (hM fun x => ?_)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  have key := (H x).trans (comp_pullbackSection e.symm l l' (W := ⊤) (U := ⊤) (V := ⊤) le_rfl le_rfl
    le_rfl x).symm
  have hs : pullbackSectionHom h M (U := ⊤) (V := ⊤) le_rfl x =
      ((pullbackPushforwardAdjunction h).unit.app M).app ⊤ x := res_self _
  rw [hs] at key
  exact key

end Schemes

section Tilde

variable {R S : CommRingCat.{u}} (φ : R ⟶ S) {M : ModuleCat.{u} R} {N : ModuleCat.{u} S}

section

variable (z : M →+ N) (hz : ∀ (r : R) x, z (r • x) = φ r • z x)

/-- A map over `φ` as a map to the module with restricted scalars. -/
def toRestrictScalars : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N :=
  ModuleCat.ofHom (Y := (ModuleCat.restrictScalars φ.hom).obj N)
    { toFun := z, map_add' := z.map_add, map_smul' := hz }

set_option backward.isDefEq.respectTransparency false in
/-- The map from the inverse image of the module of `M` to that of `N` given by a map from `M` to
`N` over `φ`. -/
def pullbackTildeMap : (pullback (Spec.map φ)).obj (tilde M) ⟶ tilde N :=
  (((tilde.adjunction (R := R)).comp (pullbackPushforwardAdjunction (Spec.map φ))).homEquiv M
      (tilde N)).symm
    (toRestrictScalars φ z hz ≫ (ModuleCat.restrictScalars φ.hom).map (tilde.isoTop N).hom ≫
      (pushforwardCompΓIso φ).inv.app (tilde N))

set_option backward.isDefEq.respectTransparency false in
/-- On the inverse image of the section `m` the map given by `z` has the value `z m`. -/
theorem pullbackTildeMap_app (m : M) : (pullbackTildeMap φ z hz).app ⊤ (pullbackTildeUnit φ M m) =
    (tilde.isoTop N).hom (z m) := by
  have h := (((tilde.adjunction (R := R)).comp
    (pullbackPushforwardAdjunction (Spec.map φ))).homEquiv M (tilde N)).apply_symm_apply
    (toRestrictScalars φ z hz ≫ (ModuleCat.restrictScalars φ.hom).map (tilde.isoTop N).hom ≫
      (pushforwardCompΓIso φ).inv.app (tilde N))
  rw [Adjunction.homEquiv_unit] at h
  refine Eq.trans (congrArg ((pullbackTildeMap φ z hz).app ⊤) ?_) congr($h m)
  exact res_self (M := (pullback (Spec.map φ)).obj (tilde M)) _

/-- The map given by `z` is `z` on sections. -/
theorem pullbackTildeMap_unit (m : M) : (pullbackTildeMap φ z hz).app ⊤
    (((pullbackPushforwardAdjunction (Spec.map φ)).unit.app (tilde M)).app ⊤
      ((tilde.isoTop M).hom m)) = (tilde.isoTop N).hom (z m) :=
  (congrArg ((pullbackTildeMap φ z hz).app ⊤) (res_self _).symm).trans
    (pullbackTildeMap_app φ z hz m)

end

/-- If the inverse image of the module of `M` is zero, so is every map over `φ` out of `M`. -/
theorem eq_zero_of_subsingleton (h : Subsingleton Γ((pullback (Spec.map φ)).obj (tilde M), ⊤))
    {P : Type u} [AddCommGroup P] [Module S P] {v : M →+ P}
    (hv : ∀ (r : R) x, v (r • x) = φ r • v x) (x : M) : v x = 0 := by
  obtain ⟨w, hw, -⟩ := (isBaseChangeMap_pullbackTildeUnit φ M).existsUnique P v hv
  rw [← hw, Subsingleton.elim (pullbackTildeUnit φ M x) 0, map_zero]

/-- If the inverse image of the module of `M` is isomorphic to that of `N = 0`, every map over `φ`
out of `M` is zero. -/
theorem eq_zero_of_isIso (θ : (pullback (Spec.map φ)).obj (tilde M) ⟶ tilde N) (hθ : IsIso θ)
    (hN : Subsingleton N) {P : Type u} [AddCommGroup P] [Module S P] {v : M →+ P}
    (hv : ∀ (r : R) x, v (r • x) = φ r • v x) (x : M) : v x = 0 := by
  have hΓ : Subsingleton Γ(tilde N, ⊤) :=
    (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
      (tilde.isoTop N).hom)).symm.subsingleton
  exact eq_zero_of_subsingleton φ
    (ConcreteCategory.bijective_of_isIso (θ.app ⊤)).1.subsingleton hv x

/-- A map of quasi-coherent modules on an affine scheme is an isomorphism if it is bijective on
global sections. -/
theorem isIso_of_bijective {F G : (Spec S).Modules} [F.IsQuasicoherent] [G.IsQuasicoherent]
    (α : F ⟶ G) (h : Function.Bijective (α.app ⊤)) : IsIso α := by
  have hF : IsIso (fromTildeΓNatTrans.app F) := isIso_fromTildeΓ_of_isQuasicoherent F
  have hG : IsIso (fromTildeΓNatTrans.app G) := isIso_fromTildeΓ_of_isQuasicoherent G
  have hα : IsIso (moduleSpecΓFunctor.map α) :=
    (ConcreteCategory.isIso_iff_bijective (moduleSpecΓFunctor.map α)).2 h
  have h₁ : IsIso ((moduleSpecΓFunctor ⋙ tilde.functor S).map α) :=
    inferInstanceAs (IsIso ((tilde.functor S).map (moduleSpecΓFunctor.map α)))
  have h₂ : IsIso (fromTildeΓNatTrans.app F ≫ (𝟭 _).map α) :=
    fromTildeΓNatTrans.naturality α ▸ IsIso.comp_isIso' h₁ hG
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (fromTildeΓNatTrans.app F) α hF h₂

/-- The map given by a base change is an isomorphism. -/
theorem isIso_pullbackTildeMap {z : M →+ N} (hz : φ.hom.IsBaseChangeMap z) :
    IsIso (pullbackTildeMap φ z hz.map_smul) := by
  have := isQuasicoherent_pullback_obj (Spec.map φ) (tilde M)
  refine isIso_of_bijective _ ?_
  have he : Function.Bijective (tilde.isoTop N).inv.hom :=
    ConcreteCategory.bijective_of_isIso (tilde.isoTop N).inv
  refine (he.of_comp_iff' _).1 ((isBaseChangeMap_pullbackTildeUnit φ M).bijective_of_comp hz
    ((tilde.isoTop N).inv.hom.comp
      (moduleSpecΓFunctor.map (pullbackTildeMap φ z hz.map_smul)).hom) fun x => ?_)
  exact (congrArg (tilde.isoTop N).inv.hom (pullbackTildeMap_app φ z hz.map_smul x)).trans
    congr($((tilde.isoTop N).hom_inv_id) (z x))

/-- Maps out of the module of `M` agree if they agree on global sections. -/
theorem tilde_hom_ext {Q : (Spec R).Modules} {s t : tilde M ⟶ Q}
    (h : ∀ x : Γ(tilde M, ⊤), s.app ⊤ x = t.app ⊤ x) : s = t := by
  refine ((tilde.adjunction (R := R)).homEquiv M Q).injective (ModuleCat.hom_ext
    (LinearMap.ext fun m => ?_))
  have key (s : tilde M ⟶ Q) := congr($((tilde.adjunction (R := R)).homEquiv_unit (X := M)
    (Y := Q) (f := s)) m)
  exact (key s).trans ((h _).trans (key t).symm)

end Tilde

section GlobalSections

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}

/-- The module on a stack given by quasi-coherent modules on which maps are determined by global
sections and by isomorphisms that compose on global sections. -/
def ofGlobalSections (obj : ∀ y, (π.obj y).left.Modules) (hq : ∀ y, (obj y).IsQuasicoherent)
    (map : ∀ {a b : Y} (f : a ⟶ b), (pullback (π.map f).left).obj (obj b) ⟶ obj a)
    (hmap : ∀ {a b : Y} (f : a ⟶ b), IsIso (map f))
    (hobj : ∀ c {Q} {s t : obj c ⟶ Q}, (∀ x : Γ(obj c, ⊤), s.app ⊤ x = t.app ⊤ x) → s = t)
    (h : ∀ {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) (x : Γ(obj c, ⊤)),
      (map (f ≫ g)).app ⊤
          (pullbackSectionHom (π.map (f ≫ g)).left (obj c) (U := ⊤) (V := ⊤) le_rfl x) =
        (map f).app ⊤ (pullbackSectionHom (π.map f).left (obj b) (U := ⊤) (V := ⊤) le_rfl
          ((map g).app ⊤
            (pullbackSectionHom (π.map g).left (obj c) (U := ⊤) (V := ⊤) le_rfl x)))) :
    StackModule π where
  obj := obj
  map := map
  isIso_map := hmap
  map_comp f g := map_comp_of_sections _ (hobj _) (h f g)
  isQuasicoherent := hq

/-- The comparison maps of two arrows compose to that of the composite on global sections. -/
theorem map_comp_section (L : StackModule π) {a b c : Y} (f : a ⟶ b) (g : b ⟶ c)
    (x : Γ(L.obj c, ⊤)) :
    (L.map (f ≫ g)).app ⊤
        (pullbackSectionHom (π.map (f ≫ g)).left (L.obj c) (U := ⊤) (V := ⊤) le_rfl x) =
      (L.map f).app ⊤ (pullbackSectionHom (π.map f).left (L.obj b) (U := ⊤) (V := ⊤) le_rfl
        ((L.map g).app ⊤
          (pullbackSectionHom (π.map g).left (L.obj c) (U := ⊤) (V := ⊤) le_rfl x))) := by
  rw [L.map_comp_eq]
  exact comp_pullbackSection _ _ _ (W := ⊤) (U := ⊤) (V := ⊤) _ _ _ x

/-- The comparison maps transported along isomorphisms, on inverse images of global sections. -/
theorem comparison_section (L : StackModule π) {N : ∀ y, (π.obj y).left.Modules}
    (e : ∀ y, N y ≅ L.obj y) {a b : Y} (f : a ⟶ b) (x : Γ(N b, ⊤)) :
    ((pullback (π.map f).left).map (e b).hom ≫ L.map f ≫ (e a).inv).app ⊤
        (pullbackSectionHom (π.map f).left (N b) (U := ⊤) (V := ⊤) le_rfl x) =
      (e a).inv.app ⊤ ((L.map f).app ⊤ (pullbackSectionHom (π.map f).left (L.obj b) (U := ⊤)
        (V := ⊤) le_rfl ((e b).hom.app ⊤ x))) :=
  congrArg (fun t => (e a).inv.app ⊤ ((L.map f).app ⊤ t))
    (pullbackSection_naturality (e b).hom _ x)

/-- The comparison maps transported along isomorphisms are isomorphisms. -/
theorem isIso_comparison (L : StackModule π) {N : ∀ y, (π.obj y).left.Modules}
    (e : ∀ y, N y ≅ L.obj y) {a b : Y} (f : a ⟶ b) :
    IsIso ((pullback (π.map f).left).map (e b).hom ≫ L.map f ≫ (e a).inv) :=
  inferInstance

end GlobalSections

section Affine

variable {k : Type u} [CommRing k] {Y : Type w} [Category.{v} Y]
  (A : Y ⥤ (CommAlgCat.{u} (CommRingCat.of k))ᵒᵖ)
  (M : ∀ y, ModuleCat.{u} (CommRingCat.of (A.obj y).unop))

/-- The module on affine points given by modules over their algebras and base changes that
compose. -/
def ofBaseChange (z : ∀ {a b : Y}, (a ⟶ b) → (M b →+ M a))
    (hz : ∀ {a b : Y} (f : a ⟶ b), (A.map f).unop.hom.toRingHom.IsBaseChangeMap (z f))
    (hc : ∀ {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) (x : M c), z (f ≫ g) x = z f (z g x)) :
    StackModule (A ⋙ algSpec (CommRingCat.of k)) :=
  ofGlobalSections (fun y => tilde (M y)) (fun y => inferInstanceAs (tilde (M y)).IsQuasicoherent)
    (fun f => pullbackTildeMap (CommRingCat.ofHom (A.map f).unop.hom.toRingHom) (z f)
      (hz f).map_smul)
    (fun f => isIso_pullbackTildeMap (CommRingCat.ofHom (A.map f).unop.hom.toRingHom) (hz f))
    (fun _ => tilde_hom_ext) fun {a b c} f g x => by
      obtain ⟨m, rfl⟩ := (ConcreteCategory.bijective_of_isIso (tilde.isoTop (M c)).hom).2 x
      have h₁ := pullbackTildeMap_app (CommRingCat.ofHom (A.map f).unop.hom.toRingHom) (z f)
        (hz f).map_smul (z g m)
      have h₂ := pullbackTildeMap_app (CommRingCat.ofHom (A.map g).unop.hom.toRingHom) (z g)
        (hz g).map_smul m
      have h₃ := pullbackTildeMap_app (CommRingCat.ofHom (A.map (f ≫ g)).unop.hom.toRingHom)
        (z (f ≫ g)) (hz (f ≫ g)).map_smul m
      rw [hc] at h₃
      refine h₃.trans (h₁.symm.trans (Eq.symm ?_))
      exact congrArg (fun t => (pullbackTildeMap (CommRingCat.ofHom (A.map f).unop.hom.toRingHom)
        (z f) (hz f).map_smul).app ⊤ (pullbackSectionHom
          ((A ⋙ algSpec (CommRingCat.of k)).map f).left (tilde (M b)) (U := ⊤) (V := ⊤) le_rfl t))
        h₂

/-- A map over `φ` that is an isomorphism out of the inverse image is a base change. -/
theorem isBaseChangeMap_of_isIso {R S : CommRingCat.{u}} (φ : R ⟶ S) {M : ModuleCat.{u} R}
    {N : ModuleCat.{u} S} (θ : (pullback (Spec.map φ)).obj (tilde M) ⟶ tilde N) [IsIso θ]
    (z : M →+ N) (h : ∀ x, θ.app ⊤ (pullbackTildeUnit φ M x) = (tilde.isoTop N).hom (z x)) :
    φ.hom.IsBaseChangeMap z := by
  let e₁ : Γ((pullback (Spec.map φ)).obj (tilde M), ⊤) ≃+ Γ(tilde N, ⊤) :=
    AddEquiv.ofBijective (θ.app ⊤).hom (ConcreteCategory.bijective_of_isIso (θ.app ⊤))
  let e₂ : Γ(tilde N, ⊤) ≃+ N := (tilde.isoTop N).symm.toLinearEquiv.toAddEquiv
  refine (isBaseChangeMap_pullbackTildeUnit φ M).of_addEquiv (RingEquiv.refl R) (RingEquiv.refl S)
    (fun _ => rfl) (AddEquiv.refl M) (e₁.trans e₂) (fun _ _ => rfl) (fun s y => ?_) fun x => ?_
  · exact (congrArg (tilde.isoTop N).inv.hom
      ((moduleSpecΓFunctor.map θ).hom.map_smul s y)).trans ((tilde.isoTop N).inv.hom.map_smul s _)
  · exact (congr($((tilde.isoTop N).hom_inv_id) (z x))).symm.trans
      (congrArg (tilde.isoTop N).inv.hom (h x).symm)

variable {A M}

/-- The comparison maps of a module on affine points with the values `M y^~` are base changes that
compose. -/
theorem isBaseChange_of_module {z : ∀ {a b : Y}, (a ⟶ b) → (M b →+ M a)}
    (L : StackModule (A ⋙ algSpec (CommRingCat.of k))) (e : ∀ y, tilde (M y) ≅ L.obj y)
    (h : ∀ {a b : Y} (f : a ⟶ b) (x : M b),
      (L.map f).app ⊤ (pullbackSectionHom ((A ⋙ algSpec (CommRingCat.of k)).map f).left (L.obj b)
        (U := ⊤) (V := ⊤) le_rfl ((e b).hom.app ⊤ ((tilde.isoTop (M b)).hom x))) =
      (e a).hom.app ⊤ ((tilde.isoTop (M a)).hom (z f x))) :
    (∀ {a b : Y} (f : a ⟶ b), (A.map f).unop.hom.toRingHom.IsBaseChangeMap (z f)) ∧
      ∀ {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) (x : M c), z (f ≫ g) x = z f (z g x) := by
  refine ⟨fun {a b} f => ?_, fun {a b c} f g x => ?_⟩
  · refine @isBaseChangeMap_of_isIso _ _ (CommRingCat.ofHom (A.map f).unop.hom.toRingHom) _ _ _
      (isIso_comparison L e f) (z f) fun x => ?_
    refine (comparison_section L e f ((tilde.isoTop (M b)).hom x)).trans ?_
    refine (congrArg ((e a).inv.app ⊤) (h f x)).trans ?_
    exact congr(($((e a).hom_inv_id)).app ⊤ ((tilde.isoTop (M a)).hom (z f x)))
  · refine (ConcreteCategory.bijective_of_isIso (tilde.isoTop (M a)).hom).1 (injective_app (e a) ?_)
    refine (h (f ≫ g) x).symm.trans ((map_comp_section L f g _).trans (Eq.trans ?_ (h f (z g x))))
    exact congrArg (fun t => (L.map f).app ⊤ (pullbackSectionHom
      ((A ⋙ algSpec (CommRingCat.of k)).map f).left (L.obj b) (U := ⊤) (V := ⊤) le_rfl t)) (h g x)

/-- A family of maps between modules over the algebras of affine points comes from a module on these
points with the values `M y^~` exactly if they are base changes that compose. -/
theorem exists_iff {z : ∀ {a b : Y}, (a ⟶ b) → (M b →+ M a)} :
    (∃ (L : StackModule (A ⋙ algSpec (CommRingCat.of k))) (e : ∀ y, tilde (M y) ≅ L.obj y),
      ∀ {a b : Y} (f : a ⟶ b) (x : M b),
        (L.map f).app ⊤ (((pullbackPushforwardAdjunction
          ((A ⋙ algSpec (CommRingCat.of k)).map f).left).unit.app (L.obj b)).app ⊤
            ((e b).hom.app ⊤ ((tilde.isoTop (M b)).hom x))) =
          (e a).hom.app ⊤ ((tilde.isoTop (M a)).hom (z f x))) ↔
    (∀ {a b : Y} (f : a ⟶ b), (A.map f).unop.hom.toRingHom.IsBaseChangeMap (z f)) ∧
      ∀ {a b c : Y} (f : a ⟶ b) (g : b ⟶ c) (x : M c), z (f ≫ g) x = z f (z g x) :=
  ⟨fun ⟨L, e, h⟩ => isBaseChange_of_module L e fun f x =>
    (congrArg ((L.map f).app ⊤) (pullbackSectionHom_top _ _ _)).trans (h f x),
    fun ⟨hz, hc⟩ => ⟨ofBaseChange A M z hz hc, fun _ => Iso.refl _, fun f x =>
      pullbackTildeMap_unit _ _ (hz f).map_smul x⟩⟩

end Affine

section Differentials

open Polynomial KaehlerDifferential

variable (k : Type u) [Field k]

/-- The differentials of the algebras over a field are not the values of a module on affine
points. -/
theorem not_exists_differentials : ¬ ∃ L : StackModule (algSpec (CommRingCat.of k)),
    ∀ A : (CommAlgCat (CommRingCat.of k))ᵒᵖ,
      Nonempty (tilde (ModuleCat.of (CommRingCat.of A.unop) (Ω[A.unop⁄k])) ≅ L.obj A) := by
  rintro ⟨L, h⟩
  let e A := (h A).some
  let f : Opposite.op (CommAlgCat.of (CommRingCat.of k) k) ⟶
      Opposite.op (CommAlgCat.of (CommRingCat.of k) k[X]) :=
    (CommAlgCat.ofHom (aeval (0 : k) : k[X] →ₐ[k] k)).op
  have h1 := eq_zero_of_isIso (CommRingCat.ofHom (aeval (0 : k) : k[X] →ₐ[k] k).toRingHom)
    (M := ModuleCat.of (CommRingCat.of k[X]) (Ω[k[X]⁄k]))
    (N := ModuleCat.of (CommRingCat.of k) (Ω[k⁄k])) _ (isIso_comparison L e f)
    (subsingleton_of_surjective k k Function.surjective_id)
    (P := k) (v := ((aeval (0 : k) : k[X] →ₐ[k] k) : k[X] →+ k).comp
      ((polynomialEquiv k : Ω[k[X]⁄k] →ₗ[k[X]] k[X]) : Ω[k[X]⁄k] →+ k[X]))
    (fun r x => (congrArg (aeval (0 : k)) (map_smul (polynomialEquiv k) (r : k[X]) x)).trans
      (map_mul (aeval (0 : k)) _ _)) (D k k[X] X)
  change aeval (0 : k) (polynomialEquiv k (D k k[X] X)) = 0 at h1
  simp at h1

end Differentials

end FurtherNotions.StackDifferentials
