import Canon.Lemmas.GeometricCanonicalBasis.DerivedPullback
import Canon.Lemmas.GeometricCanonicalBasis.Duality.UnitExtension
import Canon.Lemmas.GeometricCanonicalBasis.Generation.Basis
import Canon.Lemmas.GeometricCanonicalBasis.LocalLift
import Canon.Lemmas.GeometricCanonicalBasis.PullbackMonoidal
import Canon.Lemmas.GeometricCanonicalBasis.Restriction
import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact

/-!
# Extensions of the constant sheaf by itself

An extension of the constant sheaf `ℚ̄_ℓ` by itself splits locally in the pro-étale topology, so its
tensor products with all sheaves are exact. Hence it gives a natural morphism `K ⟶ K⟦1⟧` for every
complex `K`. We show that these morphisms are compatible with direct images.

## Main definitions and results

* `shortExact_whiskerLeft`: the tensor products with the extension are exact.
* `unitExtensionPullback`: the inverse image of an extension of the constant sheaf by itself.
* `map_actionPlus_app_pullback`: compatibility with direct images.
* `actionPlus_pullback_pullback`: inverse images along compositions.
-/

universe u

open CategoryTheory Limits Opposite MonoidalCategory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] AdicSheaf.monoidalCategory AdicSheaf.monoidalPreadditive
  AdicSheaf.pullbackMonoidal

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}}

variable (X) in
/-- A scheme as an object of its pro-étale site. -/
noncomputable abbrev proEtSelf : X.ProEt := .mk (𝟙 X)

set_option backward.isDefEq.respectTransparency false in
/-- A scheme is the terminal object of its pro-étale site. -/
noncomputable def isTerminalProEtSelf : IsTerminal (proEtSelf X) :=
  MorphismProperty.Over.mkIdTerminal _ _

/-- An object of the pro-étale site of `X` is the image of the terminal object of its own pro-étale
site. -/
noncomputable def proEtMapSelfIso (W : X.ProEt) : (proEtMap W.hom).obj (proEtSelf W.left) ≅ W :=
  MorphismProperty.Over.isoMk (Iso.refl _)
    (by exact (Category.id_comp _).trans (Category.id_comp _).symm)

/-- The inverse images along the members of a pro-étale covering detect isomorphisms. -/
theorem jointlyReflectIsomorphisms {R : Sieve (proEtSelf X)} (hR : R ∈ Scheme.ProEt.topology X _) :
    JointlyReflectIsomorphisms fun W : {W : X.ProEt // R (isTerminalProEtSelf.from W)} ↦
      AdicSheaf.pullback ℓ W.1.hom := by
  refine JointlyFaithful.jointlyReflectsIsomorphisms ⟨fun {M N} f g h ↦ ?_⟩
  have h' (W : X.ProEt) (hW : R (isTerminalProEtSelf.from W)) (s : M.val.obj (op W)) :
      f.val.app (op W) s = g.val.app (op W) s := by
    have h₁ : (AdicSheaf.restriction ℓ W.hom).map f = (AdicSheaf.restriction ℓ W.hom).map g := by
      rw [← cancel_mono ((restrictionIsoPullback ℓ W.hom).hom.app N), NatTrans.naturality,
        NatTrans.naturality, h ⟨W, hW⟩]
    let a := proEtMapSelfIso W
    have h₂ (x : M.val.obj (op ((proEtMap W.hom).obj (proEtSelf W.left)))) :
        f.val.app _ x = g.val.app _ x := by
      exact congrArg (fun φ : (AdicSheaf.restriction ℓ W.hom).obj M ⟶
        (AdicSheaf.restriction ℓ W.hom).obj N ↦ φ.val.app (op (proEtSelf W.left)) x) h₁
    have h₃ : Function.Injective (restrictHom N a.hom) := Function.LeftInverse.injective
      (g := restrictHom N a.inv) fun x ↦ by simp
    apply h₃
    exact (app_restrict f a.hom s).symm.trans ((h₂ _).trans (app_restrict g a.hom s))
  ext V s
  refine eq_of_restrictHom_eq N ((Scheme.ProEt.topology X).pullback_stable
    (isTerminalProEtSelf.from V.unop) hR) fun W k hk ↦
      (app_restrict f k s).symm.trans ((h' W ?_ _).trans (app_restrict g k s))
  exact (isTerminalProEtSelf.hom_ext _ (isTerminalProEtSelf.from W)) ▸ hk

/-- A morphism to the constant sheaf splits over an object of the pro-étale site if the section `1`
lifts. -/
theorem exists_section {E : AdicSheaf ℓ X} (b : E ⟶ SheafOfModules.unit _) {W : X.ProEt}
    (t : E.val.obj (op W)) (ht : b.val.app (op W) t = (1 : (coefficientSheaf ℓ X).obj.obj (op W))) :
    ∃ s, s ≫ (AdicSheaf.pullback ℓ W.hom).map b = 𝟙 _ := by
  let r := AdicSheaf.restriction ℓ W.hom
  let e := restrictionIsoPullback ℓ W.hom
  let e' : r.obj (SheafOfModules.unit _) ≅ SheafOfModules.unit _ :=
    e.app _ ≪≫ AdicSheaf.pullbackUnitIso ℓ W.hom
  let A := (proEtMap W.hom).obj (proEtSelf W.left)
  let n : (coefficientSheaf ℓ X).obj.obj (op A) :=
    unitHomEquivTerminal isTerminalProEtSelf (r.obj (SheafOfModules.unit _)) e'.inv
  let t' : E.val.obj (op A) := restrictHom E (proEtMapSelfIso W).hom t
  have ht' : b.val.app (op A) t' = (1 : (coefficientSheaf ℓ X).obj.obj (op A)) := by
    refine (app_restrict b _ t).trans ?_
    rw [ht]
    exact map_one ((coefficientSheaf ℓ X).obj.map (proEtMapSelfIso W).hom.op).hom
  let s := (unitHomEquivTerminal isTerminalProEtSelf (r.obj E)).symm (n • t' : E.val.obj (op A))
  have hs : s ≫ r.map b = e'.inv := by
    apply (unitHomEquivTerminal isTerminalProEtSelf (r.obj (SheafOfModules.unit _))).injective
    refine (congrArg (b.val.app (op A)) ((unitHomEquivTerminal isTerminalProEtSelf
      (r.obj E)).apply_symm_apply (n • t' : E.val.obj (op A)))).trans ?_
    refine ((b.val.app (op A)).hom.map_smul n t').trans ?_
    exact (congrArg (n • ·) ht').trans (mul_one n)
  refine ⟨e.inv.app _ ≫ e'.hom ≫ s ≫ e.hom.app E, ?_⟩
  rw [Category.assoc, Category.assoc, Category.assoc, ← e.hom.naturality, reassoc_of% hs,
    e'.hom_inv_id_assoc]
  exact e.inv_hom_id_app _

open Functor in
/-- The tensor products of an extension of the constant sheaf by itself are exact. -/
theorem shortExact_whiskerLeft {E : AdicSheaf ℓ X} {a : 𝟙_ _ ⟶ E} {b : E ⟶ 𝟙_ _} {w : a ≫ b = 0}
    (h : (ShortComplex.mk a b w).ShortExact) (K : AdicSheaf ℓ X) :
    (ShortComplex.mk (K ◁ a) (K ◁ b) (by rw [← MonoidalCategory.whiskerLeft_comp, w,
      MonoidalPreadditive.whiskerLeft_zero])).ShortExact := by
  have hb : Epi b := h.epi_g
  obtain ⟨R, hR, hR'⟩ := @exists_local_lift _ _ _ _ _ _ E (𝟙_ (AdicSheaf ℓ X)) b hb (proEtSelf X)
    (1 : (coefficientSheaf ℓ X).obj.obj (op (proEtSelf X)))
  refine ((jointlyReflectIsomorphisms hR).shortExact_iff _).2 fun ⟨W, hW⟩ ↦ ?_
  let L := AdicSheaf.pullback ℓ W.hom
  obtain ⟨t, ht⟩ := hR' _ hW
  obtain ⟨s, hs⟩ := exists_section b t (ht.trans
    (map_one ((coefficientSheaf ℓ X).obj.map (isTerminalProEtSelf.from W).op).hom))
  have h' := h.map_of_exact L
  have := h'.mono_f
  let σ := ShortComplex.Splitting.ofExactOfSection _ h'.exact s hs this
  refine ShortComplex.shortExact_of_iso (ShortComplex.isoMk (Monoidal.μIso L K _)
    (Monoidal.μIso L K E) (Monoidal.μIso L K _) ?_ ?_) (σ.map (tensorLeft (L.obj K))).shortExact
  · exact (LaxMonoidal.μ_natural_right L K a).symm
  · exact (LaxMonoidal.μ_natural_right L K b).symm

open Functor

attribute [local instance] HasDerivedCategory.standard

variable (S : UnitExtension (AdicSheaf ℓ X)) {Y Z : Scheme.{u}}

/-- An extension of the constant sheaf by itself is an extension of the unit object. -/
@[simps]
noncomputable def unitExtension {E : AdicSheaf ℓ X} {a : 𝟙_ _ ⟶ E} {b : E ⟶ 𝟙_ _} (w : a ≫ b = 0)
    (h : (ShortComplex.mk a b w).ShortExact) : UnitExtension (AdicSheaf ℓ X) where
  obj := E
  i := a
  p := b
  comp_eq_zero := w
  shortExact := shortExact_whiskerLeft h

/-- The inverse image of an extension of the constant sheaf by itself. -/
@[simps!]
noncomputable def unitExtensionPullback (f : Y ⟶ X) : UnitExtension (AdicSheaf ℓ Y) :=
  let L := AdicSheaf.pullback ℓ f
  unitExtension (a := LaxMonoidal.ε L ≫ L.map S.i) (b := L.map S.p ≫ OplaxMonoidal.η L) (by
    rw [Category.assoc, ← Functor.map_comp_assoc, S.comp_eq_zero, Functor.map_zero, zero_comp,
      comp_zero])
    (ShortComplex.shortExact_of_iso (ShortComplex.isoMk
      (S₁ := (ShortComplex.mk S.i S.p S.comp_eq_zero).map L) (Monoidal.εIso L).symm (Iso.refl _)
      (Monoidal.εIso L).symm ((Monoidal.η_ε_assoc _ _).trans (Category.comp_id _).symm)
        (Category.id_comp _)) (S.shortExact_self.map_of_exact L))

/-- The derived direct image is compatible with the actions of an extension of the constant sheaf by
itself and of its inverse image. -/
theorem map_actionPlus_app_pullback (f : Y ⟶ X) (K : AdicComplex ℓ Y) :
    ShiftedHom.map ((unitExtensionPullback S f).selfExtension.actionPlus.app K :
      ShiftedHom K K (1 : ℤ)) (AdicComplex.pushforward ℓ f) =
        S.selfExtension.actionPlus.app ((AdicComplex.pushforward ℓ f).obj K) :=
  UnitExtension.map_actionPlus_app (S' := unitExtensionPullback S f)
    (AdicSheaf.pullbackPushforwardAdjunction ℓ f) (𝟙 _)
    (congrArg (_ ≫ ·) (Category.comp_id _)) (Category.id_comp _) K

section

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D'] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory D'] {L : C ⥤ D} {L' : D ⥤ D'} {L'' : C ⥤ D'} [L.Monoidal]
  [L'.Monoidal] [L''.Monoidal] (e : L ⋙ L' ⟶ L'') {A : C}

/-- A monoidal functor that is isomorphic to a composition takes a morphism from the unit object to
the same one as the composition, up to an automorphism of the unit object. -/
theorem ε_comp_map_comp_app (i : 𝟙_ C ⟶ A) :
    (LaxMonoidal.ε L' ≫ L'.map (LaxMonoidal.ε L ≫ L.map i)) ≫ e.app A =
      (LaxMonoidal.ε L' ≫ L'.map (LaxMonoidal.ε L) ≫ e.app (𝟙_ C) ≫ OplaxMonoidal.η L'') ≫
        LaxMonoidal.ε L'' ≫ L''.map i := by
  have h := e.naturality i
  rw [Functor.comp_map] at h
  simp only [Functor.map_comp, Category.assoc, Monoidal.η_ε_assoc, h]

/-- A monoidal functor that is isomorphic to a composition takes a morphism to the unit object to
the same one as the composition, up to an automorphism of the unit object. -/
theorem app_comp_map_comp_η (p : A ⟶ 𝟙_ C) :
    e.app A ≫ L''.map p ≫ OplaxMonoidal.η L'' =
      (L'.map (L.map p ≫ OplaxMonoidal.η L) ≫ OplaxMonoidal.η L') ≫
        LaxMonoidal.ε L' ≫ L'.map (LaxMonoidal.ε L) ≫ e.app (𝟙_ C) ≫ OplaxMonoidal.η L'' := by
  have h := e.naturality p
  have h' : L'.map (OplaxMonoidal.η L) ≫ L'.map (LaxMonoidal.ε L) = 𝟙 _ := by
    rw [← L'.map_comp, Monoidal.η_ε, L'.map_id]
  rw [Functor.comp_map] at h
  simp only [Functor.map_comp, Category.assoc, Monoidal.η_ε_assoc, reassoc_of% h', ← reassoc_of% h]

end

/-- The inverse image along a composition has the same action as the iterated inverse image. -/
theorem actionPlus_pullback_pullback (g : Z ⟶ Y) (f : Y ⟶ X) {h : Z ⟶ X} (w : g ≫ f = h) :
    (unitExtensionPullback (unitExtensionPullback S f) g).selfExtension.actionPlus =
      (unitExtensionPullback S h).selfExtension.actionPlus := by
  subst w
  let e := AdicSheaf.pullbackComp ℓ g f
  exact UnitExtension.actionPlus_congr (LaxMonoidal.ε (AdicSheaf.pullback ℓ g) ≫
    (AdicSheaf.pullback ℓ g).map (LaxMonoidal.ε (AdicSheaf.pullback ℓ f)) ≫
      e.hom.app (𝟙_ _) ≫ OplaxMonoidal.η (AdicSheaf.pullback ℓ (g ≫ f))) (e.hom.app S.obj)
    (ε_comp_map_comp_app e.hom S.i) (app_comp_map_comp_η e.hom S.p)

end ComparisonTheorems.GeometricCanonicalBasis
