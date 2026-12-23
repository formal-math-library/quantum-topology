import Canon.Lemmas.Algebra.Homology.ExtEquivalence
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Qcqs
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartCover
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.Homeomorph
import Canon.Lemmas.LanglandsStatement.Semipurity.OperatorTransport

/-!
# Moving a chart by an automorphism

Let `e : X ≅ Y` be an isomorphism of schemes over `k`, for example the translation by a point of a
group acting on `X`. Pushing D-modules forward along `e` carries extensions by `O` with supports
in `Z` to those with supports in `e Z`, keeps quasi-coherence and carries chart modules on a chart
to chart modules on its image, and coordinates go along.

## Main results

* `Semipurity.transportLocalExtEquiv`: the extensions with supports are the same.
* `Semipurity.isQuasicoherentDModule_transportModules`, `Semipurity.isChartModule_transportModules`.
* `Semipurity.transportCoordinates`: coordinates on the image of a chart.
-/

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

open CategoryTheory Opposite

variable {X Y : Scheme.{u}} {M : X.Modules}

/-- A direct image localizes on an open if the module localizes on its preimage. -/
theorem IsLocalizingOn.pushforward (f : X ⟶ Y) {U : Y.Opens} (h : M.IsLocalizingOn (f ⁻¹ᵁ U)) :
    ((Scheme.Modules.pushforward f).obj M).IsLocalizingOn U := by
  have hlift (g : Γ(Y, U)) (s : Γ(M, f ⁻¹ᵁ Y.basicOpen g)) :
      ∃ (n : ℕ) (t : Γ(M, f ⁻¹ᵁ U)), M.res (f.preimage_mono (Y.basicOpen_le g)) t =
        f.app (Y.basicOpen g) (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op g ^ n) • s := by
    have hle := (Scheme.preimage_basicOpen f g).le
    have hge := (Scheme.preimage_basicOpen f g).ge
    obtain ⟨n, t, ht⟩ := h.exists_lift (f.app U g) (M.res hge s)
    refine ⟨n, t, res_injective_of_le (M := M) hge hle ?_⟩
    rw [res_res, res_smul, map_pow, map_pow, ht]
    refine congrArg (fun r : Γ(X, X.basicOpen (f.app U g)) => r ^ n • M.res hge s) ?_
    have e := ConcreteCategory.congr_hom (f.naturality (homOfLE (Y.basicOpen_le g)).op) g
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
    rw [e, ← X.presheaf.map_comp_apply]
    rfl
  have htors (g : Γ(Y, U)) (t : Γ(M, f ⁻¹ᵁ U))
      (ht : M.res (f.preimage_mono (Y.basicOpen_le g)) t = 0) :
      ∃ n : ℕ, f.app U (g ^ n) • t = 0 := by
    have hle := (Scheme.preimage_basicOpen f g).le
    have hge := (Scheme.preimage_basicOpen f g).ge
    obtain ⟨n, hn⟩ := h.exists_torsion (f.app U g) t <| by
      refine res_injective_of_le (M := M) hle hge ?_
      rw [res_res, ht]
      exact (map_zero (M.presheaf.map (homOfLE hle).op).hom).symm
    exact ⟨n, by rw [map_pow]; exact hn⟩
  exact ⟨fun g s => hlift g s, fun g t ht => htors g t ht⟩

/-- Localizing on an open passes along isomorphisms. -/
theorem IsLocalizingOn.of_iso {N : X.Modules} (i : M ≅ N) {U : X.Opens} (h : M.IsLocalizingOn U) :
    N.IsLocalizingOn U := by
  have hi (V : X.Opens) (x : Γ(N, V)) : i.hom.app V (i.inv.app V x) = x :=
    congrArg (fun φ : N ⟶ N => φ.app V x) i.inv_hom_id
  have hr {M N : X.Modules} (φ : M ⟶ N) {V : X.Opens} (hV : V ≤ U) (x : Γ(M, U)) :
      N.res hV (φ.app U x) = φ.app V (M.res hV x) :=
    congr($(φ.mapPresheaf.naturality (homOfLE hV).op) x).symm
  refine ⟨fun f s => ?_, fun f t ht => ?_⟩
  · obtain ⟨n, t, ht⟩ := h.exists_lift f (i.inv.app _ s)
    exact ⟨n, i.hom.app U t, by rw [hr, ht, Hom.app_smul, hi]⟩
  · obtain ⟨n, hn⟩ := h.exists_torsion f (i.inv.app U t) (by rw [hr, ht, map_zero])
    exact ⟨n, by rw [← hi _ t, ← Hom.app_smul, hn, map_zero]⟩

end AlgebraicGeometry.Scheme.Modules

namespace CategoryTheory.Functor

open Limits Abelian

variable {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.IsEquivalence]
  [HasExt.{u} C] [HasExt.{u} D] (R : Type*) [CommRing R] [CategoryTheory.Linear R C]
  [CategoryTheory.Linear R D] [F.Linear R]

/-- The `Ext` groups of objects isomorphic to the images under a linear equivalence. -/
def mapExtLinearEquivOfIso {A B : C} {A' B' : D} (i : F.obj A ≅ A') (o : F.obj B ≅ B') (q : ℕ) :
    Ext.{u} A' B' q ≃ₗ[R] Ext.{u} A B q :=
  LinearEquiv.ofLinearMap
    ((Ext.postcompOfLinear (Ext.mk₀ o.inv) R _ (add_zero q)).comp
      (Ext.precompOfLinear (Ext.mk₀ i.hom) R _ (zero_add q)))
    ((Ext.precompOfLinear (Ext.mk₀ i.inv) R _ (zero_add q)).comp
      (Ext.postcompOfLinear (Ext.mk₀ o.hom) R _ (add_zero q)))
    (LinearMap.ext fun x => by simp [Ext.mk₀_comp_mk₀_assoc])
    (LinearMap.ext fun x => by simp [Ext.mk₀_comp_mk₀_assoc]) ≪≫ₗ
  (F.mapExtLinearEquiv _ _ q R).symm

end CategoryTheory.Functor

open AlgebraicGeometry CategoryTheory Limits Abelian Opposite TopologicalSpace DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace Semipurity

attribute [local instance] sectionsAlgebra

section Modules

variable {k : Type u} [CommRing k] {X Y : Over (Spec (CommRingCat.of k))} (e : X ≅ Y)
  (M : SheafOfModules.{u} (differentialOperatorSheaf X))

/-- The extension by zero commutes with pushing forward along an isomorphism. -/
def transportExtendByZeroIso {Z' : Set X.left} {Z : Set Y.left} (hZ' : IsLocallyClosed Z')
    (hZ : IsLocallyClosed Z) (h : Z' = e.hom.left ⁻¹' Z) :
    (transportModules e).obj ((extendByZero hZ').obj M) ≅
      (extendByZero hZ).obj ((transportModules e).obj M) :=
  haveI : (SheafOfModules.pushforward.{u} (F := Opens.map e.hom.left.base)
      (transportOperatorsMap e)).PreservesZeroMorphisms :=
    inferInstanceAs (transportModules e).PreservesZeroMorphisms
  haveI : PreservesColimitsOfShape WalkingParallelPair
      (SheafOfModules.pushforward.{u} (F := Opens.map e.hom.left.base) (transportOperatorsMap e)) :=
    inferInstanceAs (PreservesColimitsOfShape WalkingParallelPair (transportModules e))
  pushforwardExtendByZeroIso (g := e.hom.left.base) e.hom.left.homeomorph.isHomeomorph
    (transportOperatorsMap e) M hZ' hZ h

/-- A multiplication operator is carried to the multiplication by the pulled back function. -/
theorem transportOperators_mulOn (U : Y.left.Opens) (a : Γ(Y.left, U)) :
    transportOperators e.inv (inv_preimage_hom_preimage e U).le (mulOn Y U a) =
      mulOn X (e.hom.left ⁻¹ᵁ U) (sectionsPullback e.hom U a) := by
  refine Subtype.ext (funext fun V => LinearMap.ext fun s => ?_)
  refine (sectionsPullback e.inv V.1).injective ?_
  rw [transportOperators_apply]
  change restrictSections Y _ a * sectionsPullback e.inv V.1 s =
    sectionsPullback e.inv V.1 (restrictSections X V.2 (sectionsPullback e.hom U a) * s)
  rw [map_mul, sectionsPullback_restrictSections, sectionsPullback_sectionsPullback e.inv_hom_id,
    restrictSections_restrictSections]

/-- Forgetting the operators commutes with pushing forward. -/
def transportForgetActionIso : (forgetAction Y).obj ((transportModules e).obj M) ≅
    (Scheme.Modules.pushforward e.hom.left).obj ((forgetAction X).obj M) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    { hom := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom
            (AddMonoidHom.id (M.val.obj (op (e.hom.left ⁻¹ᵁ U.unop)))) }
        fun U a (s : M.val.obj (op (e.hom.left ⁻¹ᵁ U.unop))) =>
          congrArg (fun Q : differentialOperatorsOn X (e.hom.left ⁻¹ᵁ U.unop) =>
            HSMul.hSMul (α := (differentialOperatorSheaf X).obj.obj
              (op (e.hom.left ⁻¹ᵁ U.unop))) Q s) (transportOperators_mulOn e U.unop a)
      inv := PresheafOfModules.homMk
        { app := fun U => AddCommGrpCat.ofHom
            (AddMonoidHom.id (M.val.obj (op (e.hom.left ⁻¹ᵁ U.unop)))) }
        fun U a (s : M.val.obj (op (e.hom.left ⁻¹ᵁ U.unop))) =>
          congrArg (fun Q : differentialOperatorsOn X (e.hom.left ⁻¹ᵁ U.unop) =>
            HSMul.hSMul (α := (differentialOperatorSheaf X).obj.obj
              (op (e.hom.left ⁻¹ᵁ U.unop))) Q s) (transportOperators_mulOn e U.unop a).symm }

/-- Functions act on both as the pulled back functions do. -/
theorem transportForgetActionIso_smul (U : Y.left.Opens) (a : Γ(Y.left, U))
    (s : Γ((forgetAction Y).obj ((transportModules e).obj M), U)) :
    (a • s : Γ((forgetAction Y).obj ((transportModules e).obj M), U)) =
      (a • (show Γ((Scheme.Modules.pushforward e.hom.left).obj
          ((forgetAction X).obj M), U) from s) :
        Γ((Scheme.Modules.pushforward e.hom.left).obj ((forgetAction X).obj M), U)) :=
  congrArg (fun Q : differentialOperatorsOn X (e.hom.left ⁻¹ᵁ U) =>
    HSMul.hSMul (α := (differentialOperatorSheaf X).obj.obj (op (e.hom.left ⁻¹ᵁ U))) Q
      (show M.val.obj (op (e.hom.left ⁻¹ᵁ U)) from s)) (transportOperators_mulOn e U a)

/-- Pushing forward along an isomorphism keeps quasi-coherence. -/
theorem isQuasicoherentDModule_transportModules (hM : isQuasicoherentDModule X M) :
    isQuasicoherentDModule Y ((transportModules e).obj M) :=
  haveI : ((forgetAction X).obj M).IsQuasicoherent := hM
  (SheafOfModules.isQuasicoherent Y.left.ringCatSheaf).prop_of_iso
    (transportForgetActionIso e M).symm
    (Scheme.Modules.isQuasicoherent_pushforward_obj e.hom.left)

end Modules

section Charts

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (e : X ≅ Y)
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

variable [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{u} (SheafOfModules.{u} (differentialOperatorSheaf Y))]

/-- Extensions by `O` with supports are carried along by an isomorphism. -/
def transportLocalExtEquiv (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    {Z' : Set X.left} {Z : Set Y.left} (hZ' : IsLocallyClosed Z') (hZ : IsLocallyClosed Z)
    (h : Z' = e.hom.left ⁻¹' Z) (q : ℕ) :
    Ext.{u} ((extendByZero hZ).obj ((transportModules e).obj M)) (structureModule Y) q ≃ₗ[k]
      Ext.{u} ((extendByZero hZ').obj M) (structureModule X) q :=
  (transportModules e).mapExtLinearEquivOfIso k (transportExtendByZeroIso e M hZ' hZ h)
    (transportStructureModuleIso e) q

end Charts

section Chart

variable {k : Type u} [Field k] {X Y : Over (Spec (CommRingCat.of k))} (e : X ≅ Y)
  (U : Y.left.Opens) {M : SheafOfModules.{u} (differentialOperatorSheaf X)}

/-- Pushing forward carries chart modules on the preimage of a chart to chart modules on it. -/
theorem isChartModule_transportModules (hM : IsChartModule (e.hom.left ⁻¹ᵁ U) M) :
    IsChartModule U ((transportModules e).obj M) := by
  refine ⟨(Scheme.Modules.IsLocalizingOn.pushforward e.hom.left hM.1).of_iso
    (transportForgetActionIso e M).symm, ?_⟩
  · have := hM.2
    let T := transportOperators e.hom (T := e.hom.left ⁻¹ᵁ U) le_rfl
    exact Module.Finite.of_surjective (σ := T.toRingHom)
      (R := differentialOperatorsOn X (e.hom.left ⁻¹ᵁ U))
      (M := sectionsModule X M (e.hom.left ⁻¹ᵁ U))
      (P := sectionsModule Y ((transportModules e).obj M) U)
      { toFun := fun s => s
        map_add' := fun _ _ => rfl
        map_smul' := fun P s => by
          refine congrArg (fun Q : differentialOperatorsOn X (e.hom.left ⁻¹ᵁ U) => Q • s) ?_
          exact (transportOperators_transportOperators e.hom_inv_id _
            (inv_preimage_hom_preimage e U).le le_rfl P).trans (Subtype.ext rfl) |>.symm }
      fun s => ⟨s, rfl⟩

end Chart

section Coordinates

variable {k A B ι : Type*} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]

/-- Coordinates of an algebra give coordinates of an isomorphic one. -/
def transportCoordinates (c : CoordinateSystem k A ι) (σ : A ≃ₐ[k] B) : CoordinateSystem k B ι :=
  letI : Algebra A B := σ.toAlgHom.toRingHom.toAlgebra
  haveI : IsScalarTower k A B := IsScalarTower.of_algebraMap_eq fun r => (σ.commutes r).symm
  haveI : IsLocalization (⊥ : Submonoid A) B :=
    haveI : IsLocalization (⊥ : Submonoid A) A := IsLocalization.self bot_le
    IsLocalization.isLocalization_of_algEquiv _
      (AlgEquiv.ofBijective (Algebra.ofId A B) σ.bijective)
  c.localization ⊥ B

/-- The transported coordinates are the images of the coordinates. -/
theorem transportCoordinates_coord (c : CoordinateSystem k A ι) (σ : A ≃ₐ[k] B) (i : ι) :
    (transportCoordinates c σ).coord i = σ (c.coord i) :=
  rfl

end Coordinates

end Semipurity
