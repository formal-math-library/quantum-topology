/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.ExternalProduct.ClosedPushNatural
import Canon.Lemmas.LanglandsSatake.Fibre.ChernCentral
import Canon.Lemmas.LanglandsSatake.Fibre.ExternalProjection
import Canon.Lemmas.LanglandsSatake.Fibre.GenericGysin
import Canon.Lemmas.LanglandsSatake.Fibre.GysinExternalDegrees
import Canon.Lemmas.LanglandsSatake.Fibre.GysinProducts
import Canon.Lemmas.LanglandsSatake.Fibre.PairClassesKunneth

/-!
# Moved classes at a generic fibre are products

Let `s : E ⟶ T₁` and `ι : T₀ ⟶ T` be closed immersions and `h : E × Y ⟶ T₀` lie over
`π : T₁ × Y ⟶ T`, a projection from the product with an affine variety.  If inverse images along
`h` of the classes `K (x ⊗ y)` are products of `f x` and `g y`, then a Gysin class of `ι` moved by
a family by codimension is the product of the Gysin classes of `f` along `s` and of `g`, read from
`K⁻¹` of the class followed by one endomorphism for each parity of the degree.

## Main results

* `LanglandsSatake.exists_gradedMap_gysin_comp_eq_lift_productClasses`
-/

noncomputable section

universe u v v'

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace ClassicalLanglands DerivedGeometry
  ClassicalLanglands.ProperComparison CategoryTheory.Abelian
open scoped TensorProduct

namespace LanglandsSatake

attribute [local instance] SheafOfModules.hasExt smooth_prodVariety quasiCompact_prodVariety

section Abstract

universe t w v₁ v₁' v₂ v₀ v₃ v₄ u₁ u₁' u₂ u₀ u₃ u₄

variable {k : Type t} [Field k] {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D]
  [HasExt.{w} D] {D₀ : Type u₄} [Category.{v₄} D₀] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀]
  (j' : D₀ ⥤ D) [j'.Additive] [PreservesFiniteLimits j'] [PreservesFiniteColimits j']
  {A : D} {P Q : D₀} {Γ : ∀ c, Ext.{w} A (j'.obj P) c} (u₀ : P ⟶ Q)

omit [Linear k D] [Abelian D₀] [Linear k D₀] [HasExt.{w} D₀] [j'.Additive]
  [PreservesFiniteLimits j'] [PreservesFiniteColimits j'] in
/-- A natural endomorphism passes a map after a family. -/
theorem gradedPost_gradedPost_map_eq {p : P ⟶ P} {p' : Q ⟶ Q} (h : u₀ ≫ p' = p ≫ u₀) :
    gradedPost (gradedPost Γ (j'.map u₀)) (j'.map p') =
      gradedPost (gradedPost Γ (j'.map p)) (j'.map u₀) := by
  rw [gradedPost_gradedPost, gradedPost_gradedPost, ← j'.map_comp, ← j'.map_comp, h]

omit [Linear k D] [Linear k D₀] in
/-- A family stays onto after an isomorphism. -/
theorem exists_gradedComp_gradedPost_map_eq [IsIso u₀]
    (hΓ : ∀ x : ∀ n, Ext.{w} A (j'.obj P) n, ∃ w, gradedComp Γ (gradedMap j' w) = x)
    (x : ∀ n, Ext.{w} A (j'.obj Q) n) :
    ∃ w, gradedComp (gradedPost Γ (j'.map u₀)) (gradedMap j' w) = x := by
  obtain ⟨w, hw⟩ := hΓ (gradedPost x (inv (j'.map u₀)))
  refine ⟨gradedPre (inv u₀) (gradedPost w u₀), ?_⟩
  rw [gradedPost_gradedComp, ← gradedMap_gradedPre, gradedPre_gradedPre, IsIso.hom_inv_id,
    gradedPre_id, gradedMap_gradedPost, gradedComp_gradedPost, hw, gradedPost_gradedPost,
    IsIso.inv_hom_id, gradedPost_id]

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁] [HasExt.{w} C₁]
  {C₁₀ : Type u₁'} [Category.{v₁'} C₁₀] [Abelian C₁₀] [Linear k C₁₀] [HasExt.{w} C₁₀]
  [EnoughInjectives C₁₀] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂]
  [HasExt.{w} C₂] [EnoughInjectives C₂]
  {C₀ : Type u₀} [Category.{v₀} C₀] [Abelian C₀] [Linear k C₀] [HasExt.{w} C₀]
  (j : C₁₀ ⥤ C₁) [j.Additive] [PreservesFiniteLimits j] [PreservesFiniteColimits j]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]
  (B₀ : C₁₀ ⥤ C₂ ⥤ D₀) [∀ X, (B₀.obj X).Additive] [∀ X, (B₀.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B₀.obj X)] [∀ X, PreservesFiniteColimits (B₀.obj X)]
  [∀ Y, (B₀.flip.obj Y).Additive] [∀ Y, (B₀.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B₀.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B₀.flip.obj Y)]
  (H : C₀ ⥤ D₀) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  {X : C₁} {O₀ M : C₁₀} {Y Y' : C₂} {O N : C₀} (γ : ∀ c, Ext.{w} X (j.obj O₀) c)
  (ν : B₀.flip.obj Y ⋙ j' ⟶ j ⋙ B.flip.obj Y) [IsIso (ν.app O₀)]
  (μ : B₀.obj M ⋙ j' ⟶ B.obj (j.obj M)) (hμ : μ.app Y = ν.app M) [IsIso (μ.app Y')]
  {X' : C₁} (eX : X' ⟶ j.obj M) [IsIso eX]
  {HA HB : Type*} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (f : HA →ₗ[k] ∀ n, Ext.{w} O₀ M n) (g : HB →ₗ[k] ∀ n, Ext.{w} Y Y' n)
  (source : HA →ₗ[k] ∀ n, Ext.{w} X X' n)
  (hsource : ∀ a, source a = gradedPost (gradedComp γ (gradedMap j (f a))) (inv eX))
  (Kmap : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{w} O N n) (v₀ : (B₀.obj O₀).obj Y ⟶ H.obj O)
  (e : H.obj N ⟶ (B₀.obj M).obj Y') [IsIso e]
  (hKmap : ∀ x y, gradedPre v₀ (gradedPost (gradedMap H (Kmap (x ⊗ₜ y))) e) =
    productClasses k B₀ O₀ M Y Y' (f x) (g y))

include hμ hsource hKmap in
/-- A family that becomes, in the direct image, the Gysin class of the inverse image of `z` is the
product read from `Kmap⁻¹ z`. -/
theorem eq_lift_productClasses_of_gradedPost_eq {W : D}
    {L : ∀ i, Ext.{w} ((B.obj X).obj Y) W i} (a : W ⟶ (B.obj X').obj Y') (z : ∀ n, Ext.{w} O N n)
    (h : gradedPost (gradedPost L a) (inv (j'.map e ≫ μ.app Y' ≫ (B.map (inv eX)).app Y')) =
      gradedComp (gradedPost (gradedPost (gradedMap (B.flip.obj Y) γ) (inv (ν.app O₀)))
        (j'.map v₀)) (gradedMap j' (gradedMap H z))) :
    gradedPost L a = TensorProduct.lift ((productClasses k B X X' Y Y').compl₂ g)
      (source.rTensor HB (Kmap.symm z)) := by
  have hK : ∀ τ, gradedPre v₀ (gradedPost (gradedMap H (Kmap τ)) e) =
      TensorProduct.lift ((productClasses k B₀ O₀ M Y Y').compl₂ g) (f.rTensor HB τ) := fun τ => by
    induction τ using TensorProduct.induction_on with
    | zero =>
      simp only [map_zero]
      exact funext fun n => by simp [gradedPre, gradedPost, gradedMap]
    | tmul x y => simpa using hKmap x y
    | add a b ha hb =>
      simp only [map_add, gradedMap_add, ← ha, ← hb]
      exact funext fun n => by simp [gradedPre, gradedPost]
  rw [← gradedPost_gysin_lift_productClasses j j' B B₀ γ ν μ hμ eX f g source hsource, ← hK,
    LinearEquiv.apply_symm_apply]
  have hz := congrArg (gradedPost · (j'.map e ≫ μ.app Y' ≫ (B.map (inv eX)).app Y')) h
  rw [gradedPost_gradedPost (gradedPost L a), IsIso.inv_hom_id, gradedPost_id,
    gradedPost_gradedComp, ← gradedMap_gradedPre] at hz
  rw [hz, ← gradedPre_gradedPost, gradedMap_gradedPost]
  simp only [gradedComp_gradedPost, gradedPost_gradedPost]

variable (p : ObjectProperty C₁₀) (q : ObjectProperty C₂)
  (hexists : ∃ ν : B₀.flip.obj Y ⋙ j' ⟶ j ⋙ B.flip.obj Y, ∀ L, p L → IsIso (ν.app L) ∧
    ∃ μ : B₀.obj L ⋙ j' ⟶ B.obj (j.obj L), μ.app Y = ν.app L ∧ ∀ Z, q Z → IsIso (μ.app Z))
  (hO₀ : p O₀) (hM : p M) (hY' : q Y')
  (hγ : ∀ a : ∀ n, Ext.{w} X (j.obj O₀) n, ∃ x, gradedComp γ (gradedMap j x) = a)
  (hsurj : Function.Surjective (TensorProduct.lift (productClasses k B X (j.obj O₀) Y Y)))

include hexists hO₀ hM hY' hγ hsurj hsource hKmap in
/-- When every family of the product of the kind `Deg` which is onto carries a moved family, after
an isomorphism, to Gysin classes, the moved family consists of products. -/
theorem exists_eq_lift_productClasses [IsIso v₀]
    (Deg : (∀ n, Ext.{w} ((B.obj X).obj Y) (j'.obj (H.obj O)) n) → Prop)
    (hDeg : ∀ ε : (B.obj (j.obj O₀)).obj Y ⟶ j'.obj ((B₀.obj O₀).obj Y),
      (∀ g : O₀ ⟶ O₀, (B.map (j.map g)).app Y ≫ ε = ε ≫ j'.map ((B₀.map g).app Y)) →
      (∀ g : Y ⟶ Y, (B.obj (j.obj O₀)).map g ≫ ε = ε ≫ j'.map ((B₀.obj O₀).map g)) →
        Deg (gradedPost (gradedPost (gradedMap (B.flip.obj Y) γ) ε) (j'.map v₀)))
    (moved : (∀ n, Ext.{w} O N n) → ∀ n, Ext.{w} ((B.obj X).obj Y) ((B.obj X').obj Y') n)
    (hmoved : ∀ Γ, Deg Γ → (∀ x, ∃ y : ∀ n, Ext.{w} (H.obj O) (H.obj O) n,
        gradedComp Γ (gradedMap j' y) = x) →
      ∀ w : (B.obj X').obj Y' ⟶ j'.obj (H.obj N),
        ∃ u : ℕ → (N ⟶ N), (∀ l, u (l + 2) = u l) ∧ ∀ z, gradedPost (moved z) w =
          gradedComp Γ (gradedMap j' (gradedMap H
            (fun l => (z l).comp (Ext.mk₀ (u l)) (add_zero l))))) :
    ∃ u : ℕ → (N ⟶ N), (∀ l, u (l + 2) = u l) ∧ ∀ z, moved z =
      TensorProduct.lift ((productClasses k B X X' Y Y').compl₂ g)
        (source.rTensor HB (Kmap.symm fun l => (z l).comp (Ext.mk₀ (u l)) (add_zero l))) := by
  obtain ⟨ν, hν⟩ := hexists
  obtain ⟨_, μ₀, hμ₀, -⟩ := hν O₀ hO₀
  obtain ⟨-, μ, hμ, hμY⟩ := hν M hM
  have := hμY Y' hY'
  have hd := hDeg (inv (ν.app O₀))
    (fun g => by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp]
      exact (ν.naturality g).symm)
    (fun g => by
      rw [IsIso.comp_inv_eq, Category.assoc, IsIso.eq_inv_comp, ← hμ₀]
      exact (μ₀.naturality g).symm)
  obtain ⟨u, hu, hw⟩ := hmoved _ hd (exists_gradedComp_gradedPost_map_eq j' v₀
    (exists_gradedComp_external_eq j j' B B₀ γ ν μ₀ hμ₀ hγ hsurj))
    (inv (j'.map e ≫ μ.app Y' ≫ (B.map (inv eX)).app Y'))
  refine ⟨u, hu, fun z => ?_⟩
  rw [← gradedPost_id (moved z)]
  exact eq_lift_productClasses_of_gradedPost_eq j' j B B₀ H γ ν μ hμ eX f g source hsource Kmap v₀ e
    hKmap _ _ (by rw [gradedPost_id]; exact hw z)

end Abstract

variable {k : Type u} [Field k]

/-- A family of degree `e` followed by a map has degree `e`. -/
theorem gradedPost_mem_degreeClasses {X : Over (Spec (CommRingCat.of k))}
    {A L L' : SheafOfModules.{u} (differentialOperatorSheaf X)} [Smooth X.hom] {e : ℤ}
    {x : ∀ n, Ext A L n} (hx : x ∈ degreeClasses e A L) (w : L ⟶ L') :
    gradedPost x w ∈ degreeClasses e A L' := by
  rw [mem_degreeClasses_iff, degreeProjection_gradedPost, mem_degreeClasses_iff.1 hx]

/-- A family whose parts after the projections have the degrees of the dimensions keeps them
after a map. -/
theorem gradedPost_map_dimensionLocus_mem_degreeClasses {X Z : Over (Spec (CommRingCat.of k))}
    [Smooth X.hom] [Smooth Z.hom]
    (F : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
      SheafOfModules.{u} (differentialOperatorSheaf Z))
    {A : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {P Q : SheafOfModules.{u} (differentialOperatorSheaf X)} {Γ : ∀ n, Ext A (F.obj P) n}
    (u₀ : P ⟶ Q) {D : ℕ} {e : ℤ}
    (hΓ : gradedPost Γ (F.map ((clopenProjection (differentialOperatorSheaf X)
      (isClosed_dimensionLocus' X D)).app P)) ∈ degreeClasses e A (F.obj P)) :
    gradedPost (gradedPost Γ (F.map u₀)) (F.map ((clopenProjection (differentialOperatorSheaf X)
      (isClosed_dimensionLocus' X D)).app Q)) ∈ degreeClasses e A (F.obj Q) := by
  rw [gradedPost_gradedPost_map_eq F u₀ ((clopenProjection (differentialOperatorSheaf X)
    (isClosed_dimensionLocus' X D)).naturality u₀)]
  exact gradedPost_mem_degreeClasses hΓ _

section Square

variable [CharZero k] [IsAlgClosed k] {T T₀ : SmoothVariety k}
  {S S₀ : Over (Spec (CommRingCat.of k))} (hS : ∃ V : SmoothVariety k, V.obj = S)
  (hS₀ : ∃ V : SmoothVariety k, V.obj = S₀) (π : S ⟶ T.obj) (γ : S₀ ⟶ S) (ι : T₀ ⟶ T)
  (h : S₀ ⟶ T₀.obj) (hcomm : γ ≫ π = h ≫ ι.hom) [IsClosedImmersion γ.left]
  [IsClosedImmersion (toSchemeHom ι)] [Smooth S.hom] [Smooth T.obj.hom] [Smooth S₀.hom]
  [Smooth T₀.obj.hom] [Smooth π.left] {d : ℕ} [SmoothOfRelativeDimension d h.left]
  [PreservesFiniteLimits (pushforwardDModule γ)] [PreservesFiniteColimits (pushforwardDModule γ)]
  [PreservesFiniteLimits (pushforwardDModule ι.hom)]
  [PreservesFiniteColimits (pushforwardDModule ι.hom)]
  [PreservesFiniteLimits (modulePullback π)] [PreservesFiniteColimits (modulePullback π)]
  [PreservesFiniteLimits (modulePullback h)] [PreservesFiniteColimits (modulePullback h)]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : S₀.left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback h.left q T₀.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)} (hN : IsHolonomicDModule N)
  {Γι : ∀ c, Ext.{u} (structureModule T.obj)
    ((pushforwardDModule ι.hom).obj (structureModule T₀.obj)) c}
  (hι : ∀ m : ℕ, gradedPost Γι ((pushforwardDModule ι.hom).map (dimensionProjection T₀.obj m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule T.obj)
      ((pushforwardDModule ι.hom).obj (structureModule T₀.obj)))
  {O'' W : SheafOfModules.{u} (differentialOperatorSheaf S)}
  (v : O'' ⟶ (modulePullback π).obj (structureModule T.obj))
  {ψ : ∀ i, Ext.{u} ((modulePullback π).obj ((pushforwardDModule ι.hom).obj N)) W i}
  (hψ : ψ ∈ codimensionClasses π d ((pushforwardDModule ι.hom).obj N) W)

set_option maxHeartbeats 800000 in
-- the varieties replace their underlying schemes
include hS hS₀ hcomm ε q hq hN hι hψ in
/-- A moved Gysin class, followed by any map to a direct image of an inverse image, is the Gysin
class of the inverse image along a periodic endomorphism. -/
theorem exists_gradedPost_moved_gysin_eq
    {Γ : ∀ c, Ext O'' ((pushforwardDModule γ).obj
      ((modulePullback h).obj (structureModule T₀.obj))) c}
    (hΓ : ∀ m : ℕ, gradedPost Γ ((pushforwardDModule γ).map ((clopenProjection
      (differentialOperatorSheaf S₀) (isClosed_dimensionLocus' S₀ m)).app
        ((modulePullback h).obj (structureModule T₀.obj)))) ∈ degreeClasses (-(m : ℤ)) O''
          ((pushforwardDModule γ).obj ((modulePullback h).obj (structureModule T₀.obj))))
    (hsurj : ∀ x : ∀ c, Ext O'' ((pushforwardDModule γ).obj
        ((modulePullback h).obj (structureModule T₀.obj))) c,
      ∃ y, gradedComp Γ (gradedMap (pushforwardDModule γ) y) = x)
    (w : W ⟶ (pushforwardDModule γ).obj ((modulePullback h).obj N)) :
    ∃ u : ℕ → (N ⟶ N), (∀ l, u (l + 2) = u l) ∧ ∀ z : ∀ i, Ext.{u} (structureModule T₀.obj) N i,
      gradedPost (gradedPre v (gradedComp (gradedMap (modulePullback π)
          (gradedComp Γι (gradedMap (pushforwardDModule ι.hom) z))) ψ)) w =
        gradedComp Γ (gradedMap (pushforwardDModule γ) (gradedMap (modulePullback h)
          (fun l => (z l).comp (Ext.mk₀ (u l)) (add_zero l)))) := by
  obtain ⟨S, rfl⟩ := hS
  obtain ⟨S₀, rfl⟩ := hS₀
  obtain ⟨π, rfl⟩ : ∃ π' : S ⟶ T, π'.hom = π := ⟨ObjectProperty.homMk π, rfl⟩
  obtain ⟨γ, rfl⟩ : ∃ γ' : S₀ ⟶ S, γ'.hom = γ := ⟨ObjectProperty.homMk γ, rfl⟩
  obtain ⟨h, rfl⟩ : ∃ h' : S₀ ⟶ T₀, h'.hom = h := ⟨ObjectProperty.homMk h, rfl⟩
  have : IsClosedImmersion (toSchemeHom γ) := ‹IsClosedImmersion γ.hom.left›
  have := S.property.2.2
  have := T₀.property.2.2
  have : CompactSpace S.obj.left := compactSpace_of_quasiCompact S.obj
  have : CompactSpace T₀.obj.left := compactSpace_of_quasiCompact T₀.obj
  obtain ⟨b, hb, htr⟩ := exists_codimensionTransfer_eq (d := d) π γ ι h
    (ObjectProperty.hom_ext _ hcomm) ε q hq
    (O := structureModule T₀.obj) (N := N) isHolonomicDModule_structureModule hN
  have hφ := gradedPost_mem_codimensionClasses w hψ
  choose gs hgs using htr _ hφ
  obtain ⟨u, hu, hmoved⟩ := exists_gradedMap_gysin_comp_eq π γ ι h ε q hq
    isHolonomicDModule_structureModule exists_natTrans_app_structureModule
    (fun m => by rw [clopenProjection_app_structureModule]; exact hι m) v hΓ hsurj hb hφ gs hgs
  refine ⟨u, hu, fun z => ?_⟩
  rw [gradedPre_gradedPost, ← gradedComp_gradedPost]
  exact hmoved z

end Square

/-- The product of two smooth varieties underlies a smooth variety. -/
private theorem exists_smoothVariety_obj_eq_prod [CharZero k] [IsAlgClosed k]
    (X Y : SmoothVariety k) : ∃ V : SmoothVariety k, V.obj = (X.obj ⨯ Y.obj) :=
  ⟨prodVariety X Y, rfl⟩

variable [CharZero k] [IsAlgClosed k] {E T₁ Y T₀ T : SmoothVariety k} (s : E ⟶ T₁)
  [IsClosedImmersion (toSchemeHom s)] (ι : T₀ ⟶ T) [IsClosedImmersion (toSchemeHom ι)]
  (π : T₁.obj ⨯ Y.obj ⟶ T.obj) (h : E.obj ⨯ Y.obj ⟶ T₀.obj)
  (hcomm : prod.map s.hom (𝟙 Y.obj) ≫ π = h ≫ ι.hom)
  [Smooth E.obj.hom] [Smooth T₁.obj.hom] [Smooth Y.obj.hom] [Smooth T₀.obj.hom] [Smooth T.obj.hom]
  [Smooth (E.obj ⨯ Y.obj).hom] [Smooth (T₁.obj ⨯ Y.obj).hom]
  [Smooth π.left] {d : ℕ} [SmoothOfRelativeDimension d h.left]
  [PreservesFiniteLimits (pushforwardDModule s.hom)]
  [PreservesFiniteColimits (pushforwardDModule s.hom)]
  [PreservesFiniteLimits (pushforwardDModule ι.hom)]
  [PreservesFiniteColimits (pushforwardDModule ι.hom)]
  [PreservesFiniteLimits (modulePullback π)] [PreservesFiniteColimits (modulePullback π)]
  [PreservesFiniteLimits (modulePullback h)] [PreservesFiniteColimits (modulePullback h)]
  {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K] [IsDomain K] (ε : K →ₐ[k] k)
  (q : (E.obj ⨯ Y.obj).left ⟶ Spec (CommRingCat.of K))
  (hq : IsPullback h.left q T₀.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {M : SheafOfModules.{u} (differentialOperatorSheaf E.obj)}
  {B : SheafOfModules.{u} (differentialOperatorSheaf Y.obj)}
  {N : SheafOfModules.{u} (differentialOperatorSheaf T₀.obj)}
  (hM : IsHolonomicDModule M) (hB : IsHolonomicDModule B) (hN : IsHolonomicDModule N)
  {HA : Type v} {HB : Type v'} [AddCommGroup HA] [Module k HA] [AddCommGroup HB] [Module k HB]
  (f : HA →ₗ[k] ∀ n, Ext.{u} (structureModule E.obj) M n)
  (g : HB →ₗ[k] ∀ n, Ext.{u} (structureModule Y.obj) B n)
  -- the classes of `N` are products on `E × Y`
  (Kmap : HA ⊗[k] HB ≃ₗ[k] ∀ n, Ext.{u} (structureModule T₀.obj) N n)
  (u₀ : ((externalProduct E.obj Y.obj).obj (structureModule E.obj)).obj (structureModule Y.obj) ⟶
    (modulePullback h).obj (structureModule T₀.obj)) [IsIso u₀]
  (e : (modulePullback h).obj N ⟶ ((externalProduct E.obj Y.obj).obj M).obj B) [IsIso e]
  (hKmap : ∀ x y, gradedPre u₀ (gradedPost (gradedMap (modulePullback h) (Kmap (x ⊗ₜ y))) e) =
    productClasses k (externalProduct E.obj Y.obj) (structureModule E.obj) M
      (structureModule Y.obj) B (f x) (g y))
  -- the classes of the first factor at the fibre
  {Γs : ∀ c, Ext.{u} (structureModule T₁.obj)
    ((pushforwardDModule s.hom).obj (structureModule E.obj)) c}
  (hΓs : ∀ a : ∀ c, Ext.{u} (structureModule T₁.obj)
      ((pushforwardDModule s.hom).obj (structureModule E.obj)) c,
    ∃ x, gradedComp Γs (gradedMap (pushforwardDModule s.hom) x) = a)
  (hs : ∀ m : ℕ, gradedPost Γs ((pushforwardDModule s.hom).map (dimensionProjection E.obj m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule T₁.obj)
      ((pushforwardDModule s.hom).obj (structureModule E.obj)))
  {X' : SheafOfModules.{u} (differentialOperatorSheaf T₁.obj)}
  (eX : X' ⟶ (pushforwardDModule s.hom).obj M) [IsIso eX]
  (source : HA →ₗ[k] ∀ n, Ext.{u} (structureModule T₁.obj) X' n)
  (hsource : ∀ a, source a =
    gradedPost (gradedComp Γs (gradedMap (pushforwardDModule s.hom) (f a))) (inv eX))
  -- the Gysin family of the target and the moving family
  {Γι : ∀ c, Ext.{u} (structureModule T.obj)
    ((pushforwardDModule ι.hom).obj (structureModule T₀.obj)) c}
  (hι : ∀ m : ℕ, gradedPost Γι ((pushforwardDModule ι.hom).map (dimensionProjection T₀.obj m)) ∈
    degreeClasses (-(m : ℤ)) (structureModule T.obj)
      ((pushforwardDModule ι.hom).obj (structureModule T₀.obj)))
  (v : ((externalProduct T₁.obj Y.obj).obj (structureModule T₁.obj)).obj (structureModule Y.obj) ⟶
    (modulePullback π).obj (structureModule T.obj))
  {ψ : ∀ i, Ext.{u} ((modulePullback π).obj ((pushforwardDModule ι.hom).obj N))
    (((externalProduct T₁.obj Y.obj).obj X').obj B) i}
  (hψ : ψ ∈ codimensionClasses π d ((pushforwardDModule ι.hom).obj N)
    (((externalProduct T₁.obj Y.obj).obj X').obj B))

set_option maxHeartbeats 1600000 in
-- the instances on the classes of the products are compared by unfolding
include hcomm ε q hq hM hB hN hKmap hΓs hs hsource hι hψ in
/-- **Moved classes at a generic fibre are products**, after one endomorphism for each parity of
the degree. -/
theorem exists_gradedMap_gysin_comp_eq_lift_productClasses :
    ∃ u : ℕ → (N ⟶ N), (∀ l, u (l + 2) = u l) ∧ ∀ z : ∀ i, Ext.{u} (structureModule T₀.obj) N i,
      gradedPre v (gradedComp (gradedMap (modulePullback π)
          (gradedComp Γι (gradedMap (pushforwardDModule ι.hom) z))) ψ) =
        TensorProduct.lift ((productClasses k (externalProduct T₁.obj Y.obj)
          (structureModule T₁.obj) X' (structureModule Y.obj) B).compl₂ g)
            (source.rTensor HB (Kmap.symm fun l => (z l).comp (Ext.mk₀ (u l)) (add_zero l))) := by
  have := E.property.2.2
  have := Y.property.2.2
  have : CompactSpace E.obj.left := compactSpace_of_quasiCompact E.obj
  have : CompactSpace Y.obj.left := compactSpace_of_quasiCompact Y.obj
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf E.obj)
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf Y.obj)
  have : QuasiCompact (E.obj ⨯ Y.obj).hom := quasiCompact_prodVariety E Y
  have : IsClosedImmersion (prod.map s.hom (𝟙 Y.obj)).left := isClosedImmersion_prodVarietyMap s Y
  have := preservesFiniteLimits_pushforwardDModule_of_isClosedImmersion (prod.map s.hom (𝟙 Y.obj))
  have := preservesFiniteColimits_pushforwardDModule_of_isClosedImmersion
    (prod.map s.hom (𝟙 Y.obj))
  have hsO : IsHolonomicDModule ((pushforwardDModule s.hom).obj (structureModule E.obj)) :=
    letI : ∀ X : Over (Spec (CommRingCat.of k)),
        HasDerivedCategory.{u + 1} (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
      fun _ => HasDerivedCategory.standard _
    isHolonomicDModule_pushforward s isHolonomicDModule_structureModule
  exact exists_eq_lift_productClasses (pushforwardDModule (prod.map s.hom (𝟙 Y.obj)))
    (pushforwardDModule s.hom) (externalProduct T₁.obj Y.obj) (externalProduct E.obj Y.obj)
    (modulePullback h) Γs eX f g source hsource Kmap u₀ e hKmap IsHolonomicDModule
    IsHolonomicDModule (exists_externalProduct_pushforward_natTrans (Y := Y) s)
    isHolonomicDModule_structureModule hM hB hΓs
    (bijective_lift_productClasses (X := T₁) (Y := Y)
      (A := (pushforwardDModule s.hom).obj (structureModule E.obj)) (B := structureModule Y.obj)
      hsO.1.1 isHolonomicDModule_structureModule.1.1).2
    (fun Γ => ∀ D : ℕ, gradedPost Γ ((pushforwardDModule (prod.map s.hom (𝟙 Y.obj))).map
      ((clopenProjection (differentialOperatorSheaf (E.obj ⨯ Y.obj))
        (isClosed_dimensionLocus' _ D)).app
        ((modulePullback h).obj (structureModule T₀.obj)))) ∈ degreeClasses (-(D : ℤ)) _ _)
    (fun ε h₁ h₂ D => gradedPost_map_dimensionLocus_mem_degreeClasses
      (pushforwardDModule (prod.map s.hom (𝟙 Y.obj))) u₀
      (gradedPost_external_dimensionLocus_mem_degreeClasses (pushforwardDModule s.hom)
        (pushforwardDModule (prod.map s.hom (𝟙 Y.obj))) (externalProduct T₁.obj Y.obj)
        externalProduct_map_clopenProjection_app externalProduct_obj_map_clopenProjection
        (externalProduct E.obj Y.obj) externalProduct_map_clopenProjection_app
        externalProduct_obj_map_clopenProjection (structureModule Y.obj) ε h₁ h₂
        (γ := Γs) (fun m => by rw [clopenProjection_app_structureModule]; exact hs m) D)) _
    fun Γ hΓ hsurj w => exists_gradedPost_moved_gysin_eq
      (exists_smoothVariety_obj_eq_prod T₁ Y) (exists_smoothVariety_obj_eq_prod E Y) π
      (prod.map s.hom (𝟙 Y.obj)) ι h hcomm ε q hq hN hι v hψ hΓ hsurj w

end LanglandsSatake

end
