/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Approximation.CoherentExtension
import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Pullback
import Canon.Lemmas.ClassicalLanglands.StackLineBundle.DirectImage
import Canon.Lemmas.FurtherProofs.BundleQuotient.AveragingModules
import Canon.Lemmas.FurtherProofs.BundleQuotient.Sections

/-!
# Direct images on the quotient of a stack are coherent

Let a stack be covered by charts modulo a linearly reductive group, and let `Q` be the scheme glued
from the quotients of the charts.  The direct image to `Q` of a module on the stack with finitely
generated sections is coherent.

## Main results

* `AlgebraicGeometry.QuotientCharts.Quotient.coherent_of_isDirectImage`
-/

noncomputable section

universe u v w

open CategoryTheory Limits RightComodule TensorProduct TopologicalSpace

namespace AlgebraicGeometry

/-- The elements of a ring as functions on an open set of a scheme over its spectrum. -/
def Scheme.Hom.coordinates {X : Scheme.{u}} {R : CommRingCat.{u}} (β : X ⟶ Spec R) (V : X.Opens) :
    R ⟶ Γ(X, V) :=
  (Scheme.ΓSpecIso R).inv ≫ β.appLE ⊤ V (by simp)

/-- The functions on the spectrum. -/
theorem Scheme.Hom.bijective_coordinates {X : Scheme.{u}} {R : CommRingCat.{u}} (β : X ⟶ Spec R)
    [IsIso β] {V : X.Opens} (hV : V = ⊤) : Function.Bijective (β.coordinates V) := by
  subst hV
  have h : β.coordinates ⊤ = (Scheme.ΓSpecIso R).inv ≫ β.appTop := by
    rw [coordinates, Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
    rfl
  have : IsIso β.appTop := inferInstanceAs (IsIso (Scheme.Γ.map β.op))
  rw [h]
  exact ConcreteCategory.bijective_of_isIso _

/-- The inverse images of the elements of a ring. -/
theorem Scheme.Hom.coordinates_comp_appLE {X X' : Scheme.{u}} {R : CommRingCat.{u}} {β : X ⟶ Spec R}
    {β' : X' ⟶ Spec R} {g : X' ⟶ X} (h : g ≫ β = β') {V : X.Opens} {W : X'.Opens}
    (hW : W ≤ g ⁻¹ᵁ V) : β.coordinates V ≫ g.appLE V W hW = β'.coordinates W := by
  subst h
  exact (Category.assoc _ _ _).trans
    (congrArg ((Scheme.ΓSpecIso R).inv ≫ ·) (Scheme.Hom.appLE_comp_appLE ..))

/-- The elements of a ring on a scheme over the spectrum of another ring. -/
theorem Scheme.Hom.coordinates_comp_map {X : Scheme.{u}} {R R' : CommRingCat.{u}} (β : X ⟶ Spec R')
    (ψ : R ⟶ R') (V : X.Opens) : (β ≫ Spec.map ψ).coordinates V = ψ ≫ β.coordinates V := by
  have h : (β ≫ Spec.map ψ).appLE ⊤ V (by simp) =
    (Spec.map ψ).appTop ≫ β.appLE ⊤ V (by simp) := Scheme.Hom.comp_appLE ..
  rw [coordinates, coordinates, Scheme.ΓSpecIso_inv_naturality_assoc, h]

/-- The elements of a ring on a scheme over an open part of its spectrum. -/
theorem Scheme.Hom.appIso_inv_comp_appLE {X S Z : Scheme.{u}} {g : X ⟶ S} {χ : S ⟶ Z}
    [IsOpenImmersion χ] {p : X ⟶ Z} (h : p = g ≫ χ) {V : X.Opens} (hV : V ≤ p ⁻¹ᵁ χ ''ᵁ ⊤)
    (hV' : V ≤ g ⁻¹ᵁ ⊤) : (χ.appIso ⊤).inv ≫ p.appLE (χ ''ᵁ ⊤) V hV = g.appLE ⊤ V hV' := by
  subst h
  rw [← Scheme.Hom.appLE_comp_appLE g χ _ ⊤ V (χ.preimage_image_eq ⊤).ge hV',
    Scheme.Hom.appIso_inv_appLE_assoc]
  simp

namespace QuotientCharts.Quotient

open Scheme.Modules hiding pullback
open BundleQuotient StackModule

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {Y : Type w}
  [Category.{v} Y] {π : Y ⥤ Over (Spec (CommRingCat.of k))} {ι : Type u}
  {A : QuotientCharts H π ι} {μ : H →ₗ[k] k} (Q : A.Quotient) {N : Q.pt.left.Modules}
  [N.IsQuasicoherent] {L : StackModule π} {c : Q.pullModule N ⟶ L}

/-- The map from a direct image to the sections on a chart is injective over the chart. -/
theorem injective_of_isDirectImage (hA : A.IsAtlas) (hc : IsDirectImage (M := ⟨Q.pt, Q.q⟩) c)
    {i : ι} {V : Q.pt.left.Opens} (hV : (V : Set Q.pt.left) ⊆ Set.range (Q.chart i).left) :
    Function.Injective fun s : Γ(N, V) ↦ (c.app (A.obj i)).app (Q.toPt (A.obj i) ⁻¹ᵁ V)
      (pullbackSectionHom (Q.toPt (A.obj i)) N le_rfl s) := fun s s' h ↦ by
  have h₁ := (Q.isCompatible_pullbackSectionHom s).map c
  have h₂ := (Q.isCompatible_pullbackSectionHom s').map c
  exact (hc V _ fun _ _ f ↦ h₂ f).unique (congrFun (h₁.ext_of_subset h₂ hA hV h)) fun _ ↦ rfl

/-- The sections of a direct image on the quotient of a chart are a finite module. -/
theorem finite_of_isDirectImage (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ) {i : ι}
    [Algebra.FiniteType k (A.B i)] (hL : (L.obj (A.obj i)).HasFiniteSections)
    (hc : IsDirectImage (M := ⟨Q.pt, Q.q⟩) c) [IsOpenImmersion (Q.chart i).left] :
    Module.Finite Γ(Q.pt.left, (Q.chart i).left ''ᵁ ⊤) Γ(N, (Q.chart i).left ''ᵁ ⊤) := by
  let χ : Spec (.of (A.invariants i)) ⟶ Q.pt.left := (Q.chart i).left
  have : IsOpenImmersion χ := ‹_›
  let U : Q.pt.left.Opens := χ ''ᵁ ⊤
  let y := A.obj i
  let β := A.toBase i
  let s : A.B i →ₐ[A.invariants i] A.B i ⊗[k] H := Algebra.TensorProduct.includeLeft
  let t : A.B i →ₐ[A.invariants i] A.B i ⊗[k] H := (A.isAlgebraCoaction i).invariantCoaction
  obtain ⟨z, η, hη, f, f', hf, hf'⟩ := hA.exists_hom_hom (i := i) (R := .of (A.B i ⊗[k] H))
    (a := Spec.map (CommRingCat.ofHom s.toRingHom) ≫ inv β)
    (b := Spec.map (CommRingCat.ofHom t.toRingHom) ≫ inv β) (e := 𝟙 _)
    (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]; rfl)
    (by rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.id_comp]; rfl)
  have hf₁ : (π.map f).left ≫ β = η ≫ Spec.map (CommRingCat.ofHom s.toRingHom) := by
    rw [← hf, Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hf₁' : (π.map f').left ≫ β = η ≫ Spec.map (CommRingCat.ofHom t.toRingHom) := by
    rw [← hf', Category.assoc, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hy : Q.toPt y = (β ≫ Spec.map (CommRingCat.ofHom
      (algebraMap (A.invariants i) (A.B i)))) ≫ χ :=
    (congrArg (·.left) (Q.q_obj i)).trans (Category.assoc _ _ _).symm
  have hV : Q.toPt y ⁻¹ᵁ U = ⊤ := by
    rw [hy, Scheme.Hom.comp_preimage, Scheme.Hom.preimage_image_eq, Scheme.Hom.preimage_top]
  have hW : Q.toPt z ⁻¹ᵁ U = ⊤ := by
    rw [← Q.map_comp_toPt f, Scheme.Hom.comp_preimage, hV, Scheme.Hom.preimage_top]
  let φS : A.invariants i →+* Γ(Q.pt.left, U) :=
    ((Scheme.ΓSpecIso (.of (A.invariants i))).inv ≫ (χ.appIso ⊤).inv).hom
  let φB : A.B i →+* Γ((π.obj y).left, Q.toPt y ⁻¹ᵁ U) := (β.coordinates _).hom
  let φE : A.B i ⊗[k] H →+* Γ((π.obj z).left, Q.toPt z ⁻¹ᵁ U) := (η.coordinates _).hom
  have hB : Function.Bijective φB := β.bijective_coordinates hV
  have hE : Function.Bijective φE := η.bijective_coordinates hW
  have h₁ (a : A.B i) (h) : (π.map f).left.appLE (Q.toPt y ⁻¹ᵁ U) (Q.toPt z ⁻¹ᵁ U) h (φB a) =
      φE (s a) := congr($((Scheme.Hom.coordinates_comp_appLE hf₁ h).trans
      (η.coordinates_comp_map _ _)) a)
  have h₂ (a : A.B i) (h) : (π.map f').left.appLE (Q.toPt y ⁻¹ᵁ U) (Q.toPt z ⁻¹ᵁ U) h (φB a) =
      φE (t a) := congr($((Scheme.Hom.coordinates_comp_appLE hf₁' h).trans
      (η.coordinates_comp_map _ _)) a)
  have h₃ (a : A.invariants i) : (Q.toPt y).appLE U (Q.toPt y ⁻¹ᵁ U) le_rfl (φS a) = φB a := by
    have h := congr((Scheme.ΓSpecIso (.of (A.invariants i))).inv ≫
      $(Scheme.Hom.appIso_inv_comp_appLE hy le_rfl (by simp)))
    exact congr($(h.trans (β.coordinates_comp_map _ _)) a)
  let _ : Module (A.B i) Γ(L.obj y, Q.toPt y ⁻¹ᵁ U) := Module.compHom _ φB
  let _ : Module (A.B i ⊗[k] H) Γ(L.obj z, Q.toPt z ⁻¹ᵁ U) := Module.compHom _ φE
  let _ : Module (A.invariants i) Γ(N, U) := Module.compHom _ φS
  have hVa : IsAffineOpen (Q.toPt y ⁻¹ᵁ U) := by
    have : IsAffine (π.obj y).left := .of_isIso β
    rw [hV]
    exact isAffineOpen_top _
  have hWa : IsAffineOpen (Q.toPt z ⁻¹ᵁ U) := by
    have : IsAffine (π.obj z).left := .of_isIso η
    rw [hW]
    exact isAffineOpen_top _
  have : _root_.IsNoetherian (A.B i) Γ(L.obj y, Q.toPt y ⁻¹ᵁ U) := by
    have := Algebra.FiniteType.isNoetherianRing k (A.B i)
    have := hL _ hVa
    have : Module.Finite (A.B i) Γ(L.obj y, Q.toPt y ⁻¹ᵁ U) := by
      let _ := φB.toAlgebra
      have : Module.Finite (A.B i) Γ((π.obj y).left, Q.toPt y ⁻¹ᵁ U) :=
        .of_surjective (Algebra.linearMap _ _) hB.2
      have : IsScalarTower (A.B i) Γ((π.obj y).left, Q.toPt y ⁻¹ᵁ U)
        Γ(L.obj y, Q.toPt y ⁻¹ᵁ U) := .of_algebraMap_smul fun _ _ ↦ rfl
      exact .trans Γ((π.obj y).left, Q.toPt y ⁻¹ᵁ U) _
    infer_instance
  have : Module.Finite (A.invariants i) Γ(N, U) :=
    ((A.isAlgebraCoaction i).isAveraging hμ).finite_of_injective
      (N := Γ(L.obj y, Q.toPt y ⁻¹ᵁ U)) (N' := Γ(L.obj z, Q.toPt z ⁻¹ᵁ U))
      (p := L.pullSection f (Q.preimage_toPt_le U f))
      (q := L.pullSection f' (Q.preimage_toPt_le U f'))
      (j := ((c.app y).app (Q.toPt y ⁻¹ᵁ U)).hom.comp (pullbackSectionHom (Q.toPt y) N le_rfl))
      ?_ (fun a x ↦ (StackModule.pullSection_smul _ _ _).trans (congrArg (· • _) (h₂ a _)))
      (Q.injective_of_isDirectImage hA hc fun _ ⟨x, _, hx⟩ ↦ ⟨x, hx⟩) (fun a x ↦ ?_) fun x ↦
        have h₄ := (Q.isCompatible_pullbackSectionHom x).map c
        (h₄ f).trans (h₄ f').symm
  · let _ := φS.toAlgebra
    have : IsScalarTower (A.invariants i) Γ(Q.pt.left, U) Γ(N, U) :=
      .of_algebraMap_smul fun _ _ ↦ rfl
    exact Module.Finite.of_restrictScalars_finite (A.invariants i) Γ(Q.pt.left, U) Γ(N, U)
  · let eB := RingEquiv.ofBijective φB hB
    let eE := RingEquiv.ofBijective φE hE
    refine (isBaseChangeMap_pullbackSection (π.map f).left (L.obj y) hVa hWa
      (Q.preimage_toPt_le U f)).of_addEquiv eB.symm eE.symm (fun a ↦ ?_) (AddEquiv.refl _)
      (AddEquiv.ofBijective ((L.map f).app _).hom (ConcreteCategory.bijective_of_isIso _))
      (fun a x ↦ ?_) (fun a x ↦ ?_) fun _ ↦ rfl
    · obtain ⟨a, rfl⟩ := eB.surjective a
      rw [eB.symm_apply_apply]
      exact (eE.symm_apply_eq.2 (h₁ a _)).symm
    · exact congrArg (· • x) (eB.apply_symm_apply a).symm
    · refine (Hom.app_smul (L.map f) _ _).trans ?_
      exact congrArg (· • (L.map f).app _ x) (eE.apply_symm_apply a).symm
  · refine (congrArg ((c.app y).app _) (pullbackSection_smul _ _ _ _)).trans ?_
    refine (Hom.app_smul _ _ _).trans ?_
    exact congrArg (· • _) (h₃ a)

/-- **Direct images are coherent**: the direct image to the quotient of a module on the stack that
has finitely generated sections on the charts is coherent. -/
theorem coherent_of_isDirectImage (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ)
    [∀ i, Algebra.FiniteType k (A.B i)] (hL : ∀ i, (L.obj (A.obj i)).HasFiniteSections)
    (hc : IsDirectImage (M := ⟨Q.pt, Q.q⟩) c) : coherent N := by
  have (i : ι) := Q.isOpenImmersion i
  have (i : ι) : IsAffine ((Spec (.of (A.invariants i))).asOver (Spec (.of k))).left :=
    isAffine_Spec _
  refine ⟨‹_›, hasFiniteSections_of_iSup_eq_top (fun i ↦ (Q.chart i).left ''ᵁ ⊤)
    (fun i ↦ (isAffineOpen_top _).image_of_isOpenImmersion _) (top_unique fun x _ ↦ ?_)
    fun i ↦ Q.finite_of_isDirectImage hA hμ (hL i) hc⟩
  obtain ⟨i, y, hy⟩ := Q.exists_mem_range x
  exact Opens.mem_iSup.2 ⟨i, y, trivial, hy⟩

/-- The direct image to the quotient of a line bundle on the stack is coherent. -/
theorem coherent_of_isLineBundle (hA : A.IsAtlas) (hμ : IsNormalizedIntegral μ)
    [∀ i, Algebra.FiniteType k (A.B i)] (hL : L.IsLineBundle)
    (hc : IsDirectImage (M := ⟨Q.pt, Q.q⟩) c) : coherent N :=
  Q.coherent_of_isDirectImage hA hμ (fun i _ hU ↦ by
    have h := StatementNotions.isInvertible_of_rank_one (hL.isLocallyFree (A.obj i))
    have := h.invertible_sections hU
    infer_instance) hc

end QuotientCharts.Quotient

end AlgebraicGeometry
