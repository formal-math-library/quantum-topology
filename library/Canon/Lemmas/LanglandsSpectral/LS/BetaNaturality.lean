import Canon.Lemmas.LanglandsSpectral.LS.BetaPairing
import Canon.Lemmas.LanglandsSpectral.LS.Closed.ClosedFromDeformations

/-!
# Naturality of the pairing given by deformations with prescribed forms

Let the deformations over `K ⊕ Kᵐ[1]` of the bundles with connection over fields have classes in
the forms on an overlap modulo relations, and let every form over a reduced algebra give a
deformation whose pushforwards to fields have the classes of its inverse images.  Then the pairing
of horizontal coadjoint sections with deformations given by a natural residue duality commutes
with the maps of bundles, and the prescribed deformations pair by residues with inverse images.

## Main results

* `LanglandsSpectral.deformationPairing_natural`: naturality in the bundle;
* `LanglandsSpectral.exists_deformation_pairing_eq`: the prescribed values of the pairing.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.Prestack AlgebraicGeometry TensorProduct
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra (adjointComodule coadjointComodule)
open SSet (hoObj edgeClass)
open SSet.Truncated.HomotopyCategory (homMk homMk_id)

noncomputable section

namespace LanglandsSpectral

section Pushforwards

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k} {K : CommAlgCat.{u} k}
  {V : Type u} [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V] {σ : Y.points _⦋0⦌}

/-- An isomorphic deformation is the pushforward of a deformation along the projection. -/
theorem ShiftDeformation.Rel.isPushforward {d d' : ShiftDeformation K V σ} (h : d.Rel d') :
    d'.IsPushforward (x := resolvedDGPoint d.point) d.map (resolutionProj _) := by
  obtain ⟨ε, hε, hεm⟩ := h
  exact ⟨𝟙 _, ε, Category.id_comp _, hε.trans ((σ_naturality_apply (toAnimated k) 0 _).symm.trans
    (congrArg ((toAnimated k).app _) (algebraEdge_id_edge_eq _).symm)), hεm⟩

/-- A deformation is the pushforward of itself along the projection. -/
theorem ShiftDeformation.isPushforward_self (d : ShiftDeformation K V σ) :
    d.IsPushforward (x := resolvedDGPoint d.point) d.map (resolutionProj _) :=
  Rel.isPushforward ⟨Edge.id _, (σ_naturality_apply Y.proj 0 _).trans
    (congrArg _ (hom_app_fst d.point)),
      (congrArg (· ≫ d.map) (homMk_id _)).trans (Category.id_comp _)⟩

end Pushforwards

/-- A deformation has a pushforward along a map of bases with the induced map of coefficients. -/
theorem ShiftDeformation.exists_isPushforward_semilinear {k : Type u} [Field k] [CharZero k]
    {Y : Prestack k} {K K' : CommAlgCat.{u} k} {σ σ' : Y.points _⦋0⦌}
    (d : ShiftDeformation K (Fin 1 → K) σ) (γ : K →ₐ[k] K')
    {m : hoObj σ ⟶ hoObj σ'}
    (hm : dgPoints.IsEvaluationAlong (w := resolvedDGPoint d.point) (d.map ≫ m)
      (γ.comp (shiftEvaluation K (Fin 1 → K)))) :
    ∃ d' : ShiftDeformation K' (Fin 1 → K') σ',
      d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ m) (resolutionProj _ ≫
        shiftNat γ (coordinatewiseMap γ) (coordinatewiseMap_smul γ) 1) :=
  exists_isPushforward _ ((congrArg (dgPoints.IsEvaluationAlong (w := resolvedDGPoint d.point)
    (d.map ≫ m)) (CommDGAlgCat.zeroHomology_hom_ext fun z =>
      (shiftBase_toZeroHomology _ z).trans ((fst_extensionMap γ (coordinatewiseMap γ)
        (coordinatewiseMap_smul γ) _).trans
          (congrArg γ (shiftBase_toZeroHomology (resolutionProj _) z).symm)))).mpr hm)

/-- The coordinate of a class with coefficients in `K¹` is injective. -/
theorem classCoordinate_zero_injective {K Q : Type u} [CommRing K] [AddCommGroup Q] [Module K Q] :
    Function.Injective (classCoordinate (K := K) (Q := Q) (0 : Fin 1)) :=
  (TensorProduct.rid K Q).injective.comp
    ((LinearEquiv.funUnique (Fin 1) K K).lTensor Q).injective

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [CharZero k] [Algebra.FiniteType k H] in
/-- The inverse image of a section along the identity is the section. -/
theorem pullbackSection_id_apply (A : BundlePoint H X) (V : FDComod.{u, u} k H)
    (s : A.bundleSections V) : LocalSystemPoint.pullbackSection (𝟙 A) V s = s :=
  Subtype.ext ((congrArg (fun f => LinearMap.rTensor V f _)
    (LinearMap.ext fun a => overMap_id a)).trans (LinearMap.rTensor_id_apply _ _ _))

variable {Y : Prestack k} {C : ClassicalLanglands.Picard.TwoChartCover X.hom}
  (σ : BundlePoint H X → Y.points _⦋0⦌)
  (μ : ∀ {A B : BundlePoint H X}, (A ⟶ B) → (hoObj (σ A) ⟶ hoObj (σ B)))
  (cls : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra → ∀ n : ℕ,
    ShiftDeformation A.toBunPoint.algebra (Fin n → A.toBunPoint.algebra) (σ A) →
      (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)
        ⊗[A.toBunPoint.algebra] (Fin n → A.toBunPoint.algebra))
  (Ψ : ∀ A : BundlePoint H X, IsField A.toBunPoint.algebra →
    (A.horizontalSections (coadjointComodule k H) ≃ₗ[A.toBunPoint.algebra]
    Module.Dual (CommRingCat.of A.toBunPoint.algebra)
      (overlapForms C (adjointComodule k H) A ⧸ overlapRelations C (adjointComodule k H) A)))
  (hforms : ∀ (A : BundlePoint H X) [IsReduced A.toBunPoint.algebra]
    (x : overlapForms C (adjointComodule k H) A),
    ∃ d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (σ A),
      ∀ {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra)
        (d' : ShiftDeformation A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra) (σ A')),
        d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ μ m)
          (resolutionProj _ ≫ shiftNat m.toBunHom.map.hom
            (coordinatewiseMap m.toBunHom.map.hom)
            (coordinatewiseMap_smul m.toBunHom.map.hom) 1) →
        ∀ x', IsInverseImageForm C (adjointComodule k H) m x x' →
          classCoordinate 0 (cls A' hA' 1 d') = Submodule.Quotient.mk x')

include hforms in
/-- Over a field a deformation is isomorphic to the prescribed deformation of a form with its
class, so its pushforwards have the classes of the inverse images of the form. -/
theorem exists_form_of_deformation (hμid : ∀ A : BundlePoint H X, μ (𝟙 A) = 𝟙 _)
    (hcls : ∀ A hA, IsShiftClass (cls A hA))
    (hΨ : ∀ {A A' : BundlePoint H X} (m : A ⟶ A') (hA : IsField A.toBunPoint.algebra)
      (hA' : IsField A'.toBunPoint.algebra) (s : A.horizontalSections (coadjointComodule k H))
      (s' : A'.horizontalSections (coadjointComodule k H)),
      LocalSystemPoint.pullbackSection m (coadjointComodule k H) s.1 = s'.1 →
        ∀ x x', IsInverseImageForm C (adjointComodule k H) m x x' →
          Ψ A' hA' s' (Submodule.Quotient.mk x') =
            m.toBunHom.map.hom (Ψ A hA s (Submodule.Quotient.mk x)))
    {A : BundlePoint H X} (hA : IsField A.toBunPoint.algebra)
    (d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (σ A)) :
    ∃ x : overlapForms C (adjointComodule k H) A,
      classCoordinate 0 (cls A hA 1 d) = Submodule.Quotient.mk x ∧
      ∀ {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra)
        (d' : ShiftDeformation A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra) (σ A')),
        d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ μ m)
          (resolutionProj _ ≫ shiftNat m.toBunHom.map.hom
            (coordinatewiseMap m.toBunHom.map.hom)
            (coordinatewiseMap_smul m.toBunHom.map.hom) 1) →
        ∀ x', IsInverseImageForm C (adjointComodule k H) m x x' →
          classCoordinate 0 (cls A' hA' 1 d') = Submodule.Quotient.mk x' := by
  let := hA.toField
  obtain ⟨x, hx⟩ := Submodule.Quotient.mk_surjective _ (classCoordinate 0 (cls A hA 1 d))
  obtain ⟨dx, hdx⟩ := hforms A x
  obtain ⟨x₀, hx₀⟩ := exists_isInverseImageForm C (adjointComodule k H) (𝟙 A) x
  have hself : dx.IsPushforward (x := resolvedDGPoint dx.point) (dx.map ≫ μ (𝟙 A))
      (resolutionProj _ ≫ shiftNat (𝟙 A : A ⟶ A).toBunHom.map.hom
        (coordinatewiseMap (𝟙 A : A ⟶ A).toBunHom.map.hom)
        (coordinatewiseMap_smul (𝟙 A : A ⟶ A).toBunHom.map.hom) 1) := by
    rw [hμid, Category.comp_id, show shiftNat (𝟙 A : A ⟶ A).toBunHom.map.hom
      (coordinatewiseMap (𝟙 A : A ⟶ A).toBunHom.map.hom)
      (coordinatewiseMap_smul (𝟙 A : A ⟶ A).toBunHom.map.hom) 1 = 𝟙 _ from
        hom_ext_apply fun a => TrivSqZeroExt.ext
          (fst_extensionMap _ _ (coordinatewiseMap_smul _) a)
          (snd_extensionMap _ _ (coordinatewiseMap_smul _) a)]
    exact (congrArg (dx.IsPushforward (x := resolvedDGPoint dx.point) dx.map)
      (Category.comp_id _)).mpr dx.isPushforward_self
  have hclass : classCoordinate 0 (cls A hA 1 dx) = Submodule.Quotient.mk x := by
    refine (hdx (𝟙 A) hA dx hself x₀ hx₀).trans (sub_eq_zero.1
      ((Module.forall_dual_apply_eq_zero_iff A.toBunPoint.algebra _).1 fun g => ?_))
    obtain ⟨s, rfl⟩ := (Ψ A hA).surjective g
    rw [map_sub, sub_eq_zero]
    exact hΨ (𝟙 A) hA hA s s (pullbackSection_id_apply A _ _) x x₀ hx₀
  have hrel : dx.Rel d := (hcls A hA).rel_of_apply_eq
    (classCoordinate_zero_injective (hclass.trans hx))
  exact ⟨x, hx.symm, fun m hA' d' hd' =>
    hdx m hA' d' (isPushforward_trans hrel.isPushforward (μ m) hd')⟩

include hforms in
/-- **The pairing is natural in the bundle.** -/
theorem deformationPairing_natural (hμid : ∀ A : BundlePoint H X, μ (𝟙 A) = 𝟙 _)
    (hcls : ∀ A hA, IsShiftClass (cls A hA))
    (hΨ : ∀ {A A' : BundlePoint H X} (m : A ⟶ A') (hA : IsField A.toBunPoint.algebra)
      (hA' : IsField A'.toBunPoint.algebra) (s : A.horizontalSections (coadjointComodule k H))
      (s' : A'.horizontalSections (coadjointComodule k H)),
      LocalSystemPoint.pullbackSection m (coadjointComodule k H) s.1 = s'.1 →
        ∀ x x', IsInverseImageForm C (adjointComodule k H) m x x' →
          Ψ A' hA' s' (Submodule.Quotient.mk x') =
            m.toBunHom.map.hom (Ψ A hA s (Submodule.Quotient.mk x)))
    {A A' : BundlePoint H X} (m : A ⟶ A') (hA : IsField A.toBunPoint.algebra)
    (hA' : IsField A'.toBunPoint.algebra) (s : A.horizontalSections (coadjointComodule k H))
    (s' : A'.horizontalSections (coadjointComodule k H))
    (hs : LocalSystemPoint.pullbackSection m (coadjointComodule k H) s.1 = s'.1)
    (d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (σ A))
    (d' : ShiftDeformation A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra) (σ A'))
    (hd' : d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ μ m)
      (resolutionProj _ ≫ shiftNat m.toBunHom.map.hom
        (coordinatewiseMap m.toBunHom.map.hom)
        (coordinatewiseMap_smul m.toBunHom.map.hom) 1)) :
    deformationPairing (Ψ A' hA') (cls A' hA') 1 d' s' 0 =
      m.toBunHom.map.hom (deformationPairing (Ψ A hA) (cls A hA) 1 d s 0) := by
  obtain ⟨x, hx, hpush⟩ := exists_form_of_deformation σ μ cls Ψ hforms hμid hcls hΨ hA d
  obtain ⟨x', hx'⟩ := exists_isInverseImageForm C (adjointComodule k H) m x
  refine deformationPairing_apply_map ?_
  rw [hpush m hA' d' hd' x' hx', hx]
  exact hΨ m hA hA' s s' hs x x' hx'

include hforms in
/-- **The prescribed deformations pair by residues with the inverse images.** -/
theorem exists_deformation_pairing_eq
    (hμ : ∀ {A B : BundlePoint H X} (m : A ⟶ B) {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
      {h : hoObj v.1.1 ⟶ hoObj (σ A)}
      {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] A.toBunPoint.algebra},
      dgPoints.IsEvaluationAlong h θ →
        dgPoints.IsEvaluationAlong (h ≫ μ m) (m.toBunHom.map.hom.comp θ))
    (A : BundlePoint H X) [IsReduced A.toBunPoint.algebra]
    (x : overlapForms C (adjointComodule k H) A) :
    ∃ d : ShiftDeformation A.toBunPoint.algebra (Fin 1 → A.toBunPoint.algebra) (σ A),
      ∀ {A' : BundlePoint H X} (m : A ⟶ A') (hA' : IsField A'.toBunPoint.algebra),
        ∃ d' : ShiftDeformation A'.toBunPoint.algebra (Fin 1 → A'.toBunPoint.algebra) (σ A'),
          d'.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ μ m)
            (resolutionProj _ ≫ shiftNat m.toBunHom.map.hom
              (coordinatewiseMap m.toBunHom.map.hom)
              (coordinatewiseMap_smul m.toBunHom.map.hom) 1) ∧
          ∀ (s : A'.horizontalSections (coadjointComodule k H)) x',
            IsInverseImageForm C (adjointComodule k H) m x x' →
            deformationPairing (Ψ A' hA') (cls A' hA') 1 d' s 0 =
              Ψ A' hA' s (Submodule.Quotient.mk x') := by
  obtain ⟨d, hd⟩ := hforms A x
  refine ⟨d, fun m hA' => ?_⟩
  obtain ⟨d', hd'⟩ := d.exists_isPushforward_semilinear m.toBunHom.map.hom (hμ m d.isEvaluation)
  exact ⟨d', hd', fun s x' hx' => (deformationPairing_apply _ _ 1 d' s 0).trans
    (congrArg (Ψ _ hA' s) (hd m hA' d' hd' x' hx'))⟩

end LanglandsSpectral

end
