/-
The normalisation of the closure of a point of a complex scheme.
-/
import Canon.Lemmas.Supplements.ComplexVariety.IntegralClosure
import Canon.Lemmas.StatementNotions.CompactSupport.SchemePoints
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.ResidueField

/-!
# The normalisation of the closure of a point

Let `η` be a point of a scheme `S` locally of finite type over the complex numbers. The relative
normalisation of `S` in the spectrum of the residue field of `η` is a normal integral scheme, finite
over `S`, and birational onto the closure of `η`.

## Main results

* `TwistedModuli.exists_normalisation`
-/

universe u

open CategoryTheory AlgebraicGeometry Scheme StatementNotions

noncomputable section

namespace TwistedModuli

/-- The integral closure of an algebra of finite type over the complex numbers in a field whose
elements are fractions is finite. -/
theorem finite_integralClosure_of_fractions {R K : Type*} [CommRing R] [Algebra ℂ R]
    [Algebra.FiniteType ℂ R] [Field K] [Algebra R K]
    (h : ∀ c : K, ∃ a u : R, algebraMap R K u ≠ 0 ∧ algebraMap R K u * c = algebraMap R K a) :
    Module.Finite R (integralClosure R K) := by
  let A := R ⧸ RingHom.ker (algebraMap R K)
  let _ : Algebra A K := (RingHom.kerLift (algebraMap R K)).toAlgebra
  have : IsScalarTower R A K := .of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap A K) := RingHom.kerLift_injective _
  have : IsDomain A := hinj.isDomain (algebraMap A K)
  have : FaithfulSMul A K := (faithfulSMul_iff_algebraMap_injective A K).2 hinj
  have : IsFractionRing A K := .of_field A K fun c => by
    obtain ⟨a, u, hu, huc⟩ := h c
    exact ⟨Ideal.Quotient.mk _ a, Ideal.Quotient.mk _ u, (eq_div_iff hu).2
      ((mul_comm _ _).trans huc)⟩
  have := Supplements.finite_integralClosure ℂ A
  have : Module.Finite A (integralClosure A K) :=
    .equiv (FractionRing.algEquiv A K).mapIntegralClosure.toLinearEquiv
  have h0 : Module.Finite R (integralClosure A K) := .trans A _
  have : Module.Finite R
      ((Subalgebra.toSubmodule (integralClosure A K)).restrictScalars R) := h0
  have h1 : Subalgebra.toSubmodule (integralClosure R K) =
      (Subalgebra.toSubmodule (integralClosure A K)).restrictScalars R := by
    ext c
    exact ⟨fun hc => IsIntegral.tower_top (R := R) hc, fun hc => isIntegral_trans (R := R) c hc⟩
  exact .equiv (LinearEquiv.ofEq _ _ h1).symm

/-- The functions on the spectrum of the residue field over an open set around the point. -/
theorem exists_equiv_residueField {S : Scheme.{u}} {η : S} {U : S.Opens} (hη : η ∈ U) :
    ∃ e : Γ(Spec (S.residueField η), S.fromSpecResidueField η ⁻¹ᵁ U) ≃+* S.residueField η,
      ∀ a, e ((S.fromSpecResidueField η).app U a) = S.evaluation U η hη a := by
  have hx : S.fromSpecResidueField η ⁻¹ᵁ U = ⊤ := top_le_iff.1 fun s _ => by simp [hη]
  have hx' : ⊤ ≤ Spec.map (S.residue η) ⁻¹ᵁ S.fromSpecStalk η ⁻¹ᵁ U := hx.ge
  have h1 : (S.fromSpecResidueField η).appLE U ⊤ hx.ge =
      S.evaluation U η hη ≫ (ΓSpecIso _).inv := by
    have h2 : (S.fromSpecResidueField η).appLE U ⊤ hx.ge = (S.fromSpecStalk η).app U ≫
        (Spec.map (S.residue η)).appLE (S.fromSpecStalk η ⁻¹ᵁ U) ⊤ hx' := Hom.comp_appLE ..
    rw [h2, fromSpecStalk_app hη, Category.assoc, Category.assoc, Hom.map_appLE, ← germ_residue,
      Category.assoc]
    congr 1
    rw [Iso.inv_comp_eq, ← ΓSpecIso_naturality_assoc]
    simp [Hom.appTop, Hom.app_eq_appLE]
  let e₀ : Γ(Spec (S.residueField η), S.fromSpecResidueField η ⁻¹ᵁ U) ≅ S.residueField η :=
    (Spec _).presheaf.mapIso (eqToIso hx.symm).op ≪≫ ΓSpecIso _
  refine ⟨e₀.commRingCatIsoToRingEquiv, fun a => ?_⟩
  have h : (S.fromSpecResidueField η).app U ≫ e₀.hom = S.evaluation U η hη := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans ?_)
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact congrArg (fun g => g.hom a) h

/-- The elements of the residue field are fractions of the functions on an affine open set. -/
theorem exists_evaluation_mul_eq {S : Scheme.{u}} {η : S} {U : S.Opens} (hU : IsAffineOpen U)
    (hη : η ∈ U) (c : S.residueField η) : ∃ a u : Γ(S, U), S.evaluation U η hη u ≠ 0 ∧
      S.evaluation U η hη u * c = S.evaluation U η hη a := by
  obtain ⟨g, rfl⟩ := S.residue_surjective η c
  let _ := TopCat.Presheaf.algebra_section_stalk S.presheaf ⟨η, hη⟩
  have := hU.isLocalization_stalk ⟨η, hη⟩
  obtain ⟨⟨a, u⟩, h⟩ := IsLocalization.surj (hU.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl g
  refine ⟨a, u, ?_, ?_⟩
  · exact ((IsLocalization.map_units (S.presheaf.stalk η) u).map (S.residue η).hom).ne_zero
  · have h1 := congrArg (S.residue η).hom h
    rw [map_mul, mul_comm] at h1
    exact h1

/-- The functions on the normalisation over an affine open set around the point. -/
theorem exists_equiv_integralClosure {S : Scheme.{u}} {η : S} {U : S.Opens}
    (hU : IsAffineOpen U) (hη : η ∈ U) : letI := (S.evaluation U η hη).hom.toAlgebra
    ∃ E : Γ((S.fromSpecResidueField η).normalization,
        (S.fromSpecResidueField η).fromNormalization ⁻¹ᵁ U) ≃+*
          integralClosure Γ(S, U) (S.residueField η),
      ∀ a, E ((S.fromSpecResidueField η).fromNormalization.app U a) = algebraMap _ _ a := by
  let f := S.fromSpecResidueField η
  let _ := (S.evaluation U η hη).hom.toAlgebra
  let _ := (f.app U).hom.toAlgebra
  obtain ⟨e, he⟩ := exists_equiv_residueField hη
  let e' : Γ(Spec (S.residueField η), f ⁻¹ᵁ U) ≃ₐ[Γ(S, U)] S.residueField η :=
    AlgEquiv.ofRingEquiv (f := e) he
  refine ⟨(f.normalizationObjIso hU).commRingCatIsoToRingEquiv.trans
    e'.mapIntegralClosure.toRingEquiv, fun a => ?_⟩
  have h1 := congrArg (fun g => g.hom a) ((Iso.eq_comp_inv _).1 (f.fromNormalization_app hU))
  exact (congrArg e'.mapIntegralClosure h1).trans (e'.mapIntegralClosure.commutes a)

/-- The integral closure in a field of fractions is integrally closed. -/
theorem isIntegrallyClosed_of_fractions {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    (h : ∀ c : K, ∃ a u : R, algebraMap R K u ≠ 0 ∧ algebraMap R K u * c = algebraMap R K a) :
    IsIntegrallyClosed (integralClosure R K) := by
  have : IsFractionRing (integralClosure R K) K := .of_field _ K fun c => by
    obtain ⟨a, u, hu, huc⟩ := h c
    exact ⟨algebraMap R _ a, algebraMap R _ u, (eq_div_iff hu).2 ((mul_comm _ _).trans huc)⟩
  exact (isIntegrallyClosed_iff_isIntegrallyClosedIn K).2 inferInstance

section

variable {S : Scheme.{u}} (η : S)

/-- The normalisation lies over the closure of the point. -/
theorem range_fromNormalization :
    Set.range (S.fromSpecResidueField η).fromNormalization = closure {η} := by
  let f := S.fromSpecResidueField η
  have hf (s : Spec (S.residueField η)) : f.fromNormalization (f.toNormalization s) = η := by
    rw [← Hom.comp_apply, f.toNormalization_fromNormalization]
    exact fromSpecResidueField_apply η s
  refine Set.Subset.antisymm ?_ (closure_minimal (Set.singleton_subset_iff.2 ⟨_, hf default⟩)
    f.fromNormalization.isClosedMap.isClosed_range)
  rw [← Set.image_univ, ← f.toNormalization.denseRange.closure_range]
  refine (image_closure_subset_closure_image f.fromNormalization.continuous).trans
    (closure_mono ?_)
  rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
  exact hf s

variable {η}

/-- An open set with points of the normalisation contains the point. -/
theorem mem_of_fromNormalization_mem {U : S.Opens} {x : (S.fromSpecResidueField η).normalization}
    (hx : (S.fromSpecResidueField η).fromNormalization x ∈ U) : η ∈ U :=
  (specializes_iff_mem_closure.2
    ((range_fromNormalization η).le (Set.mem_range_self x))).mem_open U.2 hx

/-- The functions on the normalisation are fractions of functions on affine open sets. -/
theorem exists_fromNormalization_mul_eq {U : S.Opens} (hU : IsAffineOpen U) (hη : η ∈ U)
    (b : Γ((S.fromSpecResidueField η).normalization,
      (S.fromSpecResidueField η).fromNormalization ⁻¹ᵁ U)) :
    ∃ a u : Γ(S, U), (S.fromSpecResidueField η).fromNormalization.app U u ≠ 0 ∧
      (S.fromSpecResidueField η).fromNormalization.app U u * b =
        (S.fromSpecResidueField η).fromNormalization.app U a := by
  let _ := (S.evaluation U η hη).hom.toAlgebra
  obtain ⟨E, hE⟩ := exists_equiv_integralClosure hU hη
  obtain ⟨a, u, hu, hua⟩ := exists_evaluation_mul_eq hU hη (E b).1
  refine ⟨a, u, fun h0 => hu ?_, E.injective (Subtype.ext ?_)⟩
  · exact congrArg Subtype.val ((hE u).symm.trans ((congrArg E h0).trans (map_zero E)))
  · rw [map_mul, hE, hE]
    exact hua

/-- The local rings of the normalisation are integrally closed. -/
theorem isIntegrallyClosed_stalk (x : (S.fromSpecResidueField η).normalization) :
    IsIntegrallyClosed ((S.fromSpecResidueField η).normalization.presheaf.stalk x) := by
  let ν := (S.fromSpecResidueField η).fromNormalization
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := ν x) (U := ⊤) trivial
  have hη : η ∈ U := mem_of_fromNormalization_mem hx
  let _ := (S.evaluation U η hη).hom.toAlgebra
  obtain ⟨E, hE⟩ := exists_equiv_integralClosure hU hη
  have := isIntegrallyClosed_of_fractions (R := Γ(S, U)) (exists_evaluation_mul_eq hU hη)
  have : IsIntegrallyClosed Γ(_, ν ⁻¹ᵁ U) := .of_equiv E.symm
  have : Nonempty (ν ⁻¹ᵁ U) := ⟨⟨x, hx⟩⟩
  let _ := TopCat.Presheaf.algebra_section_stalk
    (S.fromSpecResidueField η).normalization.presheaf (⟨x, hx⟩ : ν ⁻¹ᵁ U)
  have := (hU.preimage ν).isLocalization_stalk ⟨x, hx⟩
  exact isIntegrallyClosed_of_isLocalization _ _
    (((hU.preimage ν).primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl_le_nonZeroDivisors)

end

/-- The normalisation is finite over a complex scheme. -/
theorem isFinite_fromNormalization {S : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType S.hom]
    (η : S.left) :
    IsFinite (S.left.fromSpecResidueField η).fromNormalization := by
  refine (isFinite_iff _).2 ⟨inferInstance, fun U hU => ?_⟩
  by_cases hη : η ∈ U
  · let _ := (S.left.evaluation U η hη).hom.toAlgebra
    obtain ⟨E, hE⟩ := exists_equiv_integralClosure hU hη
    let _ := (SchemePoints.constHom U).toAlgebra
    have : Algebra.FiniteType ℂ Γ(S.left, U) := by
      obtain ⟨n, π, hπ, hC⟩ := SchemePoints.exists_presentation hU
      exact .of_surjective { π with commutes' := RingHom.congr_fun hC } hπ
    have h1 := finite_integralClosure_of_fractions (exists_evaluation_mul_eq hU hη)
    convert (RingHom.Finite.of_surjective E.symm.toRingHom E.symm.surjective).comp
      (RingHom.finite_algebraMap.2 h1)
    exact RingHom.ext fun a => E.eq_symm_apply.2 (hE a)
  · have h1 : (S.left.fromSpecResidueField η).fromNormalization ⁻¹ᵁ U = ⊥ :=
      TopologicalSpace.Opens.ext (Set.eq_empty_of_forall_notMem fun x hx =>
        hη (mem_of_fromNormalization_mem hx))
    have : Subsingleton Γ(_, (S.left.fromSpecResidueField η).fromNormalization ⁻¹ᵁ U) := by
      rw [h1]
      infer_instance
    exact .of_surjective _ fun b => ⟨0, Subsingleton.elim _ _⟩

/-- **The normalisation of the closure of a point**: a normal integral scheme that is finite and
birational over the closure. -/
theorem exists_normalisation {S : Over (Spec (CommRingCat.of ℂ))} [LocallyOfFiniteType S.hom]
    (η : S.left) : ∃ (X : Over (Spec (CommRingCat.of ℂ))) (ν : X ⟶ S),
      IsFinite ν.left ∧ IsIntegral X.left ∧ (∀ x, IsIntegrallyClosed (X.left.presheaf.stalk x)) ∧
        Set.range ν.left = closure {η} ∧ ∀ {U : S.left.Opens}, IsAffineOpen U →
          ∀ x, ν.left x ∈ U → ∀ b : Γ(X.left, ν.left ⁻¹ᵁ U), ∃ a u : Γ(S.left, U),
            ν.left.app U u ≠ 0 ∧ ν.left.app U u * b = ν.left.app U a :=
  ⟨Over.mk ((S.left.fromSpecResidueField η).fromNormalization ≫ S.hom), Over.homMk _,
    isFinite_fromNormalization η,
    inferInstanceAs (IsIntegral (S.left.fromSpecResidueField η).normalization),
    isIntegrallyClosed_stalk, range_fromNormalization η,
    fun hU _ hx => exists_fromNormalization_mul_eq hU (mem_of_fromNormalization_mem hx)⟩

end TwistedModuli
