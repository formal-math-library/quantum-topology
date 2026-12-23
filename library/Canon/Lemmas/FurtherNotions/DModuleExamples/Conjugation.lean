import Canon.ClassicalLanglands.DModule.OperatorSettings
import Canon.Lemmas.DerivedGeometry.AffineDerivationOperator
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complex conjugation is no differential operator

On `Spec ℂ` over `ℝ` a top form is its value, a complex number. Conjugation of the value is an
`ℝ`-linear map which commutes with restriction and is no differential operator, as these commute
with the imaginary unit.

## Main results

* `FurtherNotions.Conjugation.isOrderLE_apply_sqrt`, `FurtherNotions.Conjugation.mul_unitI`
* `FurtherNotions.Conjugation.conjForm`
-/

noncomputable section

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry TopologicalSpace
  DerivedGeometry.DifferentialOperatorSheafTests

namespace FurtherNotions.Conjugation

attribute [local instance] sectionsAlgebra

/-- An operator of bounded order commutes with a square root of minus one. -/
theorem isOrderLE_apply_sqrt {k A M N : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {qM : A →ₐ[k] Module.End k M}
    {qN : A →ₐ[k] Module.End k N} {n : ℕ} {P : M →ₗ[k] N} (hP : IsOrderLE qM qN n P) {a : A}
    (ha : a * a = -1) (m : M) : P (qM a m) = qN a (P m) := by
  induction n generalizing P m with
  | zero => exact isOrderLE_zero_iff.1 hP a m
  | succ n ih =>
    have e := ih (isOrderLE_succ_iff.1 hP a) m
    have hM : qM a (qM a m) = -m := by
      rw [← Module.End.mul_apply, ← map_mul, ha, map_neg, map_one]
      rfl
    have hN : qN a (qN a (P m)) = -P m := by
      rw [← Module.End.mul_apply, ← map_mul, ha, map_neg, map_one]
      rfl
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, hM, hN, map_neg] at e
    have h2 : (2 : k) • (qN a (P (qM a m)) + P m) = 0 := by
      rw [two_smul]
      linear_combination (norm := abel) -e
    have h0 := congrArg (qN a) (eq_neg_of_add_eq_zero_left
      ((smul_eq_zero.1 h2).resolve_left two_ne_zero))
    rw [map_neg, ← Module.End.mul_apply, ← map_mul, ha, map_neg, map_one] at h0
    exact neg_injective h0

/-- On a bimodule with a generator on which the ring acts alike from both sides, a central element
does so everywhere. -/
theorem central_smul {D S : Type*} [Ring D] [AddCommGroup S] (l : D →+* AddMonoid.End S)
    (r : Dᵐᵒᵖ →+* AddMonoid.End S) (hlr : ∀ P Q s, r Q (l P s) = l P (r Q s)) {e : S}
    (he : Function.Surjective fun P => r (.op P) e) (he' : ∀ P, l P e = r (.op P) e) {a : D}
    (ha : ∀ P, P * a = a * P) (s : S) : l a s = r (.op a) s := by
  have h (P Q) : r (.op P) (r (.op Q) e) = r (.op (Q * P)) e := by
    rw [MulOpposite.op_mul, map_mul]
    rfl
  obtain ⟨P, rfl⟩ := he s
  change l a (r (.op P) e) = r (.op a) (r (.op P) e)
  rw [← hlr, he', h, h, ha]

/-- The complex numbers over the real numbers. -/
abbrev plane : Over (Spec (CommRingCat.of ℝ)) := specOver ℝ ℂ

instance : Subsingleton plane.left :=
  inferInstanceAs (Subsingleton (PrimeSpectrum ℂ))

instance : Etale plane.hom := by
  have : Algebra.FormallyEtale ℝ ℂ := Algebra.FormallyEtale.of_isSeparable ℝ ℂ
  have : Algebra.FinitePresentation ℝ ℂ := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  exact (HasRingHomProperty.Spec_iff (P := @Etale)).2 (RingHom.etale_algebraMap.2 {})

theorem le_dimensionLocus (U : plane.left.Opens) : U ≤ U ⊓ dimensionLocus plane 0 :=
  le_inf le_rfl (le_top.trans
    (le_sSup (inferInstanceAs (SmoothOfRelativeDimension 0 ((⊤ : plane.left.Opens).ι ≫ plane.hom)))))

/-- The imaginary unit as a function. -/
def unitI : Γ(plane.left, ⊤) := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom Complex.I

theorem unitI_sq : unitI * unitI = -1 := by
  rw [unitI, ← map_mul, Complex.I_mul_I, map_neg, map_one]

theorem unitI_ne_neg : unitI ≠ -unitI := fun h => by
  have e := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv).1
    (h.trans (map_neg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom Complex.I).symm)
  exact Complex.I_ne_zero (by linear_combination (e : Complex.I = -Complex.I) / 2)

/-- The operators commute with the imaginary unit. -/
theorem mul_unitI (P : differentialOperatorsOn plane ⊤) :
    P * mulOn plane ⊤ unitI = mulOn plane ⊤ unitI * P := by
  refine Subtype.ext (funext fun W => LinearMap.ext fun s => ?_)
  refine TopCat.Presheaf.IsSheaf.section_ext plane.left.sheaf.2 fun x hx => ?_
  obtain ⟨V, hxV, n, hn⟩ := exists_order_operator P x trivial
  have hV : W.1 ≤ V := fun y _ => Subsingleton.elim x y ▸ hxV
  refine ⟨W.1, le_rfl, hx, congrArg (restrictSections plane le_rfl) ?_⟩
  refine isOrderLE_apply_sqrt (hn W hV) (a := restrictSections plane W.2 unitI) ?_ s
  rw [← map_mul, unitI_sq, map_neg, map_one]

/-- Complex conjugation, on the spectrum. -/
def conjMap : plane ⟶ plane :=
  Over.homMk (Spec.map (CommRingCat.ofHom
    ((Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) : ℂ →+* ℂ))) (by
      change Spec.map _ ≫ Spec.map _ = Spec.map _
      rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext fun r => Complex.conjAe.commutes r)

theorem conjMap_le {U V : plane.left.Opens} (h : U ≤ V) : U ≤ conjMap.left ⁻¹ᵁ V := fun x hx =>
  show conjMap.left x ∈ V from Subsingleton.elim x (conjMap.left x) ▸ h hx

theorem conjMap_unitI {U V : plane.left.Opens} (h : U ≤ V) :
    pullbackSections conjMap (conjMap_le h) (restrictSections plane le_top unitI) =
      -restrictSections plane le_top unitI := by
  have e : pullbackSections conjMap (conjMap_le (le_refl ⊤)) unitI = -unitI := by
    change (conjMap.left.appLE ⊤ (conjMap.left ⁻¹ᵁ ⊤) le_rfl).hom unitI = -unitI
    rw [Scheme.Hom.appLE_eq_app]
    refine (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
      ((Complex.conjAe : ℂ ≃ₐ[ℝ] ℂ) : ℂ →+* ℂ))) Complex.I).symm.trans ?_
    change (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom (Complex.conjAe Complex.I) = _
    rw [Complex.conjAe_coe, Complex.conj_I, map_neg]
    rfl
  refine (pullbackSections_restrict conjMap (conjMap_le h) le_top unitI).symm.trans ?_
  refine (restrict_pullbackSections conjMap (conjMap_le (le_refl ⊤)) le_top unitI).symm.trans ?_
  exact (congrArg (restrictSections plane le_top) e).trans (map_neg _ _)

section Forms

variable {U V : plane.left.Opens}

/-- The value of a form. -/
def value (η : TopForm plane U) : Γ(plane.left, U) :=
  η.eval 0 ⟨U, le_dimensionLocus U⟩ Fin.elim0

theorem value_smul (a : Γ(plane.left, U)) (η : TopForm plane U) : value (a • η) = a * value η :=
  (eval_formSMul a η 0 _ _).trans (congrArg (· * value η) (restrictSections_self plane U a))

/-- The form with a given value. -/
def formOf (s : Γ(plane.left, U)) : TopForm plane U :=
  ⟨fun i => match i with
    | ⟨0, W⟩ => AlternatingMap.constOfIsEmpty _ _ _ (restrictSections plane (W.2.trans inf_le_left) s)
    | ⟨_ + 1, _⟩ => 0,
  fun n W W' h v => by
    cases n with
    | zero => exact restrictSections_restrictSections plane _ h s
    | succ n => exact map_zero _⟩

theorem value_formOf (s : Γ(plane.left, U)) : value (formOf s) = s :=
  restrictSections_self plane U s

theorem formOf_add (s t : Γ(plane.left, U)) : formOf (s + t) = formOf s + formOf t :=
  TopForm.ext fun n W v => match n, W, v with
    | 0, W, _ => map_add (restrictSections plane (W.2.trans inf_le_left)) s t
    | _ + 1, _, _ => (add_zero _).symm

theorem formOf_mul (a s : Γ(plane.left, U)) : formOf (a * s) = a • formOf s :=
  TopForm.ext fun n W v => match n, W, v with
    | 0, W, _ => map_mul (restrictSections plane (W.2.trans inf_le_left)) a s
    | _ + 1, _, _ => (mul_zero _).symm

theorem restrict_formOf (h : V ≤ U) (s : Γ(plane.left, U)) :
    TopForm.restrict h (formOf s) = formOf (restrictSections plane h s) :=
  TopForm.ext fun n W v => match n, W, v with
    | 0, W, _ => (restrictSections_restrictSections plane h (W.2.trans inf_le_left) s).symm
    | _ + 1, _, _ => rfl

/-- Conjugation of the value. -/
def conjForm (h : U ≤ V) : TopForm plane V →ₗ[ℝ] TopForm plane U where
  toFun η := formOf (pullbackSections conjMap (conjMap_le h) (value η))
  map_add' η θ := (congrArg formOf (map_add _ (value η) (value θ))).trans (formOf_add _ _)
  map_smul' c η := by
    rw [smul_eq_algebraMap_smul, value_smul, map_mul, AlgHom.commutes, formOf_mul]
    rfl

/-- Conjugation commutes with restriction. -/
theorem restrict_conjForm {U' V' : plane.left.Opens} (h : U ≤ V) (h' : U' ≤ V') (hU : U' ≤ U)
    (hV : V' ≤ V) (η : TopForm plane V) :
    TopForm.restrict hU (conjForm h η) = conjForm h' (TopForm.restrict hV η) := by
  refine (restrict_formOf hU _).trans (congrArg formOf ?_)
  refine (restrict_pullbackSections conjMap (conjMap_le h) hU _).trans ?_
  refine (pullbackSections_restrict conjMap (conjMap_le h') hV _).trans (congrArg _ ?_)
  exact (η.restrict_eval (W' := ⟨V', (le_dimensionLocus V').trans (inf_le_inf_right _ hV)⟩) hV
    Fin.elim0).trans (congrArg _ (funext fun i => i.elim0))

/-- Conjugation turns the imaginary unit into its negative. -/
theorem conjForm_unitI_smul (h : U ≤ V) (η : TopForm plane V) :
    conjForm h (restrictSections plane (le_top : V ≤ ⊤) unitI • η) =
      -(restrictSections plane (le_top : U ≤ ⊤) unitI • conjForm h η) := by
  change formOf (pullbackSections conjMap _ (value (restrictSections plane le_top unitI • η))) = _
  rw [value_smul, map_mul, conjMap_unitI h, formOf_mul, neg_smul]
  rfl

/-- Conjugation does not commute with the imaginary unit. -/
theorem conjForm_smul_ne : conjForm (le_refl ⊤) (unitI • formOf 1) ≠
    unitI • conjForm (le_refl ⊤) (formOf 1) := by
  have h₁ : conjForm (le_refl ⊤) (formOf 1) = formOf 1 :=
    congrArg formOf ((congrArg _ (value_formOf 1)).trans (map_one _))
  have h₂ := conjForm_unitI_smul (le_refl ⊤) (formOf 1)
  rw [restrictSections_self] at h₂
  rw [h₂, h₁, ← formOf_mul, mul_one]
  exact fun e => unitI_ne_neg (((value_formOf unitI).symm.trans (congrArg value e.symm)).trans
    (congrArg Neg.neg (value_formOf unitI)))

end Forms

end FurtherNotions.Conjugation

end
