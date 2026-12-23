import Canon.Lemmas.ClassicalLanglands.Exponential.Action
import Canon.Lemmas.LanglandsSpectral.RK1.Laumon.PolynomialDescent
import Canon.Lemmas.FurtherNotions.LanglandsTests.DeRhamSections
import Canon.Lemmas.FurtherNotions.LanglandsTests.PolynomialForms

/-!
# The de Rham cohomology of affine space

Over an algebra over the rational numbers the de Rham cohomology of the structure sheaf of affine
space is the ring of constants in degree zero, and zero in positive degrees.

## Main results

* `FurtherNotions.LanglandsTests.isZero_deRhamCohomology_structureSheaf`
* `FurtherNotions.LanglandsTests.nonempty_deRhamCohomology_structureSheaf_iso`
-/

noncomputable section

open CategoryTheory Limits AffineDModule MvPolynomial

universe u

namespace FurtherNotions.LanglandsTests

attribute [local instance] functionsModule functions_isScalarTower forms_isScalarTower

variable (k : Type u) [CommRing k] (σ : Type)

/-- The sections of the structure sheaf are the polynomials. -/
def functionsEquiv : functions (structureSheaf k σ) ≃ₗ[k] MvPolynomial σ k where
  toFun m := m
  invFun m := m
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' c m :=
    (Connection.ofPolynomial_smul_section (N := ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) _
      (algebraMap k _ c) m).trans (Algebra.smul_def (A := MvPolynomial σ k) c _).symm

variable {k σ} [Fintype σ]

/-- The derivative along a constant vector field on polynomials. -/
def polynomialNabla : (σ → k) →ₗ[k] Module.End k (MvPolynomial σ k) :=
  Fintype.linearCombination k fun i => (pderiv i).toLinearMap

theorem polynomialNabla_apply (v : σ → k) (p : MvPolynomial σ k) :
    polynomialNabla v p = ∑ i, v i • pderiv i p := by
  simp [polynomialNabla, Fintype.linearCombination_apply]

/-- The covariant derivative of the structure sheaf is the derivative. -/
theorem functionsEquiv_nabla (v : σ → k) (m : functions (structureSheaf k σ)) :
    functionsEquiv k σ (nabla _ v m) = polynomialNabla v (functionsEquiv k σ m) := by
  rw [nabla_apply, polynomialNabla_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact congrArg (v i • ·) (D_smul_functionSection i m)

/-- The de Rham differential of the structure sheaf on polynomial forms. -/
theorem functionsEquiv_differential {p : ℕ} {ω : forms (structureSheaf k σ) p}
    {η : (σ → k) [⋀^Fin p]→ₗ[k] MvPolynomial σ k} (h : ∀ w, functionsEquiv k σ (ω w) = η w)
    (v : Fin (p + 1) → σ → k) :
    functionsEquiv k σ (deRhamDifferential _ p ω v) =
      DeRhamContraction.differential polynomialNabla η v := by
  rw [DeRhamContraction.differential_apply, deRhamDifferential_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => (map_zsmul _ _ _).trans ?_
  rw [functionsEquiv_nabla, h]

variable [Algebra ℚ k]

/-- Closed forms of positive degree on affine space are exact. -/
theorem exists_deRhamDifferential_eq (p : ℕ) (ω : forms (structureSheaf k σ) (p + 1))
    (hω : deRhamDifferential _ (p + 1) ω = 0) : ∃ η, deRhamDifferential _ p η = ω := by
  let ω' : (σ → k) [⋀^Fin (p + 1)]→ₗ[k] MvPolynomial σ k :=
    (functionsEquiv k σ).toLinearMap.compAlternatingMap ω
  have h' : DeRhamContraction.differential polynomialNabla ω' = 0 := AlternatingMap.ext fun v => by
    rw [← functionsEquiv_differential (ω := ω) fun _ => rfl, hω]
    exact map_zero _
  obtain ⟨η, hη⟩ := exists_differential_eq polynomialNabla_apply h'
  let η' : forms (structureSheaf k σ) p :=
    (functionsEquiv k σ).symm.toLinearMap.compAlternatingMap η
  refine ⟨η', AlternatingMap.ext fun v => (functionsEquiv k σ).injective ?_⟩
  rw [functionsEquiv_differential (η := η) fun w => (functionsEquiv k σ).apply_symm_apply (η w), hη]
  rfl

/-- The de Rham cohomology of affine space vanishes in positive degrees. -/
theorem isZero_deRhamCohomology_structureSheaf (p : ℕ) :
    IsZero (deRhamCohomology (structureSheaf k σ) (p + 1 : ℕ)) := by
  obtain ⟨e⟩ := nonempty_deRhamCohomology_iso (structureSheaf k σ) (p + 1)
  refine IsZero.of_iso ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1 ?_) e
  rw [HomologicalComplex.exactAt_iff' _ p (p + 1) (p + 2) (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff]
  intro ω hω
  have h := deRhamComplex_d_hom (structureSheaf k σ)
  obtain ⟨η, hη⟩ := exists_deRhamDifferential_eq p ω
    ((congrArg (fun f => f.hom ω) (h (p + 1))).symm.trans hω)
  exact ⟨η, (congrArg (fun f => f.hom η) (h p)).trans hη⟩

/-- A polynomial is closed as a form of degree zero exactly when it is constant. -/
theorem deRhamDifferential_zero_eq_zero_iff (ω : forms (structureSheaf k σ) 0) :
    deRhamDifferential _ 0 ω = 0 ↔ ∃ c, functionsEquiv k σ (ω ![]) = C c := by
  have h : ∀ v, functionsEquiv k σ (deRhamDifferential _ 0 ω v) =
      ∑ i, v 0 i • pderiv i (functionsEquiv k σ (ω ![])) := fun v => by
    rw [deRhamDifferential_apply, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul,
      functionsEquiv_nabla, polynomialNabla_apply, Subsingleton.elim (Fin.removeNth 0 v) ![]]
  refine ⟨fun hω => ⟨_, LanglandsSpectral.RankOne.eq_C_of_pderiv_eq_zero (k := ℚ) fun i => ?_⟩,
    fun ⟨c, hc⟩ => AlternatingMap.ext fun v => (functionsEquiv k σ).injective ?_⟩
  · classical
    have e := h fun _ => Pi.single i 1
    rw [hω, Finset.sum_eq_single i (by simp +contextual) (by simp), Pi.single_eq_same,
      one_smul] at e
    exact e.symm.trans (map_zero _)
  · rw [h, hc]
    simp

/-- The de Rham cohomology of affine space in degree zero is the ring of constants. -/
theorem nonempty_deRhamCohomology_structureSheaf_iso :
    Nonempty (deRhamCohomology (structureSheaf k σ) 0 ≅ ModuleCat.of k k) := by
  obtain ⟨e⟩ := nonempty_deRhamCohomology_iso (structureSheaf k σ) 0
  let K := deRhamComplex (structureSheaf k σ)
  have hd : ∀ ω : forms (structureSheaf k σ) 0,
      (K.d 0 1).hom ω = 0 ↔ ∃ a, functionsEquiv k σ (ω ![]) = C a := fun ω => by
    rw [← deRhamDifferential_zero_eq_zero_iff]
    exact Eq.congr_left (congrArg (fun f => f.hom ω) (deRhamComplex_d_hom (structureSheaf k σ) 0))
  let c : k →ₗ[k] LinearMap.ker (K.d 0 1).hom := LinearMap.codRestrict _
    ((AlternatingMap.constLinearEquivOfIsEmpty (R' := k) (M'' := σ → k) (ι := Fin 0)).toLinearMap ∘ₗ
      (functionsEquiv k σ).symm.toLinearMap ∘ₗ Algebra.linearMap k (MvPolynomial σ k)) fun a =>
        (hd _).2 ⟨a, rfl⟩
  have hc : Function.Bijective c := by
    let g : LinearMap.ker (K.d 0 1).hom → forms (structureSheaf k σ) 0 := Subtype.val
    have h0 : ∀ a v, functionsEquiv k σ (g (c a) v) = C a := fun _ _ => rfl
    refine ⟨fun a b h => C_injective σ k ?_, fun ω => ?_⟩
    · rw [← h0 a ![], ← h0 b ![], h]
    · obtain ⟨a, ha⟩ := (hd (g ω)).1 ω.2
      refine ⟨a, Subtype.ext (AlternatingMap.ext fun v => (functionsEquiv k σ).injective ?_)⟩
      rw [Subsingleton.elim v ![]]
      exact (h0 a _).trans ha.symm
  exact ⟨e ≪≫ (CochainComplex.isoHomologyπ₀ K).symm ≪≫
    IsLimit.conePointUniqueUpToIso (K.cyclesIsKernel 0 1 (by simp)) (ModuleCat.kernelIsLimit _) ≪≫
    (LinearEquiv.ofBijective c hc).toModuleIso.symm⟩

end FurtherNotions.LanglandsTests
