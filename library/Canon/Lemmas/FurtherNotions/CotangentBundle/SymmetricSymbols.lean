import Canon.Lemmas.DerivedGeometry.SmoothCrystals.GlobalTransport.OperatorAction
import Canon.Lemmas.FurtherNotions.PrincipalSymbol.CotangentFunctions
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# Symbols as the symmetric algebra of the vector fields

For an affine open `U` of a smooth scheme in characteristic zero `gr D_X(U)` is the symmetric
algebra of the derivations of the functions on `U`.

## Main results

* `FurtherNotions.CotangentBundle.symmetricAlgebra_eq_zero`: an element of the symmetric algebra of the
  derivations is determined by its values on the differentials of functions.
* `FurtherNotions.CotangentBundle.symmetricSymbols`: `Sym T_X(U) ≅ gr D_X(U)`.
-/

universe u

noncomputable section

namespace FurtherNotions.CotangentBundle

open KaehlerDifferential MvPolynomial

/-- A polynomial with coefficients in an algebra over an infinite field is zero if it vanishes at
all points with values in the field. -/
theorem eq_zero_of_forall_eval_algebraMap {K A σ : Type*} [Field K] [Infinite K]
    [CommRing A] [Algebra K A] {p : MvPolynomial σ A}
    (h : ∀ c : σ → K, eval (fun i => algebraMap K A (c i)) p = 0) : p = 0 := by
  classical
  ext α
  rw [coeff_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro l
  let q : MvPolynomial σ K := ∑ β ∈ p.support, monomial β (l (p.coeff β))
  have hq : q = 0 := MvPolynomial.funext fun c => by
    rw [map_zero, ← map_zero l, ← h c, map_sum, eval_eq, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [eval_monomial]
    simp only [← map_pow, ← map_prod]
    rw [mul_comm (coeff β p), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
    rfl
  have h0 : coeff α q = 0 := by rw [hq, coeff_zero]
  simp only [q, coeff_sum, coeff_monomial] at h0
  by_cases hα : p.coeff α = 0
  · rw [hα, map_zero]
  · rwa [Finset.sum_ite_eq', if_pos (mem_support_iff.2 hα)] at h0

section Algebra

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]

/-- The pairing of the derivations with a one-form. -/
def formPairing (ω : Ω[A⁄k]) : Derivation k A A →ₗ[A] A :=
  LinearMap.applyₗ ω ∘ₗ (linearMapEquivDerivation k A).symm.toLinearMap

theorem formPairing_D (f : A) (θ : Derivation k A A) : formPairing (D k A f) θ = θ f :=
  θ.liftKaehlerDifferential_comp_D f

variable (k A) in
/-- If the one-forms are a finite projective module, there are functions `tᵢ` and derivations `sᵢ`
with `θ = ∑ θ(tᵢ) sᵢ` for every derivation `θ`. -/
theorem exists_dual_derivations [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]] :
    ∃ (m : Finset Ω[A⁄k]) (t : m → A) (s : m → Derivation k A A),
      ∀ θ : Derivation k A A, θ = ∑ i, θ (t i) • s i := by
  obtain ⟨m, hm, e⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1
    ((span_range_derivation k A).symm ▸ Module.Finite.fg_top :
      (Submodule.span A (Set.range (D k A))).FG)
  choose t ht using fun i : m => hm i.2
  let π := Fintype.linearCombination A fun i : m => (i : Ω[A⁄k])
  have hπ : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination]
    exact (congrArg (Submodule.span A) Subtype.range_coe).trans
      (e.symm.trans (span_range_derivation k A))
  obtain ⟨σ, hσ⟩ := Module.projective_lifting_property π LinearMap.id hπ
  refine ⟨m, t, fun i => linearMapEquivDerivation k A (LinearMap.proj i ∘ₗ σ), fun θ => ?_⟩
  refine (linearMapEquivDerivation k A).symm.injective (LinearMap.ext fun ω => ?_)
  conv_lhs => rw [← LinearMap.id_apply (R := A) (M := Ω[A⁄k]) ω, ← hσ]
  simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply, π, LinearMap.comp_apply,
    Fintype.linearCombination_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← ht]
  exact congrArg (· * _) (θ.liftKaehlerDifferential_comp_D _)

variable [Infinite k] [Module.Finite A Ω[A⁄k]] [Module.Projective A Ω[A⁄k]]

/-- An element of the symmetric algebra of the derivations vanishes if its values on the
differentials of all functions do. -/
theorem symmetricAlgebra_eq_zero {x : SymmetricAlgebra A (Derivation k A A)}
    (h : ∀ f : A, SymmetricAlgebra.lift (formPairing (D k A f)) x = 0) : x = 0 := by
  obtain ⟨m, t, s, hs⟩ := exists_dual_derivations k A
  let α : SymmetricAlgebra A (Derivation k A A) →ₐ[A] MvPolynomial m A :=
    SymmetricAlgebra.lift (∑ i, LinearMap.toSpanSingleton A _ (X i) ∘ₗ formPairing (D k A (t i)))
  have hα (θ : Derivation k A A) : α (SymmetricAlgebra.ι A _ θ) = ∑ i, θ (t i) • X i := by
    simp [α, formPairing_D]
  let β : MvPolynomial m A →ₐ[A] SymmetricAlgebra A (Derivation k A A) :=
    aeval fun i => SymmetricAlgebra.ι A _ (s i)
  have hβ : β.comp α = AlgHom.id A _ := SymmetricAlgebra.algHom_ext <| LinearMap.ext fun θ => by
    change β (α _) = SymmetricAlgebra.ι A _ θ
    conv_rhs => rw [hs θ]
    simp [hα, β]
  have h0 : α x = 0 := eq_zero_of_forall_eval_algebraMap (K := k) fun c => by
    have e : (aeval fun i => algebraMap k A (c i)).comp α =
        SymmetricAlgebra.lift (formPairing (D k A (∑ i, c i • t i))) :=
      SymmetricAlgebra.algHom_ext <| LinearMap.ext fun θ => by
        change aeval _ (α _) = SymmetricAlgebra.lift _ (SymmetricAlgebra.ι A _ θ)
        rw [hα, SymmetricAlgebra.lift_ι_apply, formPairing_D]
        simp [Algebra.smul_def, mul_comm]
    exact (DFunLike.congr_fun e x).trans (h _)
  exact (DFunLike.congr_fun hβ x).symm.trans ((congrArg β h0).trans (map_zero β))

variable {R : Type*} [CommRing R]

/-- A ring generated by functions and derivations is the symmetric algebra of the derivations if
every function `f` gives a map to the functions which fixes them and takes a derivation `θ` to
`θ(f)`. -/
theorem exists_symmetricAlgebra_ringEquiv (φ : A →+* R) (v : Derivation k A A →+ R)
    (hv : ∀ a θ, v (a • θ) = φ a * v θ) (ρ : A → R →+* A) (hρ : ∀ f a, ρ f (φ a) = a)
    (hρ' : ∀ f θ, ρ f (v θ) = θ f) (h : Subring.closure (Set.range φ ∪ Set.range v) = ⊤) :
    ∃ e : SymmetricAlgebra A (Derivation k A A) ≃+* R,
      (∀ a, e (algebraMap _ _ a) = φ a) ∧ ∀ θ, e (SymmetricAlgebra.ι _ _ θ) = v θ := by
  let := φ.toAlgebra
  let l : Derivation k A A →ₗ[A] R :=
    { v with map_smul' := fun a θ => (hv a θ).trans (Algebra.smul_def _ _).symm }
  let F := SymmetricAlgebra.lift l
  have hF (θ : Derivation k A A) : F (SymmetricAlgebra.ι _ _ θ) = v θ :=
    SymmetricAlgebra.lift_ι_apply l θ
  have hinj : Function.Injective F := (injective_iff_map_eq_zero _).2 fun x hx =>
    symmetricAlgebra_eq_zero (k := k) fun f => by
      let r : R →ₐ[A] A := { ρ f with commutes' := hρ f }
      have e : r.comp F = SymmetricAlgebra.lift (formPairing (D k A f)) :=
        SymmetricAlgebra.algHom_ext <| LinearMap.ext fun θ => by
          change r (F _) = SymmetricAlgebra.lift _ (SymmetricAlgebra.ι A _ θ)
          rw [hF, SymmetricAlgebra.lift_ι_apply, formPairing_D]
          exact hρ' f θ
      exact (DFunLike.congr_fun e x).symm.trans ((congrArg r hx).trans (map_zero r))
  have hsurj : Function.Surjective F := by
    rw [← AlgHom.coe_toRingHom, ← RingHom.range_eq_top, ← top_le_iff, ← h, Subring.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨θ, rfl⟩)
    · exact ⟨algebraMap _ _ a, F.commutes a⟩
    · exact ⟨SymmetricAlgebra.ι _ _ θ, hF θ⟩
  exact ⟨RingEquiv.ofBijective F ⟨hinj, hsurj⟩, F.commutes, hF⟩

end Algebra

open AlgebraicGeometry CategoryTheory ClassicalLanglands DerivedGeometry PrincipalSymbol

attribute [local instance] sectionsAlgebra operatorsRing symbolRingCommRing

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  {U : X.left.Opens}

/-- Restriction to the graph of a differential fixes the functions. -/
theorem symbolPullback_functionSymbol (f a : Γ(X.left, U)) :
    symbolPullback f (functionSymbol X U a) = a :=
  (coefficientSum_monomial _ 0 (mulOn X U a)).trans
    ((symbolAlong_zero_apply f _).trans ((mulOn_apply_self a 1).trans (mul_one a)))

/-- The symbol of a vector field `θ` restricts to `θ(f)` on the graph of `df`. -/
theorem symbolPullback_vectorSymbol (f : Γ(X.left, U)) (θ : vectorFields X U) :
    symbolPullback f (vectorSymbol X U θ) = vectorFieldApply θ f := by
  rw [vectorSymbol_apply, symbolPullback_principalSymbol, symbolAlong_apply,
    Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  change vectorFieldApply θ (f * 1) - f * vectorFieldApply θ 1 = _
  rw [mul_one, show vectorFieldApply θ 1 = 0 from (toDerivation U θ).map_one_eq_zero, mul_zero,
    sub_zero]

/-- The symbols of the derivations of the functions on an affine open. -/
def derivationSymbol (hU : IsAffineOpen U) :
    Derivation k Γ(X.left, U) Γ(X.left, U) →+ SymbolRing X U :=
  (vectorSymbol X U).comp (vectorFieldsEquivDerivation hU).symm.toLinearMap.toAddMonoidHom

/-- **The associated graded ring of `D_X`** on an affine open of a smooth scheme in characteristic
zero is the symmetric algebra of the vector fields. -/
theorem exists_symmetricSymbols [Smooth X.hom] (hU : IsAffineOpen U) :
    ∃ e : SymmetricAlgebra Γ(X.left, U) (Derivation k Γ(X.left, U) Γ(X.left, U)) ≃+*
        SymbolRing X U, (∀ a, e (algebraMap _ _ a) = functionSymbol X U a) ∧
      ∀ θ, e (SymmetricAlgebra.ι _ _ θ) = derivationSymbol hU θ := by
  have : Infinite k := Infinite.of_injective _ (Nat.cast_injective (R := k))
  have := SmoothCrystals.smooth_functions (k := k) hU
  refine exists_symmetricAlgebra_ringEquiv (functionSymbol X U) (derivationSymbol hU)
    (fun a θ => ?_) symbolPullback symbolPullback_functionSymbol (fun f θ => ?_) ?_
  · exact (congrArg (vectorSymbol X U) ((vectorFieldsEquivDerivation hU).symm.map_smul a θ)).trans
      (vectorSymbol_smul a _)
  · exact (symbolPullback_vectorSymbol f _).trans
      (DFunLike.congr_fun ((vectorFieldsEquivDerivation hU).apply_symm_apply θ) f)
  · exact (congrArg (fun s => Subring.closure (Set.range (functionSymbol X U) ∪ s))
      ((vectorFieldsEquivDerivation hU).symm.surjective.range_comp (vectorSymbol X U))).trans
        (generatedSymbols_eq_top hU)

variable [Smooth X.hom]

/-- The symbols on an affine open as the symmetric algebra of the derivations. -/
def symmetricSymbols (hU : IsAffineOpen U) :
    SymmetricAlgebra Γ(X.left, U) (Derivation k Γ(X.left, U) Γ(X.left, U)) ≃+* SymbolRing X U :=
  (exists_symmetricSymbols hU).choose

theorem symmetricSymbols_algebraMap (hU : IsAffineOpen U) (a : Γ(X.left, U)) :
    symmetricSymbols hU (algebraMap _ _ a) = functionSymbol X U a :=
  (exists_symmetricSymbols hU).choose_spec.1 a

theorem symmetricSymbols_ι (hU : IsAffineOpen U) (θ : Derivation k Γ(X.left, U) Γ(X.left, U)) :
    symmetricSymbols hU (SymmetricAlgebra.ι _ _ θ) = derivationSymbol hU θ :=
  (exists_symmetricSymbols hU).choose_spec.2 θ

end FurtherNotions.CotangentBundle
